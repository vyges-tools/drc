//! The check engine — flatten the GDS, collect per-layer shapes, run the rules.
//!
//! v0 measures, per layer:
//! - **width**: a shape whose smaller dimension is below the layer minimum;
//! - **spacing**: two distinct shapes on the same layer closer than the minimum;
//! - **area**: a polygon below the layer's minimum area (dbu²);
//! - **density**: windowed metal coverage outside a `min..max` percent band;
//!
//! per **net** (via union-find connectivity from `connect` rules):
//! - **antenna**: a net's conductor-layer area exceeds `max_ratio ×` its gate area;
//!
//! cross-layer:
//! - **enclosure**: an `inner` shape lacks `min` margin inside an `outer` shape.
//!
//! Plus a **metal-fill generator** (`fill_library`): tile windows below a density
//! target with clearance-respecting fill shapes and emit a filled GDS.
//!
//! Spacing, antenna connectivity, and fill clearance scale via a `vyges-layout`
//! **`RegionIndex`** (spatial index): each query returns only nearby shapes, which
//! are then rechecked with the exact predicate — near-linear, with results identical
//! to the all-pairs scan.
//!
//! Geometry handling: the **enclosure** family (`enclosure`, `venc`) measures against the
//! merged outer region — the layer's true rectilinear polygons unioned (a `vyges-layout`
//! boolean OR) — so a via enclosed across abutting rectangles, or flush against a landing
//! pad, is judged on the real merged shape rather than a bounding box. The per-shape rules
//! (width/space/area/density) still take each input `Boundary` as drawn and are **not
//! pre-merged** (depth reserved). A layer that holds a non-Manhattan polygon has its width and
//! space measured on the merged true outline instead (see `angled`), and its area per drawn shape;
//! the other rules take such a polygon as its bounding box, and a run where one of those applies
//! is reported as not measured as drawn. Touching/overlapping shapes are treated as connected (not
//! a spacing violation).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::layout::boolean::{self, Op};
use crate::layout::contour::trace_contours;
use crate::layout::edges::{edges_not, ring_edges, separation, Axis, Edge};
use crate::layout::flatten;
use crate::layout::gds::{Element, Library};
use crate::layout::geom::{self, Rect};
use crate::layout::index::RegionIndex;
use crate::rules::{Layer, Rules};

#[derive(Debug, Clone)]
pub struct Violation {
    pub rule: &'static str, // width|space|area|density|antenna|enclosure|span|venc|corner|sep|c2c|runlen|grid|track
    pub layer: i16,
    /// The bound that was violated. DB units for width/space, DB units² for area,
    /// **percent** for density, and **centi-ratio** (ratio × 100) for antenna.
    pub limit: i64,
    /// The measured value, in the same unit as `limit` for that rule.
    pub value: i64,
    pub a: Rect,         // the offending shape, spacing pair's first, or density window
    pub b: Option<Rect>, // the second shape, for a spacing violation
    /// The two edges measured, `[x1, y1, x2, y2]` each, where the check works on edges (width and
    /// space on angled layers); `None` where the marked boxes are the whole answer.
    pub edges: Option<[[i32; 4]; 2]>,
}

/// Overlap area of two axis-aligned rects in DB units² (0 if disjoint).
fn overlap_area(a: &Rect, b: &Rect) -> i64 {
    let ix = (a.x1.min(b.x1) - a.x0.max(b.x0)).max(0) as i64;
    let iy = (a.y1.min(b.y1) - a.y0.max(b.y0)).max(0) as i64;
    ix * iy
}

/// Edge-to-edge spacing between two axis-aligned rects in DB units. `None` when
/// they overlap or touch (treated as connected, not a spacing case). When their
/// projections overlap on one axis it is the gap on the other (run-length
/// spacing); a corner-to-corner pair uses the Euclidean diagonal.
pub fn spacing(a: &Rect, b: &Rect) -> Option<i64> {
    let gx = (b.x0 - a.x1).max(a.x0 - b.x1); // >0 ⇒ separated in x
    let gy = (b.y0 - a.y1).max(a.y0 - b.y1); // >0 ⇒ separated in y
    if gx <= 0 && gy <= 0 {
        None // overlap / touch
    } else if gx > 0 && gy > 0 {
        Some(((gx as f64).hypot(gy as f64)).round() as i64)
    } else {
        Some(gx.max(gy) as i64) // edge case: one gap is ≤0, take the positive one
    }
}

/// Resolve the top cell to operate on (the only cell, or the named one).
pub fn pick_top(lib: &Library, top: Option<&str>) -> Result<String, String> {
    match top {
        Some(t) => Ok(t.to_string()),
        None if lib.cells.len() == 1 => Ok(lib.cells[0].name.clone()),
        None => Err(format!(
            "{} cells; pass a top cell ({})",
            lib.cells.len(),
            lib.cells
                .iter()
                .map(|c| c.name.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        )),
    }
}

/// A measurable element's `(layer, rect)` — a rectangle where possible, else the
/// bounding box; `None` for elements we don't measure (Path/Text).
fn elem_rect(e: &Element) -> (Layer, Option<Rect>) {
    let (num, dt, pts) = match e {
        Element::Boundary {
            layer,
            datatype,
            pts,
        } => (*layer, *datatype, pts),
        Element::Box {
            layer,
            boxtype,
            pts,
        } => (*layer, *boxtype, pts),
        _ => return (Layer::new(0, 0), None),
    };
    (
        Layer::new(num, dt),
        Rect::from_boundary(pts).or_else(|| geom::bbox(pts)),
    )
}

/// Every edge of a closed polygon is axis-aligned.
fn is_manhattan(pts: &[(i32, i32)]) -> bool {
    let n = if pts.len() >= 2 && pts.first() == pts.last() {
        pts.len() - 1
    } else {
        pts.len()
    };
    (0..n).all(|i| {
        let (x1, y1) = pts[i];
        let (x2, y2) = pts[(i + 1) % n];
        x1 == x2 || y1 == y2
    })
}

/// A measurable element's `(layer, polygon)` — the **true** rectilinear polygon (notches
/// preserved), or the bounding box only for a genuinely non-Manhattan shape. Unlike
/// `elem_rect`, a rectilinear L/notched polygon is kept whole rather than collapsed to its
/// bbox, so unioning these gives the real merged geometry (enclosure needs this).
pub(crate) fn elem_poly(e: &Element) -> (Layer, Option<Vec<(i32, i32)>>) {
    let (num, dt, pts) = match e {
        Element::Boundary {
            layer,
            datatype,
            pts,
        } => (*layer, *datatype, pts),
        Element::Box {
            layer,
            boxtype,
            pts,
        } => (*layer, *boxtype, pts),
        _ => return (Layer::new(0, 0), None),
    };
    let poly = if is_manhattan(pts) {
        Some(pts.clone())
    } else {
        geom::bbox(pts).map(|b| b.as_boundary())
    };
    (Layer::new(num, dt), poly)
}

/// Is `q` fully covered by the union of `region` (merged tiles)? Exact: AND `q` with the
/// local tiles (fetched by the index) and compare area. An empty query is vacuously
/// covered.
fn covered(q: &Rect, region: &[Rect], idx: &RegionIndex) -> bool {
    if q.x0 >= q.x1 || q.y0 >= q.y1 {
        return true;
    }
    let local: Vec<Rect> = idx
        .overlaps(q)
        .into_iter()
        .map(|i| region[i as usize])
        .collect();
    if local.is_empty() {
        return false;
    }
    let inter = boolean::boolean(&[*q], &local, Op::And);
    inter.iter().map(|r| r.area()).sum::<i64>() == q.area()
}

/// Projection enclosure of `inner` by the merged `region` on one side: the largest
/// margin `d ≤ cap` for which the full side-strip of width `d` is covered. `side` is
/// 0=left, 1=right, 2=bottom, 3=top. Monotone in `d`, so a binary search is exact.
fn side_margin(inner: &Rect, side: u8, region: &[Rect], idx: &RegionIndex, cap: i64) -> i64 {
    let strip = |d: i64| match side {
        0 => Rect {
            x0: inner.x0 - d as i32,
            y0: inner.y0,
            x1: inner.x0,
            y1: inner.y1,
        },
        1 => Rect {
            x0: inner.x1,
            y0: inner.y0,
            x1: inner.x1 + d as i32,
            y1: inner.y1,
        },
        2 => Rect {
            x0: inner.x0,
            y0: inner.y0 - d as i32,
            x1: inner.x1,
            y1: inner.y0,
        },
        _ => Rect {
            x0: inner.x0,
            y0: inner.y1,
            x1: inner.x1,
            y1: inner.y1 + d as i32,
        },
    };
    // most sides have the whole margin: one look answers those
    if covered(&strip(cap), region, idx) {
        return cap;
    }
    let (mut lo, mut hi) = (0i64, (cap - 1).max(0));
    while lo < hi {
        let mid = (lo + hi + 1) / 2;
        if covered(&strip(mid), region, idx) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

/// Perpendicular gap and projection-overlap span of two parallel axis-aligned edges;
/// `None` when they do not overlap in projection.
fn perp_gap(ea: &Edge, eb: &Edge) -> Option<(i64, i32, i32, bool)> {
    if ea.axis() == Axis::Horizontal {
        let gap = (ea.a.1 - eb.a.1).abs() as i64;
        let (a0, a1) = (ea.a.0.min(ea.b.0), ea.a.0.max(ea.b.0));
        let (b0, b1) = (eb.a.0.min(eb.b.0), eb.a.0.max(eb.b.0));
        let (lo, hi) = (a0.max(b0), a1.min(b1));
        (lo < hi).then_some((gap, lo, hi, true))
    } else {
        let gap = (ea.a.0 - eb.a.0).abs() as i64;
        let (a0, a1) = (ea.a.1.min(ea.b.1), ea.a.1.max(ea.b.1));
        let (b0, b1) = (eb.a.1.min(eb.b.1), eb.a.1.max(eb.b.1));
        let (lo, hi) = (a0.max(b0), a1.min(b1));
        (lo < hi).then_some((gap, lo, hi, false))
    }
}

/// Width and spacing on the **merged** boundary — the same check, differing only by whether
/// the region between two parallel projection-overlapping edges is **solid** (`width`) or
/// **empty** (`space`). Measured on the merged region, so a wire drawn as many rectangles is
/// one wide shape (width) and same-wire geometry is never a gap (space), and non-rectangular
/// shapes are handled by their true outline rather than a bounding box.
fn edge_spacing_check(
    layer: i16,
    min_d: i64,
    tiles: &[Rect],
    want_solid: bool,
    rule: &'static str,
    out: &mut Vec<Violation>,
) {
    let edges: Vec<Edge> = trace_contours(tiles)
        .iter()
        .flat_map(|r| ring_edges(r))
        .collect();
    if edges.is_empty() {
        return;
    }
    let tidx = RegionIndex::build(tiles);
    let boxes: Vec<Rect> = edges.iter().map(bbox_edge).collect();
    let eidx = RegionIndex::build(&boxes);
    // `space` measures the gap between facing edges of the merged region. It is NOT
    // filtered by polygon component: an internal notch (a concave gap where the region
    // is absent between two edges of the *same* polygon) is a real spacing violation —
    // KLayout's `space` flags it too. The wire's own body (two edges across solid metal,
    // i.e. a width dimension) is excluded below by the `point_in_region(mid)` guard: for
    // `space` the midpoint must be OUTSIDE the region, so only true gaps/notches count.
    let mut seen = std::collections::HashSet::new();
    for i in 0..edges.len() {
        for j in eidx.within(&boxes[i], min_d as i32, None) {
            let j = j as usize;
            if j <= i {
                continue;
            }
            let (ea, eb) = (&edges[i], &edges[j]);
            if ea.axis() != eb.axis() {
                continue;
            }
            let Some((gap, lo, hi, horizontal)) = perp_gap(ea, eb) else {
                continue;
            };
            if gap == 0 || gap >= min_d {
                continue;
            }
            let (neck, mid) = if horizontal {
                let (y0, y1) = (ea.a.1.min(eb.a.1), ea.a.1.max(eb.a.1));
                (
                    Rect {
                        x0: lo,
                        y0,
                        x1: hi,
                        y1,
                    },
                    (middle(lo, hi), middle(y0, y1)),
                )
            } else {
                let (x0, x1) = (ea.a.0.min(eb.a.0), ea.a.0.max(eb.a.0));
                (
                    Rect {
                        x0,
                        y0: lo,
                        x1,
                        y1: hi,
                    },
                    (middle(x0, x1), middle(lo, hi)),
                )
            };
            if point_in_region(mid, tiles, &tidx) != want_solid {
                continue;
            }
            let (na, nb) = (bbox_edge(ea), bbox_edge(eb));
            let k = ((na.x0, na.y0, na.x1, na.y1), (nb.x0, nb.y0, nb.x1, nb.y1));
            let k = if k.0 <= k.1 { k } else { (k.1, k.0) };
            if !seen.insert(k) {
                continue;
            }
            // width points at the narrow neck; space reports the two facing edges.
            let (a, b) = if want_solid {
                (neck, None)
            } else {
                (na, Some(nb))
            };
            out.push(Violation {
                rule,
                layer,
                limit: min_d,
                value: gap,
                a,
                b,
                edges: None,
            });
        }
    }
}

/// Every layer that needs its true rectilinear polygons unioned into a merged region — the
/// `outer` of enclosure/venc/corner rules, the `layer` of sep/c2c/runlen rules, and any
/// layer with a `width` rule (width is measured on the merged boundary).
fn merged_layers(rules: &Rules) -> BTreeSet<Layer> {
    rules
        .enclosure
        .iter()
        .map(|r| r.outer)
        .chain(rules.venc.iter().map(|r| r.outer))
        .chain(rules.corner.iter().map(|r| r.outer))
        .chain(rules.sep.iter().map(|r| r.layer))
        .chain(rules.c2c.iter().map(|r| r.layer))
        .chain(rules.runlen.iter().map(|r| r.layer))
        .chain(rules.width.keys().copied())
        .chain(rules.space.keys().copied())
        .collect()
}

/// How a check runs: on how many threads, and who is told about each finished step. Neither changes
/// the result or its order.
pub struct Run<'a> {
    pub threads: usize,
    pub progress: &'a (dyn Fn(&str) + Sync),
}

impl Default for Run<'_> {
    fn default() -> Self {
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
        Run { threads, progress: &|_| {} }
    }
}

/// A rule's work: it adds what it finds.
type Check<'a> = Box<dyn FnOnce(&mut Vec<Violation>) + Send + 'a>;

/// One step of a run: its name, and the work.
type Step<'a, T> = (String, Box<dyn FnOnce() -> T + Send + 'a>);

/// The rule steps of a check, in the order of the report.
struct Steps<'a>(Vec<Step<'a, Vec<Violation>>>);

impl<'a> Steps<'a> {
    fn add(&mut self, rule: &str, layer: Layer, work: Check<'a>) {
        let run = move || {
            let mut out = Vec::new();
            work(&mut out);
            out
        };
        self.0.push((format!("{rule} {}/{}", layer.num, layer.dt), Box::new(run)));
    }
}

impl Run<'_> {
    /// Do every step, each on one thread, and hand the results back in the order of the steps.
    fn all<T: Send>(&self, steps: Vec<Step<'_, T>>) -> Vec<T> {
        use std::sync::Mutex;
        let total = steps.len();
        let done: Vec<Mutex<Option<T>>> = (0..total).map(|_| Mutex::new(None)).collect();
        let finished = std::sync::atomic::AtomicUsize::new(0);
        let queue = Mutex::new(steps.into_iter().enumerate());
        std::thread::scope(|s| {
            for _ in 0..self.threads.clamp(1, total.max(1)) {
                s.spawn(|| loop {
                    let next = queue.lock().ok().and_then(|mut q| q.next());
                    let Some((i, (name, work))) = next else { break };
                    let t0 = std::time::Instant::now();
                    let v = work();
                    if let Ok(mut d) = done[i].lock() {
                        *d = Some(v);
                    }
                    let n = 1 + finished.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    (self.progress)(&format!("{n}/{total} {name}, {:.1} s", t0.elapsed().as_secs_f64()));
                });
            }
        });
        // a step that panicked has already ended the scope above with that panic
        done.into_iter().filter_map(|d| d.into_inner().ok().flatten()).collect()
    }
}

/// The merged region (unioned tiles) of each layer that needs one. Empty when none.
fn merged_regions(
    rules: &Rules,
    polys_by_layer: &BTreeMap<Layer, Vec<Vec<(i32, i32)>>>,
    run: &Run,
) -> BTreeMap<Layer, Vec<Rect>> {
    let layers: Vec<Layer> = merged_layers(rules).into_iter().collect();
    let steps: Vec<Step<Vec<Rect>>> = layers
        .iter()
        .map(|l| {
            let polys = polys_by_layer.get(l).map_or(&[][..], |v| v.as_slice());
            let work = move || boolean::boolean_poly(polys, &[], Op::Or);
            (format!("merge {}/{}", l.num, l.dt), Box::new(work) as _)
        })
        .collect();
    layers.iter().copied().zip(run.all(steps)).collect()
}

/// Perpendicular gap between two parallel axis-aligned edges (their separation distance).
fn edge_gap(a: &Edge, b: &Edge) -> i64 {
    if a.axis() == Axis::Horizontal {
        (a.a.1 - b.a.1).abs() as i64
    } else {
        (a.a.0 - b.a.0).abs() as i64
    }
}

/// Collapse (ea,eb) and (eb,ea) to one unordered pair — for same-class (space) spacing.
fn dedup_edge_pairs(pairs: Vec<(Edge, Edge)>) -> Vec<(Edge, Edge)> {
    let norm = |e: &Edge| {
        (
            e.a.0.min(e.b.0),
            e.a.1.min(e.b.1),
            e.a.0.max(e.b.0),
            e.a.1.max(e.b.1),
        )
    };
    let mut seen = std::collections::HashSet::new();
    let mut out = Vec::new();
    for p in pairs {
        let (a, b) = (norm(&p.0), norm(&p.1));
        let key = if a <= b { (a, b) } else { (b, a) };
        if seen.insert(key) {
            out.push(p);
        }
    }
    out
}

/// Directional edge-spacing: on the merged boundary `edges`, an edge of length in the `a`
/// class facing an edge of the `b` class closer than `dist` violates. Same class ⇒ space
/// (dedup unordered pairs); different classes ⇒ separation.
fn sep_violations(rule: &crate::rules::Sep, edges: &[Edge], out: &mut Vec<Violation>) {
    let in_class = |e: &Edge, lo: i64, hi: i64| {
        let l = e.len();
        l >= lo && (hi == 0 || l <= hi)
    };
    let a: Vec<Edge> = edges
        .iter()
        .copied()
        .filter(|e| in_class(e, rule.a_min, rule.a_max))
        .collect();
    let b: Vec<Edge> = edges
        .iter()
        .copied()
        .filter(|e| in_class(e, rule.b_min, rule.b_max))
        .collect();
    let pairs = separation(&a, &b, rule.dist);
    let pairs = if (rule.a_min, rule.a_max) == (rule.b_min, rule.b_max) {
        dedup_edge_pairs(pairs)
    } else {
        pairs
    };
    for (ea, eb) in pairs {
        out.push(Violation {
            rule: "sep",
            layer: rule.layer.num,
            limit: rule.dist,
            value: edge_gap(&ea, &eb),
            a: bbox_edge(&ea),
            b: Some(bbox_edge(&eb)),
            edges: None,
        });
    }
}

pub(crate) fn bbox_edge(e: &Edge) -> Rect {
    Rect {
        x0: e.a.0.min(e.b.0),
        y0: e.a.1.min(e.b.1),
        x1: e.a.0.max(e.b.0),
        y1: e.a.1.max(e.b.1),
    }
}

/// Outward normal of a directed edge (right of travel; solid on the left).
pub(crate) fn outward_edge(e: &Edge) -> (i64, i64) {
    (
        (e.b.1 - e.a.1).signum() as i64,
        -((e.b.0 - e.a.0).signum() as i64),
    )
}

/// Strict projection overlap of two parallel axis-aligned edges (side-to-side, not corner).
pub(crate) fn projecting_edges(a: &Edge, b: &Edge) -> bool {
    if a.axis() == Axis::Horizontal {
        let (x1a, x1b) = (a.a.0.min(a.b.0), a.a.0.max(a.b.0));
        let (x2a, x2b) = (b.a.0.min(b.b.0), b.a.0.max(b.b.0));
        x1b > x2a && x2b > x1a
    } else {
        let (y1a, y1b) = (a.a.1.min(a.b.1), a.a.1.max(a.b.1));
        let (y2a, y2b) = (b.a.1.min(b.b.1), b.a.1.max(b.b.1));
        y1b > y2a && y2b > y1a
    }
}

/// The two closest points (on a, on b) between two axis-aligned segments.
pub(crate) fn closest_pts(a: &Edge, b: &Edge) -> ((i32, i32), (i32, i32)) {
    let clamp = |p: (i32, i32), s: &Edge| {
        let (x0, y0) = (s.a.0.min(s.b.0), s.a.1.min(s.b.1));
        let (x1, y1) = (s.a.0.max(s.b.0), s.a.1.max(s.b.1));
        (p.0.clamp(x0, x1), p.1.clamp(y0, y1))
    };
    let dsq = |p: (i32, i32), q: (i32, i32)| {
        let (dx, dy) = ((p.0 - q.0) as i64, (p.1 - q.1) as i64);
        dx * dx + dy * dy
    };
    let cands = [
        (a.a, clamp(a.a, b)),
        (a.b, clamp(a.b, b)),
        (clamp(b.a, a), b.a),
        (clamp(b.b, a), b.b),
    ];
    *cands.iter().min_by_key(|(p, q)| dsq(*p, *q)).unwrap()
}

/// Is there material at `p`? Looked up as the unit square up and right of `p`, not as the point: a
/// point on the seam between two tiles lies inside neither of them, though the region is solid there.
/// On the integer grid one tile either holds that whole square or none of it.
pub(crate) fn point_in_region(p: (i32, i32), tiles: &[Rect], idx: &RegionIndex) -> bool {
    let unit = Rect { x0: p.0, y0: p.1, x1: p.0 + 1, y1: p.1 + 1 };
    idx.query(&unit).into_iter().any(|i| tiles[i as usize].intersects(&unit))
}

/// The grid point at or just below the middle of `a` and `b`, so that the unit square up and right of
/// it lies between them, whatever their signs.
pub(crate) fn middle(a: i32, b: i32) -> i32 {
    ((a as i64 + b as i64) >> 1) as i32
}

/// The flattened cell, with every wire drawn as a centre-line path replaced by the outline it draws,
/// so that all rules measure it. Slanted paths stay paths; [`inexact_layers`] reports them.
pub(crate) fn flat(lib: &Library, top: &str) -> Result<crate::layout::gds::Cell, String> {
    let mut cell = flatten::flatten(lib, top)?;
    for e in &mut cell.elements {
        if let Element::Path { layer, datatype, width, pts } = e {
            if let Some(pts) = crate::layout::path::outline(*width, pts) {
                *e = Element::Boundary { layer: *layer, datatype: *datatype, pts };
            }
        }
    }
    Ok(cell)
}

/// Corner-to-corner spacing: parallel non-projecting merged-boundary edges whose closest
/// approach (at corners) is a `dist`-bounded gap across empty space that both edges face.
fn c2c_violations(
    rule: &crate::rules::C2c,
    edges: &[Edge],
    tiles: &[Rect],
    out: &mut Vec<Violation>,
) {
    let d2 = rule.dist * rule.dist;
    let boxes: Vec<Rect> = edges.iter().map(bbox_edge).collect();
    let eidx = RegionIndex::build(&boxes);
    let tidx = RegionIndex::build(tiles);
    let mut seen = std::collections::HashSet::new();
    for i in 0..edges.len() {
        for j in eidx.within(&boxes[i], rule.dist as i32, None) {
            let j = j as usize;
            if j <= i {
                continue;
            }
            let (ea, eb) = (&edges[i], &edges[j]);
            if ea.axis() != eb.axis() {
                continue; // corner-to-corner is between parallel edges
            }
            let (ca, cb) = closest_pts(ea, eb);
            let (dx, dy) = ((ca.0 - cb.0) as i64, (ca.1 - cb.1) as i64);
            let ds = dx * dx + dy * dy;
            if ds == 0 || ds >= d2 {
                continue;
            }
            if projecting_edges(ea, eb) {
                continue; // projection-overlapping is side-to-side / tip spacing, not corner
            }
            let mid = (middle(ca.0, cb.0), middle(ca.1, cb.1));
            if point_in_region(mid, tiles, &tidx) {
                continue; // material between — not a space
            }
            // both edges must face the gap (outward normals point toward each other)
            let dir = ((cb.0 - ca.0) as i64, (cb.1 - ca.1) as i64);
            let (oa, ob) = (outward_edge(ea), outward_edge(eb));
            if oa.0 * dir.0 + oa.1 * dir.1 <= 0 || ob.0 * (-dir.0) + ob.1 * (-dir.1) <= 0 {
                continue;
            }
            let (na, nb) = (bbox_edge(ea), bbox_edge(eb));
            let key = if (na.x0, na.y0) <= (nb.x0, nb.y0) {
                (na, nb)
            } else {
                (nb, na)
            };
            let k = (
                key.0.x0, key.0.y0, key.0.x1, key.0.y1, key.1.x0, key.1.y0, key.1.x1, key.1.y1,
            );
            if !seen.insert(k) {
                continue;
            }
            out.push(Violation {
                rule: "c2c",
                layer: rule.layer.num,
                limit: rule.dist,
                value: (ds as f64).sqrt() as i64,
                a: na,
                b: Some(nb),
                edges: None,
            });
        }
    }
}

/// Layers carrying geometry that no rule in `rules` mentions, sorted.
///
/// This is the difference between "clean" and "not examined", and it is the single most
/// misleading thing a DRC report can omit. A deck with rules for met1..met3 run over a layout
/// that also has met4 and met5 reports zero violations on those layers — not because they are
/// correct, but because nothing looked. A reader sees "CLEAN" and reasonably concludes the
/// layout passes.
///
/// Reported rather than fixed: which layers a deck ought to cover is a question about the
/// deck and the process, not something this engine can decide.
pub fn unchecked_layers(cell: &crate::layout::gds::Cell, rules: &Rules) -> Vec<Layer> {
    use crate::layout::gds::Element;
    let mut seen: std::collections::BTreeSet<Layer> = Default::default();
    for e in &cell.elements {
        // Read the layer off the element directly rather than through `elem_rect`, which
        // returns a sentinel Layer(0,0) for anything it cannot turn into a rectangle. That
        // sentinel is not a layer: reporting it would flag a phantom "0/0" on every layout
        // with a label in it, and a warning that cries wolf is one people learn to ignore.
        // It would also mis-attribute a Path -- real drawn geometry -- to 0/0 instead of the
        // layer it is actually on, which is the direction that matters.
        let layer = match e {
            Element::Boundary {
                layer, datatype, ..
            } => Layer::new(*layer, *datatype),
            Element::Box { layer, boxtype, .. } => Layer::new(*layer, *boxtype),
            Element::Path {
                layer, datatype, ..
            } => Layer::new(*layer, *datatype),
            // Text is an annotation and Sref/Aref are already resolved by flattening, so
            // neither is unchecked geometry.
            Element::Text { .. } | Element::Sref { .. } | Element::Aref { .. } => continue,
        };
        if !rules.covers(layer) {
            seen.insert(layer);
        }
    }
    seen.into_iter().collect()
}

/// A layer the deck checks on which some shapes were not measured as drawn.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Inexact {
    pub layer: Layer,
    /// Polygons with an edge that is neither horizontal nor vertical, on a layer where a rule other
    /// than width, space and area takes them as their bounding box (those three measure the true
    /// outline).
    pub boxed: usize,
    /// Paths that no rule measures: the ones with a slanted segment, or without a width.
    pub paths: usize,
}

/// The checked layers whose result does not stand for the drawn shapes. Finding nothing there is
/// not evidence that the layer passes, and a violation there may be the bounding box's own.
pub fn inexact_layers(cell: &crate::layout::gds::Cell, rules: &Rules) -> Vec<Inexact> {
    let mut seen: BTreeMap<Layer, (usize, usize)> = BTreeMap::new();
    for e in &cell.elements {
        let (layer, boxed) = match e {
            Element::Boundary { layer, datatype, pts } => (Layer::new(*layer, *datatype), !is_manhattan(pts)),
            Element::Box { layer, boxtype, pts } => (Layer::new(*layer, *boxtype), !is_manhattan(pts)),
            Element::Path { layer, datatype, .. } => {
                let layer = Layer::new(*layer, *datatype);
                if rules.covers(layer) {
                    seen.entry(layer).or_default().1 += 1;
                }
                continue;
            }
            Element::Text { .. } | Element::Sref { .. } | Element::Aref { .. } => continue,
        };
        if boxed && boxes_angled(rules, layer) {
            seen.entry(layer).or_default().0 += 1;
        }
    }
    seen.into_iter().map(|(layer, (boxed, paths))| Inexact { layer, boxed, paths }).collect()
}

/// Does a rule on `layer` take an angled polygon as its bounding box? Width, space and area measure
/// the true outline; every other per-shape or merged-region rule does not.
fn boxes_angled(rules: &Rules, layer: Layer) -> bool {
    rules.density.contains_key(&layer)
        || rules.connect.iter().any(|(a, b)| *a == layer || *b == layer)
        || rules.antenna.iter().any(|a| a.conductor == layer || a.gate == layer)
        || rules.enclosure.iter().any(|e| e.inner == layer || e.outer == layer)
        || rules.span.iter().any(|s| s.cut == layer || s.metal == layer)
        || rules.venc.iter().any(|v| v.inner == layer || v.outer == layer)
        || rules.grid.iter().any(|g| g.layer == layer)
        || rules.track.iter().any(|t| t.layer == layer)
        || rules.corner.iter().any(|c| c.inner == layer || c.outer == layer)
        || rules.sep.iter().any(|s| s.layer == layer)
        || rules.c2c.iter().any(|c| c.layer == layer)
        || rules.runlen.iter().any(|r| r.layer == layer)
}

/// Run the rule deck over the flattened top cell of `lib`.
pub fn check_library(
    lib: &Library,
    top: Option<&str>,
    rules: &Rules,
) -> Result<Vec<Violation>, String> {
    check_library_parts(lib, top, rules).map(|(v, _)| v)
}

/// Copy every shape on a `union` source layer onto that union's target layer, before any rule runs.
/// The source shapes stay where they are, so rules on the sources still see each source alone.
pub fn add_unions(cell: &mut crate::layout::gds::Cell, rules: &Rules) {
    if rules.union.is_empty() {
        return;
    }
    let mut copies = Vec::new();
    for e in &cell.elements {
        let layer = match e {
            Element::Boundary { layer, datatype, .. } | Element::Path { layer, datatype, .. } => Layer::new(*layer, *datatype),
            Element::Box { layer, boxtype, .. } => Layer::new(*layer, *boxtype),
            _ => continue,
        };
        for u in rules.union.iter().filter(|u| u.sources.contains(&layer)) {
            let mut c = e.clone();
            match &mut c {
                Element::Boundary { layer, datatype, .. } | Element::Path { layer, datatype, .. } => {
                    *layer = u.target.num;
                    *datatype = u.target.dt;
                }
                Element::Box { layer, boxtype, .. } => {
                    *layer = u.target.num;
                    *boxtype = u.target.dt;
                }
                _ => {}
            }
            copies.push(c);
        }
    }
    cell.elements.extend(copies);
}

/// As [`check_library`], but also hands back the flattened cell.
///
/// Rendering violation views needs the same geometry the checks ran on. Flattening it a
/// second time would both cost real time on a full block and risk the views describing
/// slightly different geometry than the findings if the two paths ever diverged.
pub fn check_library_parts(
    lib: &Library,
    top: Option<&str>,
    rules: &Rules,
) -> Result<(Vec<Violation>, crate::layout::gds::Cell), String> {
    check_library_run(lib, top, rules, &Run::default())
}

/// As [`check_library_parts`], on `run.threads` threads and reporting each finished step. The
/// violations and their order do not depend on the number of threads.
pub fn check_library_run(
    lib: &Library,
    top: Option<&str>,
    rules: &Rules,
    run: &Run,
) -> Result<(Vec<Violation>, crate::layout::gds::Cell), String> {
    let top = pick_top(lib, top)?;
    let mut cell = flat(lib, &top)?;
    add_unions(&mut cell, rules);
    (run.progress)(&format!("{top}: {} shapes", cell.elements.len()));

    // shapes per layer: a rectilinear polygon as the rectangles that tile it, so coverage, grid and
    // the other per-shape rules see its true outline; an angled polygon as its bounding box (those
    // rules are reported as not measured as drawn, see `inexact_layers`)
    let mut by_layer: BTreeMap<Layer, Vec<Rect>> = BTreeMap::new();
    // each drawn shape's true area, and its bounding box (the area rule is per drawn shape)
    let mut areas: BTreeMap<Layer, Vec<(i64, Rect)>> = BTreeMap::new();
    // every drawn polygon of a layer that holds an angled one, for the true-outline width/space
    let mut angled: BTreeMap<Layer, Vec<Vec<(i32, i32)>>> = BTreeMap::new();
    for e in &cell.elements {
        let (layer, rect) = elem_rect(e);
        let Some(r) = rect else { continue };
        let pts = match e {
            Element::Boundary { pts, .. } | Element::Box { pts, .. } => pts,
            _ => continue,
        };
        areas.entry(layer).or_default().push((poly_area(pts), r));
        if Rect::from_boundary(pts).is_some() || !is_manhattan(pts) {
            by_layer.entry(layer).or_default().push(r);
        } else {
            let tiles = boolean::boolean_poly(std::slice::from_ref(pts), &[], Op::Or);
            // a shape with no area has no tiles; it keeps its box, as before
            if tiles.is_empty() {
                by_layer.entry(layer).or_default().push(r);
            } else {
                by_layer.entry(layer).or_default().extend(tiles);
            }
        }
        if !is_manhattan(pts) {
            angled.entry(layer).or_default();
        }
    }
    for e in &cell.elements {
        let (layer, pts) = match e {
            Element::Boundary { layer, datatype, pts } => (Layer::new(*layer, *datatype), pts),
            Element::Box { layer, boxtype, pts } => (Layer::new(*layer, *boxtype), pts),
            _ => continue,
        };
        if let Some(v) = angled.get_mut(&layer) {
            v.push(pts.clone());
        }
    }

    // True rectilinear polygons for every layer that needs a merged region (enclosure/venc/
    // corner outer, sep layer), unioned so checks measure against real geometry (a bounding
    // box would fill notches).
    let want = merged_layers(rules);
    let mut polys_by_layer: BTreeMap<Layer, Vec<Vec<(i32, i32)>>> = BTreeMap::new();
    if !want.is_empty() {
        for e in &cell.elements {
            let (layer, poly) = elem_poly(e);
            if want.contains(&layer) {
                if let Some(p) = poly {
                    polys_by_layer.entry(layer).or_default().push(p);
                }
            }
        }
    }
    let merged_outer = merged_regions(rules, &polys_by_layer, run);

    // one step per rule and layer; their order here is the order of the report
    let mut steps = Steps(Vec::new());
    let none: &[Rect] = &[];
    let drawn = |l: &Layer| by_layer.get(l).map_or(none, |v| v.as_slice());
    let merged = |l: &Layer| merged_outer.get(l).map_or(none, |v| v.as_slice());
    for (&layer, shapes) in &by_layer {
        // a layer with an angled shape: width and space on its true outline, the KLayout way
        if let Some(polys) = angled.get(&layer) {
            steps.add("outline", layer, Box::new(move |out| angled_width_space(layer, polys, rules, out)));
        } else {
            // width and spacing are both measured on the merged boundary (true outline): a wire
            // drawn as many rectangles is one wide shape, and same-wire geometry is not a gap.
            let tiles = merged(&layer);
            if let Some(&w) = rules.width.get(&layer) {
                steps.add("width", layer, Box::new(move |out| edge_spacing_check(layer.num, w, tiles, true, "width", out)));
            }
            if let Some(&s) = rules.space.get(&layer) {
                steps.add("space", layer, Box::new(move |out| edge_spacing_check(layer.num, s, tiles, false, "space", out)));
            }
        }
        // area is per drawn shape, measured on the shape itself, not its bounding box
        if let Some(&min_a) = rules.area.get(&layer) {
            let areas = areas.get(&layer).map_or(&[][..], |v| v.as_slice());
            steps.add("area", layer, Box::new(move |out| {
                out.extend(areas.iter().filter(|(area, _)| *area < min_a).map(|&(area, r)| Violation {
                    rule: "area",
                    layer: layer.num,
                    limit: min_a,
                    value: area,
                    a: r,
                    b: None,
                    edges: None,
                }));
            }));
        }
        if let Some(d) = rules.density.get(&layer) {
            steps.add("density", layer, Box::new(move |out| density_violations(layer.num, shapes, *d, out)));
        }
    }
    // antenna is a per-net (connectivity) check — needs all layers together
    if let Some(first) = rules.antenna.first() {
        let all: Vec<(Layer, Rect)> = by_layer
            .iter()
            .flat_map(|(&l, shapes)| shapes.iter().map(move |r| (l, *r)))
            .collect();
        steps.add("antenna", first.conductor, Box::new(move |out| {
            antenna_violations(&all, &rules.connect, &rules.antenna, out)
        }));
    }
    // enclosure is cross-layer: inner inside the merged outer region
    for rule in &rules.enclosure {
        let (inners, outer) = (drawn(&rule.inner), merged(&rule.outer));
        steps.add("enclosure", rule.inner, Box::new(move |out| enclosure_violations(rule, inners, outer, out)));
    }
    // span is cross-layer (a cut must span the width of the metal it sits on)
    for rule in &rules.span {
        let by_layer = &by_layer;
        steps.add("span", rule.cut, Box::new(move |out| span_violations(rule, by_layer, out)));
    }
    // venc is cross-layer (asymmetric via enclosure against the merged outer region)
    for rule in &rules.venc {
        let (inners, outer) = (drawn(&rule.inner), merged(&rule.outer));
        steps.add("venc", rule.inner, Box::new(move |out| venc_violations(rule, inners, outer, out)));
    }
    // corner is cross-layer: an inner via's corners must lie on the merged outer boundary
    for rule in &rules.corner {
        let (inners, outer) = (drawn(&rule.inner), merged(&rule.outer));
        steps.add("corner", rule.inner, Box::new(move |out| {
            let edges = outer_boundary_edges(outer);
            // de-duplicate coincident inner vias (merged semantics)
            let mut seen = std::collections::HashSet::new();
            let inners: Vec<Rect> =
                inners.iter().copied().filter(|r| seen.insert((r.x0, r.y0, r.x1, r.y1))).collect();
            corner_violations(rule.inner.num, &inners, &edges, out);
        }));
    }
    let contour = |tiles: &[Rect]| -> Vec<Edge> { trace_contours(tiles).iter().flat_map(|r| ring_edges(r)).collect() };
    // sep is per-layer directional edge spacing on the merged boundary
    for rule in &rules.sep {
        let tiles = merged(&rule.layer);
        steps.add("sep", rule.layer, Box::new(move |out| sep_violations(rule, &contour(tiles), out)));
    }
    // c2c is per-layer corner-to-corner spacing on the merged boundary
    for rule in &rules.c2c {
        let tiles = merged(&rule.layer);
        steps.add("c2c", rule.layer, Box::new(move |out| c2c_violations(rule, &contour(tiles), tiles, out)));
    }
    // runlen is per-layer parallel-run-length on the merged boundary
    for rule in &rules.runlen {
        let tiles = merged(&rule.layer);
        steps.add("runlen", rule.layer, Box::new(move |out| runlen_violations(rule, &contour(tiles), out)));
    }
    // grid is per-layer (vertices must lie on a manufacturing grid)
    for rule in &rules.grid {
        let shapes = drawn(&rule.layer);
        steps.add("grid", rule.layer, Box::new(move |out| grid_violations(rule, shapes, out)));
    }
    // track is per-layer (min-width wire centerlines must lie on the routing-track grid)
    for rule in &rules.track {
        let shapes = drawn(&rule.layer);
        steps.add("track", rule.layer, Box::new(move |out| track_violations(rule, shapes, out)));
    }
    let viols = run.all(steps.0).into_iter().flatten().collect();
    Ok((viols, cell))
}

/// The area of a drawn polygon (either orientation), in DB units².
fn poly_area(pts: &[(i32, i32)]) -> i64 {
    let n = if pts.len() >= 2 && pts.first() == pts.last() { pts.len() - 1 } else { pts.len() };
    let s: i128 = (0..n)
        .map(|i| {
            let (a, b) = (pts[i], pts[(i + 1) % n]);
            a.0 as i128 * b.1 as i128 - b.0 as i128 * a.1 as i128
        })
        .sum();
    (s.abs() / 2) as i64
}

/// Width and space on a layer that holds an angled shape, measured on its merged true outline (see
/// `angled`), each as a violation in the usual form: `width` marks the box around the two near
/// parts, `space` the near part of each edge.
fn angled_width_space(layer: Layer, polys: &[Vec<(i32, i32)>], rules: &Rules, out: &mut Vec<Violation>) {
    use crate::angled::{edge_pairs, merge, Relation, Seg};
    if !rules.width.contains_key(&layer) && !rules.space.contains_key(&layer) {
        return;
    }
    let merged = merge(polys);
    let rect = |s: &Seg| Rect {
        x0: s.p1.0.min(s.p2.0) as i32,
        y0: s.p1.1.min(s.p2.1) as i32,
        x1: s.p1.0.max(s.p2.0) as i32,
        y1: s.p1.1.max(s.p2.1) as i32,
    };
    let seg = |s: &Seg| [s.p1.0 as i32, s.p1.1 as i32, s.p2.0 as i32, s.p2.1 as i32];
    let union = |a: Rect, b: Rect| Rect {
        x0: a.x0.min(b.x0),
        y0: a.y0.min(b.y0),
        x1: a.x1.max(b.x1),
        y1: a.y1.max(b.y1),
    };
    if let Some(&d) = rules.width.get(&layer) {
        let ang = rules.width_angle.get(&layer).copied().unwrap_or(90.0);
        for p in edge_pairs(Relation::Width, d, ang, &merged) {
            let a = union(rect(&p.first), rect(&p.second));
            let edges = Some([seg(&p.first), seg(&p.second)]);
            out.push(Violation { rule: "width", layer: layer.num, limit: d, value: p.distance, a, b: None, edges });
        }
    }
    if let Some(&d) = rules.space.get(&layer) {
        let ang = rules.space_angle.get(&layer).copied().unwrap_or(90.0);
        for p in edge_pairs(Relation::Space, d, ang, &merged) {
            let (a, b) = (rect(&p.first), Some(rect(&p.second)));
            let edges = Some([seg(&p.first), seg(&p.second)]);
            out.push(Violation { rule: "space", layer: layer.num, limit: d, value: p.distance, a, b, edges });
        }
    }
}

/// Every violation as an ASCII results database (the format KLayout's marker browser reads), one
/// category per rule and layer, coordinates in DB units with `precision` DB units per micron. A
/// violation with known edges is an edge pair; any other is the box around its marked shapes.
pub fn write_rdb(viols: &[Violation], top: &str, precision: u32) -> String {
    let mut by: BTreeMap<(&str, i16), Vec<&Violation>> = BTreeMap::new();
    for v in viols {
        by.entry((v.rule, v.layer)).or_default().push(v);
    }
    let mut s = format!("{top} {precision}\n");
    for ((rule, layer), vs) in &by {
        let n = vs.len();
        let limit = vs[0].limit;
        s.push_str(&format!("{rule}_L{layer}\n{n} {n} 1\n{rule} on layer {layer}, limit {limit}\n"));
        for (k, v) in vs.iter().enumerate() {
            let k = k + 1;
            if let Some([e, f]) = v.edges {
                s.push_str(&format!("e {k} 2\n{} {} {} {}\n{} {} {} {}\n", e[0], e[1], e[2], e[3], f[0], f[1], f[2], f[3]));
            } else {
                let r = match v.b {
                    Some(b) => Rect { x0: v.a.x0.min(b.x0), y0: v.a.y0.min(b.y0), x1: v.a.x1.max(b.x1), y1: v.a.y1.max(b.y1) },
                    None => v.a,
                };
                s.push_str(&format!("p {k} 4\n{} {}\n{} {}\n{} {}\n{} {}\n", r.x0, r.y0, r.x1, r.y0, r.x1, r.y1, r.x0, r.y1));
            }
        }
    }
    s
}

/// Windowed metal-density check: tile the layer's bounding box into `window`-square
/// tiles (edge tiles clamped to the bbox), and flag any tile whose coverage —
/// `100·Σ(shape∩tile)/tile_area`, rounded — falls outside `min..=max` percent.
///
/// v0 sums per-shape overlaps **without unioning** the layer first, so overlapping
/// same-layer shapes can over-count coverage (the same not-pre-merged caveat as
/// width/space). Proper density unions the layer first; that is the depth pass.
fn density_violations(
    layer: i16,
    shapes: &[Rect],
    d: crate::rules::Density,
    out: &mut Vec<Violation>,
) {
    let Some(bb) = bbox(shapes) else { return };
    let w = d.window;
    let mut ty0 = bb.y0;
    while ty0 < bb.y1 {
        let ty1 = (ty0 + w as i32).min(bb.y1);
        let mut tx0 = bb.x0;
        while tx0 < bb.x1 {
            let tx1 = (tx0 + w as i32).min(bb.x1);
            let tile = Rect::new(tx0, ty0, tx1, ty1);
            let tile_area = (tx1 - tx0) as i64 * (ty1 - ty0) as i64;
            if tile_area > 0 {
                let covered: i64 = shapes.iter().map(|s| overlap_area(s, &tile)).sum();
                let pct = (100 * covered / tile_area).clamp(0, 100);
                if pct < d.min_pct {
                    out.push(Violation {
                        rule: "density",
                        layer,
                        limit: d.min_pct,
                        value: pct,
                        a: tile,
                        b: None,
                        edges: None,
                    });
                } else if pct > d.max_pct {
                    out.push(Violation {
                        rule: "density",
                        layer,
                        limit: d.max_pct,
                        value: pct,
                        a: tile,
                        b: None,
                        edges: None,
                    });
                }
            }
            tx0 = tx1.max(tx0 + 1);
        }
        ty0 = ty1.max(ty0 + 1);
    }
}

/// Area of a single rect in DB units².
fn rect_area(r: &Rect) -> i64 {
    (r.x1 - r.x0) as i64 * (r.y1 - r.y0) as i64
}

/// Enclosure: every `inner`-layer shape must sit inside an `outer`-layer shape with
/// at least `min` margin on all four sides. We take the *best* enclosing outer
/// (largest min-side margin); a `value` of `-1` flags an inner not enclosed by any
/// single outer shape.
///
/// v0 bound (honest): outer shapes are not pre-merged, so an inner enclosed only by
/// the *union* of two abutting outer rects reports as under-enclosed — same
/// not-pre-merged caveat as the geometry rules.
fn enclosure_violations(
    rule: &crate::rules::Enclosure,
    inners: &[Rect],
    outer: &[Rect],
    out: &mut Vec<Violation>,
) {
    if inners.is_empty() {
        return;
    }
    let idx = RegionIndex::build(outer);
    let m = rule.min as i32;
    for inner in inners {
        // one outer tile that holds the shape with its whole margin settles it: the shape is covered
        // and so is every side
        let grown = Rect { x0: inner.x0 - m, y0: inner.y0 - m, x1: inner.x1 + m, y1: inner.y1 + m };
        let holds = |t: &Rect| t.x0 <= grown.x0 && t.y0 <= grown.y0 && t.x1 >= grown.x1 && t.y1 >= grown.y1;
        if inner.x0 < inner.x1
            && inner.y0 < inner.y1
            && idx.overlaps(inner).into_iter().any(|i| holds(&outer[i as usize]))
        {
            continue;
        }
        // `inner` must sit inside the merged outer region; else the not-enclosed sentinel.
        if !covered(inner, outer, &idx) {
            out.push(Violation {
                rule: "enclosure",
                layer: rule.inner.num,
                limit: rule.min,
                value: -1,
                a: *inner,
                b: None,
                edges: None,
            });
            continue;
        }
        // min enclosure over the four sides (capped at `min`; adequate ⇒ no violation).
        let m = (0..4)
            .map(|s| side_margin(inner, s, outer, &idx, rule.min))
            .min()
            .unwrap_or(0);
        if m < rule.min {
            out.push(Violation {
                rule: "enclosure",
                layer: rule.inner.num,
                limit: rule.min,
                value: m,
                a: *inner,
                b: None,
                edges: None,
            });
        }
    }
}

/// Via-span: every `cut` shape sitting on a `metal` shape must span that metal's full
/// width (its shorter dimension) with edges coincident on both width-sides. Each cut is
/// matched to the metal it overlaps most; a cut on no metal is skipped (that is a
/// coverage rule, not this one). `value` is the total edge deviation in DB units — how
/// far the cut's two width-edges are from the metal's — and `limit` is 0 (must be
/// exact), so a cut that is narrower, shifted, or protruding past the metal all flag.
///
/// v0 bound (honest): metals are not pre-merged, so a wire drawn as abutting rects can
/// mis-measure the width under a cut; a square metal (no distinct width axis) uses the
/// x-axis by convention.
fn span_violations(
    rule: &crate::rules::Span,
    by_layer: &BTreeMap<Layer, Vec<Rect>>,
    out: &mut Vec<Violation>,
) {
    let Some(cuts) = by_layer.get(&rule.cut) else {
        return;
    };
    let empty = Vec::new();
    let metals = by_layer.get(&rule.metal).unwrap_or(&empty);
    for cut in cuts {
        // the metal this cut sits on = the metal shape it overlaps most
        let Some(m) = metals
            .iter()
            .filter(|m| overlap_area(cut, m) > 0)
            .max_by_key(|m| overlap_area(cut, m))
        else {
            continue; // no metal under this cut — not this rule's concern
        };
        // width axis = the metal's shorter dimension (x on a square, by convention);
        // the cut must span the metal edge-to-edge along it.
        let dev = if (m.x1 - m.x0) <= (m.y1 - m.y0) {
            (cut.x0 - m.x0).abs() as i64 + (cut.x1 - m.x1).abs() as i64
        } else {
            (cut.y0 - m.y0).abs() as i64 + (cut.y1 - m.y1).abs() as i64
        };
        if dev > 0 {
            out.push(Violation {
                rule: "span",
                layer: rule.cut.num,
                limit: 0,
                value: dev,
                a: *cut,
                b: Some(*m),
                edges: None,
            });
        }
    }
}

/// Asymmetric via-enclosure: every `inner` shape must be enclosed by a single `outer`
/// shape such that, on at least one axis, the enclosure on both opposite sides is ≥
/// `minor` and on at least one side is ≥ `major` — the generic "line-end / side" via
/// enclosure (a large enclosure along the routing direction, a small one across it,
/// required on only one axis). `value` is the best major-side enclosure the inner
/// actually achieves on a `minor`-qualifying axis (`-1` when no single outer encloses
/// it), and `limit` is `major`.
///
/// Margins are projection enclosures against the **merged** outer region (its true
/// rectilinear polygons unioned), so a landing pad flush on one side flags correctly and a
/// wire drawn as abutting rectangles does not spuriously over-report — matching a
/// merged-geometry checker. `value` is the best major-side enclosure on a `minor`-qualifying
/// axis (`0` when enclosed but no axis qualifies, `-1` when the inner is not inside the
/// merged outer at all).
fn venc_violations(
    rule: &crate::rules::Venc,
    inners: &[Rect],
    outer: &[Rect],
    out: &mut Vec<Violation>,
) {
    if inners.is_empty() {
        return;
    }
    let idx = RegionIndex::build(outer);
    for inner in inners {
        if !covered(inner, outer, &idx) {
            out.push(Violation {
                rule: "venc",
                layer: rule.inner.num,
                limit: rule.major,
                value: -1,
                a: *inner,
                b: None,
                edges: None,
            });
            continue;
        }
        // per-side enclosure against the merged outer region (capped at `major`).
        let l = side_margin(inner, 0, outer, &idx, rule.major);
        let r = side_margin(inner, 1, outer, &idx, rule.major);
        let b = side_margin(inner, 2, outer, &idx, rule.major);
        let t = side_margin(inner, 3, outer, &idx, rule.major);
        // an axis "qualifies" when both its opposite margins meet `minor`; its contribution
        // is then the larger of the two (the major side).
        let mut best_major: i64 = 0;
        if l.min(r) >= rule.minor {
            best_major = best_major.max(l.max(r));
        }
        if b.min(t) >= rule.minor {
            best_major = best_major.max(b.max(t));
        }
        if best_major < rule.major {
            out.push(Violation {
                rule: "venc",
                layer: rule.inner.num,
                limit: rule.major,
                value: best_major,
                a: *inner,
                b: None,
                edges: None,
            });
        }
    }
}

/// The four boundary edges of a via rectangle (direction is irrelevant to coincidence).
fn via_edges(v: &Rect) -> [Edge; 4] {
    [
        Edge {
            a: (v.x0, v.y0),
            b: (v.x1, v.y0),
        },
        Edge {
            a: (v.x1, v.y0),
            b: (v.x1, v.y1),
        },
        Edge {
            a: (v.x1, v.y1),
            b: (v.x0, v.y1),
        },
        Edge {
            a: (v.x0, v.y1),
            b: (v.x0, v.y0),
        },
    ]
}

/// Supporting line of an axis-aligned edge: `(0, y)` horizontal or `(1, x)` vertical.
fn edge_line(e: &Edge) -> (u8, i32) {
    if e.a.1 == e.b.1 {
        (0, e.a.1)
    } else {
        (1, e.a.0)
    }
}

fn shares_endpoint(a: &Edge, b: &Edge) -> bool {
    let ae = [a.a, a.b];
    ae.contains(&b.a) || ae.contains(&b.b)
}

/// Via-corner check: an `inner` shape is flagged when it has a corner where **both**
/// incident edges depart from the merged `outer` boundary — a convex corner not backed by
/// metal on either side (the via fails to match the metal outline there). `outer_edges` are
/// the merged outer boundary edges grouped by supporting line; `inners` are de-duplicated.
fn corner_violations(
    inner_layer: i16,
    inners: &[Rect],
    outer_edges: &HashMap<(u8, i32), Vec<Edge>>,
    out: &mut Vec<Violation>,
) {
    for via in inners {
        let mut local: Vec<Edge> = Vec::new();
        for k in [(0, via.y0), (0, via.y1), (1, via.x0), (1, via.x1)] {
            if let Some(es) = outer_edges.get(&k) {
                local.extend_from_slice(es);
            }
        }
        // portions of the via's edges that are NOT on the merged outer boundary
        let nonc = edges_not(&via_edges(via), &local);
        let nh: Vec<Edge> = nonc
            .iter()
            .copied()
            .filter(|e| e.axis() == Axis::Horizontal)
            .collect();
        let nv: Vec<Edge> = nonc
            .iter()
            .copied()
            .filter(|e| e.axis() == Axis::Vertical)
            .collect();
        // a convex corner where a non-coincident H edge meets a non-coincident V edge
        if nh.iter().any(|h| nv.iter().any(|v| shares_endpoint(h, v))) {
            out.push(Violation {
                rule: "corner",
                layer: inner_layer,
                limit: 0,
                value: 1,
                a: *via,
                b: None,
                edges: None,
            });
        }
    }
}

/// The merged outer boundary edges (from the merged region tiles), grouped by supporting
/// line for per-via lookup.
fn outer_boundary_edges(tiles: &[Rect]) -> HashMap<(u8, i32), Vec<Edge>> {
    let mut by_line: HashMap<(u8, i32), Vec<Edge>> = HashMap::new();
    for ring in trace_contours(tiles) {
        for e in ring_edges(&ring) {
            by_line.entry(edge_line(&e)).or_default().push(e);
        }
    }
    by_line
}

/// The empty gap rectangle between two facing parallel edges (their space polygon).
fn gap_rect(a: &Edge, b: &Edge, horizontal: bool) -> Rect {
    if horizontal {
        let xl = a.a.0.min(a.b.0).max(b.a.0.min(b.b.0));
        let xr = a.a.0.max(a.b.0).min(b.a.0.max(b.b.0));
        Rect {
            x0: xl,
            y0: a.a.1.min(b.a.1),
            x1: xr,
            y1: a.a.1.max(b.a.1),
        }
    } else {
        let yl = a.a.1.min(a.b.1).max(b.a.1.min(b.b.1));
        let yr = a.a.1.max(a.b.1).min(b.a.1.max(b.b.1));
        Rect {
            x0: a.a.0.min(b.a.0),
            y0: yl,
            x1: a.a.0.max(b.a.0),
            y1: yr,
        }
    }
}

fn ring_area2(ring: &[(i32, i32)]) -> i64 {
    (0..ring.len().saturating_sub(1))
        .map(|i| ring[i].0 as i64 * ring[i + 1].1 as i64 - ring[i + 1].0 as i64 * ring[i].1 as i64)
        .sum()
}

fn ring_bbox(ring: &[(i32, i32)]) -> Rect {
    let (mut x0, mut y0, mut x1, mut y1) = (i32::MAX, i32::MAX, i32::MIN, i32::MIN);
    for &(x, y) in ring {
        x0 = x0.min(x);
        y0 = y0.min(y);
        x1 = x1.max(x);
        y1 = y1.max(y);
    }
    Rect { x0, y0, x1, y1 }
}

/// Parallel-run-length: where same-layer edges face across a gap < `space`, the merged
/// run's extent along the run direction must be ≥ `min_run`; shorter runs violate. Done
/// per orientation (horizontal-edge gaps run in x, vertical-edge gaps in y): build the gap
/// rectangles, merge them, and flag each merged run shorter than `min_run`.
fn runlen_violations(rule: &crate::rules::RunLen, edges: &[Edge], out: &mut Vec<Violation>) {
    for horizontal in [true, false] {
        let cls: Vec<Edge> = edges
            .iter()
            .copied()
            .filter(|e| (e.axis() == Axis::Horizontal) == horizontal)
            .collect();
        let gaps: Vec<Vec<(i32, i32)>> = separation(&cls, &cls, rule.space)
            .iter()
            .map(|(a, b)| gap_rect(a, b, horizontal).as_boundary())
            .collect();
        let tiles = boolean::boolean_poly(&gaps, &[], Op::Or);
        for ring in trace_contours(&tiles) {
            if ring_area2(&ring) <= 0 {
                continue; // outer rings are the runs
            }
            let bb = ring_bbox(&ring);
            let run = (if horizontal {
                bb.x1 - bb.x0
            } else {
                bb.y1 - bb.y0
            }) as i64;
            if run < rule.min_run {
                out.push(Violation {
                    rule: "runlen",
                    layer: rule.layer.num,
                    limit: rule.min_run,
                    value: run,
                    a: bb,
                    b: None,
                    edges: None,
                });
            }
        }
    }
}

/// Manufacturing-grid check: every layer vertex must lie on the grid — its x a multiple
/// of `xpitch`, its y a multiple of `ypitch` (a pitch of 1 leaves that axis free).
/// Collinear off-grid edges are merged first (a wire drawn as many abutting rects is one
/// edge), then each merged edge's two endpoint vertices are flagged (deduplicated) — so
/// the count matches a merged-geometry vertex check like KLayout's `ongrid`.
fn grid_violations(rule: &crate::rules::Grid, shapes: &[Rect], out: &mut Vec<Violation>) {
    // group off-grid edge segments by their fixed coordinate:
    //   vertical edges (fixed x, spanning y) checked against xpitch;
    //   horizontal edges (fixed y, spanning x) checked against ypitch.
    let mut vert: BTreeMap<i32, Vec<(i32, i32)>> = BTreeMap::new();
    let mut horiz: BTreeMap<i32, Vec<(i32, i32)>> = BTreeMap::new();
    for r in shapes {
        if r.x0 as i64 % rule.xpitch != 0 {
            vert.entry(r.x0).or_default().push((r.y0, r.y1));
        }
        if r.x1 as i64 % rule.xpitch != 0 {
            vert.entry(r.x1).or_default().push((r.y0, r.y1));
        }
        if r.y0 as i64 % rule.ypitch != 0 {
            horiz.entry(r.y0).or_default().push((r.x0, r.x1));
        }
        if r.y1 as i64 % rule.ypitch != 0 {
            horiz.entry(r.y1).or_default().push((r.x0, r.x1));
        }
    }
    let mut pts = std::collections::BTreeSet::new();
    merged_edge_endpoints(true, vert, &mut pts);
    merged_edge_endpoints(false, horiz, &mut pts);
    for (x, y) in pts {
        out.push(Violation {
            rule: "grid",
            layer: rule.layer.num,
            limit: 0,
            value: 0,
            a: Rect::new(x, y, x, y),
            b: None,
            edges: None,
        });
    }
}

/// Routing-track centerline: a **minimum-width** wire (its short dimension equal to
/// `width`) must be centered on the routing-track grid — its centerline, on the width
/// axis, a multiple of `pitch` offset by `offset`. Only min-width wires whose width-edges
/// are on the `width` grid are checked (wider wires, and off-grid edges, are other rules'
/// concern). The width axis is the shorter dimension (a tie defaults to y).
///
/// Collinear off-track min-width wire segments are merged first (a wire drawn as many
/// abutting rects is one wire), so the count matches a merged-geometry check; one violation
/// is emitted per merged wire.
fn track_violations(rule: &crate::rules::Track, shapes: &[Rect], out: &mut Vec<Violation>) {
    // off-track wires grouped by centerline: horizontal (y-centerline → x-spans) and
    // vertical (x-centerline → y-spans).
    let mut horiz: BTreeMap<i64, Vec<(i32, i32)>> = BTreeMap::new();
    let mut vert: BTreeMap<i64, Vec<(i32, i32)>> = BTreeMap::new();
    for r in shapes {
        let (w, h) = ((r.x1 - r.x0) as i64, (r.y1 - r.y0) as i64);
        if w.min(h) != rule.width {
            continue; // only 1x (minimum-width) wires
        }
        // width axis = the shorter dimension (horizontal wire → y, vertical → x; tie → y)
        let horizontal = h <= w;
        let (lo, hi) = if horizontal {
            (r.y0 as i64, r.y1 as i64)
        } else {
            (r.x0 as i64, r.x1 as i64)
        };
        if lo % rule.width != 0 || hi % rule.width != 0 {
            continue; // width-edges off the width grid → a grid rule's concern, not this
        }
        let cl = (lo + hi) / 2;
        if (cl - rule.offset).rem_euclid(rule.pitch) != 0 {
            if horizontal {
                horiz.entry(cl).or_default().push((r.x0, r.x1));
            } else {
                vert.entry(cl).or_default().push((r.y0, r.y1));
            }
        }
    }
    let half = (rule.width / 2) as i32;
    emit_merged_track(true, horiz, half, rule.layer.num, out);
    emit_merged_track(false, vert, half, rule.layer.num, out);
}

/// Merge collinear abutting/overlapping wire spans per centerline and emit one `track`
/// violation per merged wire. `horizontal` → centerline is a y value with x-spans.
fn emit_merged_track(
    horizontal: bool,
    by_cl: BTreeMap<i64, Vec<(i32, i32)>>,
    half: i32,
    layer: i16,
    out: &mut Vec<Violation>,
) {
    for (cl, mut spans) in by_cl {
        spans.sort_unstable();
        let mut cur = spans[0];
        let mut segs = Vec::new();
        for s in spans.into_iter().skip(1) {
            if s.0 <= cur.1 {
                cur.1 = cur.1.max(s.1);
            } else {
                segs.push(cur);
                cur = s;
            }
        }
        segs.push(cur);
        let cl = cl as i32;
        for (a, b) in segs {
            let rect = if horizontal {
                Rect::new(a, cl - half, b, cl + half)
            } else {
                Rect::new(cl - half, a, cl + half, b)
            };
            out.push(Violation {
                rule: "track",
                layer,
                limit: 0,
                value: 0,
                a: rect,
                b: None,
                edges: None,
            });
        }
    }
}

/// Merge collinear edge segments (same fixed coordinate, overlapping/abutting spans) and
/// collect the two endpoint vertices of each merged segment into `pts` (deduplicated).
/// `x_fixed` picks the axis: `true` = vertical edges keyed by x with y-spans.
fn merged_edge_endpoints(
    x_fixed: bool,
    by_coord: BTreeMap<i32, Vec<(i32, i32)>>,
    pts: &mut std::collections::BTreeSet<(i32, i32)>,
) {
    for (coord, mut spans) in by_coord {
        spans.sort_unstable();
        let mut cur = spans[0];
        let mut segs = Vec::new();
        for s in spans.into_iter().skip(1) {
            if s.0 <= cur.1 {
                cur.1 = cur.1.max(s.1); // overlap or abut -> extend
            } else {
                segs.push(cur);
                cur = s;
            }
        }
        segs.push(cur);
        for (a, b) in segs {
            if x_fixed {
                pts.insert((coord, a));
                pts.insert((coord, b));
            } else {
                pts.insert((a, coord));
                pts.insert((b, coord));
            }
        }
    }
}

/// Two rects are electrically touching if they overlap or abut (`spacing` returns
/// `None` exactly then).
fn touch_or_overlap(a: &Rect, b: &Rect) -> bool {
    spacing(a, b).is_none()
}

/// A fill candidate keeps at least `gap` clearance from `other` (strictly: they are
/// separated by ≥ `gap`, never overlapping/touching).
fn keeps_gap(a: &Rect, other: &Rect, gap: i64) -> bool {
    matches!(spacing(a, other), Some(d) if d >= gap)
}

/// **Metal-fill generator** (the fix paired with the density *check*): for each fill
/// rule, tile each `window` that is below `target%` with `size`-square fill shapes
/// that keep `gap` clearance from existing geometry and from each other, until the
/// window reaches the target (or its grid is exhausted). Returns the input library
/// with the fill added to `top`, plus the number of fill shapes placed.
///
/// v0 bounds (honest): clearance to existing geometry uses a `RegionIndex` (rechecked
/// exactly); clearance to already-placed fill stays a linear scan (a live index is
/// depth); fill goes on the rule's layer at datatype 0 (a dedicated fill datatype is a
/// follow-up); the fill region is the design bounding box.
pub fn fill_library(
    lib: &Library,
    top: Option<&str>,
    rules: &Rules,
) -> Result<(Library, usize), String> {
    let top = pick_top(lib, top)?;
    let cell = flat(lib, &top)?;

    let mut by_layer: BTreeMap<Layer, Vec<Rect>> = BTreeMap::new();
    let mut all: Vec<Rect> = Vec::new();
    for e in &cell.elements {
        if let (layer, Some(r)) = elem_rect(e) {
            by_layer.entry(layer).or_default().push(r);
            all.push(r);
        }
    }
    let region = match bbox(&all) {
        Some(b) => b,
        None => return Ok((lib.clone(), 0)), // empty cell — nothing to fill
    };

    let mut new_elems: Vec<Element> = Vec::new();
    for rule in &rules.fill {
        let empty = Vec::new();
        let existing = by_layer.get(&rule.layer).unwrap_or(&empty);
        let placed = fill_region(rule, &region, existing);
        for r in &placed {
            new_elems.push(Element::Boundary {
                layer: rule.layer.num,
                datatype: rule.layer.dt,
                pts: r.as_boundary(),
            });
        }
    }

    let n = new_elems.len();
    let mut out = lib.clone();
    if let Some(c) = out.cells.iter_mut().find(|c| c.name == top) {
        c.elements.extend(new_elems);
    }
    Ok((out, n))
}

/// Place fill squares for one rule over `region`, honoring clearance to `existing`.
fn fill_region(rule: &crate::rules::Fill, region: &Rect, existing: &[Rect]) -> Vec<Rect> {
    let (size, gap, win) = (rule.size as i32, rule.gap, rule.window as i32);
    let pitch = size + gap.max(0) as i32;
    let mut placed: Vec<Rect> = Vec::new();
    // Index the static existing geometry so each candidate's clearance test touches
    // only nearby shapes (rechecked with the exact `keeps_gap`) rather than all of
    // them. `placed` grows as we go, so it stays a linear scan (a live index is depth).
    let existing_idx = RegionIndex::build(existing);

    let mut wy0 = region.y0;
    while wy0 < region.y1 {
        let wy1 = (wy0 + win).min(region.y1);
        let mut wx0 = region.x0;
        while wx0 < region.x1 {
            let wx1 = (wx0 + win).min(region.x1);
            let window = Rect::new(wx0, wy0, wx1, wy1);
            let win_area = rect_area(&window);
            let target_area = rule.target_pct * win_area / 100;
            let mut covered: i64 = existing.iter().map(|s| overlap_area(s, &window)).sum();

            let mut fy = wy0;
            while fy + size <= wy1 && covered < target_area {
                let mut fx = wx0;
                while fx + size <= wx1 && covered < target_area {
                    let cand = Rect::new(fx, fy, fx + size, fy + size);
                    // halo ≥ 1 so an abutting shape (gap 0, zero-area overlap) is still
                    // a candidate; keeps_gap then makes the exact accept/reject call.
                    let clears_existing = existing_idx
                        .within(&cand, gap.max(1) as i32, None)
                        .iter()
                        .all(|&id| keeps_gap(&cand, &existing[id as usize], gap));
                    if clears_existing && placed.iter().all(|s| keeps_gap(&cand, s, gap)) {
                        covered += rect_area(&cand);
                        placed.push(cand);
                    }
                    fx += pitch;
                }
                fy += pitch;
            }
            wx0 = wx1.max(wx0 + 1);
        }
        wy0 = wy1.max(wy0 + 1);
    }
    placed
}

/// Minimal union-find for net extraction.
struct UnionFind {
    parent: Vec<usize>,
}
impl UnionFind {
    fn new(n: usize) -> UnionFind {
        UnionFind {
            parent: (0..n).collect(),
        }
    }
    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]]; // path halving
            x = self.parent[x];
        }
        x
    }
    fn union(&mut self, a: usize, b: usize) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.parent[ra] = rb;
        }
    }
}

/// Antenna check: extract nets (union-find over shapes that overlap on the same
/// layer, or on a `connect`-declared layer pair), then for each net flag any
/// conductor-layer area that exceeds `max_ratio ×` the connected gate-layer area.
///
/// v0 bounds (honest): connectivity uses a `RegionIndex` for the touch/overlap
/// candidate search (rechecked exactly); the ratio is single-conductor-layer (not the
/// cumulative per-metal-layer charge model), and a net with conductor but no gate
/// is treated as not-applicable rather than flagged.
fn antenna_violations(
    all: &[(Layer, Rect)],
    connect: &[(Layer, Layer)],
    rules: &[crate::rules::Antenna],
    out: &mut Vec<Violation>,
) {
    let n = all.len();
    let connects = |la: Layer, lb: Layer| -> bool {
        la == lb
            || connect
                .iter()
                .any(|&(x, y)| (x == la && y == lb) || (x == lb && y == la))
    };
    // Connectivity only unions shapes that touch/overlap; a RegionIndex over all
    // shapes returns the touching candidates (halo of 1 dbu catches abutment too),
    // rechecked exactly — near-linear instead of all-pairs, same union result.
    let rects: Vec<Rect> = all.iter().map(|&(_, r)| r).collect();
    let idx = RegionIndex::build(&rects);
    let mut uf = UnionFind::new(n);
    for i in 0..n {
        for jd in idx.within(&all[i].1, 1, Some(i as u32)) {
            let j = jd as usize;
            if j <= i {
                continue;
            }
            let (li, ri) = all[i];
            let (lj, rj) = all[j];
            if connects(li, lj) && touch_or_overlap(&ri, &rj) {
                uf.union(i, j);
            }
        }
    }
    // group shape indices by net root
    let mut nets: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for i in 0..n {
        let root = uf.find(i);
        nets.entry(root).or_default().push(i);
    }
    for idxs in nets.values() {
        for rule in rules {
            let gate_area: i64 = idxs
                .iter()
                .filter(|&&i| all[i].0 == rule.gate)
                .map(|&i| rect_area(&all[i].1))
                .sum();
            if gate_area <= 0 {
                continue; // no gate on this net — antenna ratio is not applicable
            }
            let cond: Vec<Rect> = idxs
                .iter()
                .filter(|&&i| all[i].0 == rule.conductor)
                .map(|&i| all[i].1)
                .collect();
            let cond_area: i64 = cond.iter().map(rect_area).sum();
            if cond_area <= 0 {
                continue;
            }
            let ratio = cond_area as f64 / gate_area as f64;
            if ratio > rule.max_ratio {
                let net_bbox = bbox(&cond).unwrap_or(all[idxs[0]].1);
                out.push(Violation {
                    rule: "antenna",
                    layer: rule.conductor.num,
                    // value / limit carried as centi-ratio (×100) — the report divides.
                    value: (ratio * 100.0).round() as i64,
                    limit: (rule.max_ratio * 100.0).round() as i64,
                    a: net_bbox,
                    b: None,
                    edges: None,
                });
            }
        }
    }
}

/// Bounding box of a set of rects.
fn bbox(shapes: &[Rect]) -> Option<Rect> {
    let first = shapes.first()?;
    let mut b = *first;
    for r in &shapes[1..] {
        b.x0 = b.x0.min(r.x0);
        b.y0 = b.y0.min(r.y0);
        b.x1 = b.x1.max(r.x1);
        b.y1 = b.y1.max(r.y1);
    }
    Some(b)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::gds::{Cell, Element};

    fn rect_elem(layer: i16, x0: i32, y0: i32, x1: i32, y1: i32) -> Element {
        Element::Boundary {
            layer,
            datatype: 0,
            pts: vec![(x0, y0), (x1, y0), (x1, y1), (x0, y1), (x0, y0)],
        }
    }

    fn lib_with(elems: Vec<Element>) -> Library {
        Library {
            cells: vec![Cell {
                name: "top".into(),
                elements: elems,
            }],
            ..Library::default()
        }
    }

    /// An angled neck far below the minimum width. It used to be measured as its bounding box and
    /// found nothing; width now measures the true outline (as KLayout's `width` does) and finds the
    /// 30-wide neck. A rule that still takes the bounding box (density here) keeps the layer reported.
    #[test]
    fn an_angled_neck_is_measured_and_a_boxing_rule_is_still_reported() {
        let neck = Element::Boundary {
            layer: 66,
            datatype: 0,
            pts: vec![(0, 250), (5000, 15), (10000, 250), (10000, -250), (5000, -15), (0, -250), (0, 250)],
        };
        let lib = lib_with(vec![neck]);
        let rules = Rules::parse("width 66 69\n").unwrap();
        let (viols, cell) = check_library_parts(&lib, None, &rules).unwrap();
        assert!(viols.iter().any(|v| v.rule == "width" && v.value == 30), "the neck: {viols:?}");
        assert!(viols.iter().all(|v| v.value < 69), "{viols:?}");
        assert!(inexact_layers(&cell, &rules).is_empty(), "width measures the true outline");
        let rules = Rules::parse("width 66 69\ndensity 66 0 100 100000\n").unwrap();
        let (_, cell) = check_library_parts(&lib, None, &rules).unwrap();
        assert_eq!(inexact_layers(&cell, &rules), vec![Inexact { layer: Layer::new(66, 0), boxed: 1, paths: 0 }]);
    }

    #[test]
    fn a_slanted_path_on_a_checked_layer_is_reported_and_rectilinear_shapes_are_not() {
        let path = Element::Path { layer: 66, datatype: 0, width: 30, pts: vec![(0, 0), (1000, 500)] };
        let ell = Element::Boundary {
            layer: 66,
            datatype: 0,
            pts: vec![(0, 100), (300, 100), (300, 200), (100, 200), (100, 400), (0, 400), (0, 100)],
        };
        let rules = Rules::parse("width 66 69\n").unwrap();
        let (_, cell) = check_library_parts(&lib_with(vec![path, ell.clone()]), None, &rules).unwrap();
        assert_eq!(inexact_layers(&cell, &rules), vec![Inexact { layer: Layer::new(66, 0), boxed: 0, paths: 1 }]);
        let (_, cell) = check_library_parts(&lib_with(vec![ell, rect_elem(66, 500, 0, 600, 100)]), None, &rules).unwrap();
        assert!(inexact_layers(&cell, &rules).is_empty());
        // a layer no rule checks is `unchecked_layers`' to report, not this one's
        let (_, cell) = check_library_parts(&lib_with(vec![Element::Path { layer: 7, datatype: 0, width: 30, pts: vec![(0, 0), (9, 0)] }]), None, &rules).unwrap();
        assert!(inexact_layers(&cell, &rules).is_empty());
    }

    /// An L-shape's area and coverage are its own, not its bounding box's. Its bounding box is
    /// 300 x 300 = 90000; the L is 300x100 + 100x200 = 50000.
    #[test]
    fn an_l_shape_is_measured_by_its_own_area_and_coverage() {
        let ell = Element::Boundary {
            layer: 66,
            datatype: 0,
            pts: vec![(0, 0), (300, 0), (300, 100), (100, 100), (100, 300), (0, 300), (0, 0)],
        };
        // area: under a 60000 minimum, as drawn (its box would pass)
        let v = check_library(&lib_with(vec![ell.clone()]), None, &Rules::parse("area 66 60000\n").unwrap()).unwrap();
        assert_eq!(v.iter().map(|v| (v.rule, v.value)).collect::<Vec<_>>(), vec![("area", 50000)]);
        // density over one 300-wide window: 50000 / 90000 = 55%, inside 10..60 (the box would read 100%)
        let v = check_library(&lib_with(vec![ell]), None, &Rules::parse("density 66 10 60 300\n").unwrap()).unwrap();
        assert!(v.is_empty(), "{v:?}");
    }

    /// An angled shape's area is its own too: a right triangle of legs 400 has area 80000.
    #[test]
    fn an_angled_shape_is_measured_by_its_own_area() {
        let tri = Element::Boundary { layer: 66, datatype: 0, pts: vec![(0, 0), (400, 0), (0, 400), (0, 0)] };
        let v = check_library(&lib_with(vec![tri]), None, &Rules::parse("area 66 100000\n").unwrap()).unwrap();
        assert_eq!(v.iter().map(|v| (v.rule, v.value)).collect::<Vec<_>>(), vec![("area", 80000)]);
    }

    /// An angled width violation keeps the two edges it measured, and the results database writes
    /// it as that edge pair.
    #[test]
    fn an_angled_violation_keeps_its_edges_for_the_results_database() {
        let neck = vec![(0, 0), (200, 0), (235, 35), (265, 35), (300, 0), (500, 0), (500, 100), (300, 100), (265, 65), (235, 65), (200, 100), (0, 100), (0, 0)];
        let el = Element::Boundary { layer: 1, datatype: 0, pts: neck };
        let v = check_library(&lib_with(vec![el]), None, &Rules::parse("width 1 69\n").unwrap()).unwrap();
        assert!(!v.is_empty() && v.iter().all(|v| v.edges.is_some()), "{v:?}");
        let rdb = write_rdb(&v, "top", 1000);
        assert!(rdb.starts_with("top 1000\nwidth_L1\n"), "{rdb}");
        assert_eq!(rdb.matches("\ne ").count(), v.len(), "{rdb}");
    }

    /// The results database lists every violation, past the text report's 200, one category per
    /// rule and layer.
    #[test]
    fn the_results_database_lists_every_violation() {
        let els: Vec<Element> = (0..250).map(|k| rect_elem(66, k * 1000, 0, k * 1000 + 50, 400)).collect();
        let v = check_library(&lib_with(els), None, &Rules::parse("width 66 100\n").unwrap()).unwrap();
        assert_eq!(v.len(), 250);
        let rdb = write_rdb(&v, "top", 1000);
        assert!(rdb.contains("width_L66\n250 250 1\n"), "{}", &rdb[..200]);
        assert_eq!(rdb.matches("\np ").count(), 250);
    }

    #[test]
    fn catches_min_width() {
        // layer 66: a 50-wide (x) × 400-tall shape; min width 100 -> violation
        let lib = lib_with(vec![rect_elem(66, 0, 0, 50, 400)]);
        let rules = Rules::parse("width 66 100\n").unwrap();
        let v = check_library(&lib, None, &rules).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].value, v[0].limit), ("width", 50, 100));
    }

    #[test]
    fn wide_enough_passes() {
        let lib = lib_with(vec![rect_elem(66, 0, 0, 200, 400)]);
        let rules = Rules::parse("width 66 100\n").unwrap();
        assert!(check_library(&lib, None, &rules).unwrap().is_empty());
    }

    #[test]
    fn catches_min_space() {
        // two met1 (layer 68) wires 60 apart in x, overlapping in y; min space 100
        let lib = lib_with(vec![
            rect_elem(68, 0, 0, 100, 100),
            rect_elem(68, 160, 0, 260, 100),
        ]);
        let rules = Rules::parse("space 68 100\n").unwrap();
        let v = check_library(&lib, None, &rules).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].value, v[0].limit), ("space", 60, 100));
        assert!(v[0].b.is_some());
    }

    /// A spacing rule that counts drawn metal and its filler together ("drawing + filler space")
    /// is written on a union layer. The gap between a drawn and a filler shape then counts; the
    /// drawn layer's own rules still see the drawn shapes alone.
    #[test]
    fn union_counts_drawn_and_filler_together_and_leaves_the_sources_alone() {
        let mut filler = rect_elem(68, 160, 0, 260, 100);
        if let Element::Boundary { datatype, .. } = &mut filler {
            *datatype = 22;
        }
        let lib = lib_with(vec![rect_elem(68, 0, 0, 100, 100), filler]);
        let on_union = Rules::parse("union 1068/0 68/0 68/22\nspace 1068/0 100\n").unwrap();
        let v = check_library(&lib, None, &on_union).unwrap();
        assert_eq!(v.len(), 1, "drawn to filler, 60 apart: {v:?}");
        assert_eq!((v[0].layer, v[0].value, v[0].limit), (1068, 60, 100));
        let drawn_only = Rules::parse("union 1068/0 68/0 68/22\nspace 68/0 100\n").unwrap();
        assert!(check_library(&lib, None, &drawn_only).unwrap().is_empty(), "the drawn layer alone has one shape");
    }

    #[test]
    fn union_refuses_a_target_that_is_a_source_or_feeds_another_union() {
        assert!(Rules::parse("union 68/0 68/0 68/22\n").is_err());
        assert!(Rules::parse("union 1068/0\n").is_err());
        assert!(Rules::parse("union 1068/0 68/0\nunion 2068/0 1068/0\n").is_err());
        let r = Rules::parse("union 1068/0 68/0 68/22\nspace 1068/0 100\n").unwrap();
        assert!(r.covers(Layer::new(68, 22)), "a union source is checked through its target");
        assert!(!Rules::parse("union 1068/0 68/0 68/22\nspace 70 100\n").unwrap().covers(Layer::new(68, 22)), "but only if the target has a rule");
    }

    #[test]
    fn catches_min_area() {
        // a 50×50 = 2500 dbu² pad on layer 72; min area 10000 -> violation
        let lib = lib_with(vec![rect_elem(72, 0, 0, 50, 50)]);
        let rules = Rules::parse("area 72 10000\n").unwrap();
        let v = check_library(&lib, None, &rules).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].value, v[0].limit), ("area", 2500, 10000));
    }

    #[test]
    fn density_below_min_flags_the_window() {
        // two small shapes in a wide bbox -> sparse coverage. bbox 0..1000 × 0..100,
        // one 1000-window tile, covered 20000 / 100000 = 20%. min 50% -> violation.
        let lib = lib_with(vec![
            rect_elem(70, 0, 0, 100, 100),
            rect_elem(70, 900, 0, 1000, 100),
        ]);
        let rules = Rules::parse("density 70 50 90 1000\n").unwrap();
        let v = check_library(&lib, None, &rules).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].value, v[0].limit), ("density", 20, 50));
    }

    #[test]
    fn density_above_max_flags_the_window() {
        // a solid fill: 100% coverage in its bbox; max 70% -> violation reporting 100%.
        let lib = lib_with(vec![rect_elem(71, 0, 0, 1000, 100)]);
        let rules = Rules::parse("density 71 10 70 1000\n").unwrap();
        let v = check_library(&lib, None, &rules).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].value, v[0].limit), ("density", 100, 70));
    }

    #[test]
    fn density_in_range_passes() {
        // bbox 0..1000 × 0..100; a 500-wide fill covers 50%. A degenerate far edge at
        // x=1000 only widens the bbox (zero area). 50% is within 10–90% -> clean.
        let lib = lib_with(vec![
            rect_elem(70, 0, 0, 500, 100),
            rect_elem(70, 1000, 0, 1000, 100),
        ]);
        let rules = Rules::parse("density 70 10 90 1000\n").unwrap();
        assert!(check_library(&lib, None, &rules).unwrap().is_empty());
    }

    #[test]
    fn catches_antenna_ratio() {
        // gate poly (layer 5, area 100) connected to a big metal (layer 68, area
        // 50000) via `connect 5 68`. ratio 500 > max 100 -> antenna violation.
        let lib = lib_with(vec![
            rect_elem(5, 0, 0, 10, 10),    // gate, area 100
            rect_elem(68, 0, 0, 500, 100), // conductor, area 50000, overlaps the gate
        ]);
        let rules = Rules::parse("connect 5 68\nantenna 68 5 100\n").unwrap();
        let v = check_library(&lib, None, &rules).unwrap();
        assert_eq!(v.len(), 1, "{v:?}");
        assert_eq!(v[0].rule, "antenna");
        assert_eq!(v[0].layer, 68);
        assert_eq!(v[0].value, 50000); // centi-ratio: 500.00
        assert_eq!(v[0].limit, 10000); // centi-ratio: 100.00
    }

    #[test]
    fn antenna_under_ratio_passes_and_no_gate_is_skipped() {
        // (a) within ratio: metal area 4000 / gate 100 = 40 < max 100 -> clean.
        let ok = lib_with(vec![
            rect_elem(5, 0, 0, 10, 10),
            rect_elem(68, 0, 0, 400, 10),
        ]);
        let rules = Rules::parse("connect 5 68\nantenna 68 5 100\n").unwrap();
        assert!(check_library(&ok, None, &rules).unwrap().is_empty());

        // (b) conductor but no gate on the net -> antenna not applicable, no flag.
        let nogate = lib_with(vec![rect_elem(68, 0, 0, 9000, 100)]);
        assert!(check_library(&nogate, None, &rules).unwrap().is_empty());
    }

    #[test]
    fn antenna_needs_connectivity_disconnected_net_is_safe() {
        // gate and a huge metal that do NOT overlap and have no connect path ->
        // different nets -> the metal has no gate -> not flagged.
        let lib = lib_with(vec![
            rect_elem(5, 0, 0, 10, 10),            // gate near origin
            rect_elem(68, 5000, 5000, 9000, 6000), // metal far away, disjoint
        ]);
        let rules = Rules::parse("connect 5 68\nantenna 68 5 1\n").unwrap();
        assert!(
            check_library(&lib, None, &rules).unwrap().is_empty(),
            "disjoint -> no shared net"
        );
    }

    #[test]
    fn enclosure_margin_pass_and_fail() {
        // outer 68 box 0..200, inner 66 box 50..150 -> 50 margin on every side
        let lib = lib_with(vec![
            rect_elem(68, 0, 0, 200, 200),
            rect_elem(66, 50, 50, 150, 150),
        ]);
        assert!(
            check_library(&lib, None, &Rules::parse("enclosure 68 66 40\n").unwrap())
                .unwrap()
                .is_empty()
        );
        let v = check_library(&lib, None, &Rules::parse("enclosure 68 66 60\n").unwrap()).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].value, v[0].limit), ("enclosure", 50, 60));
    }

    #[test]
    fn enclosure_inner_outside_is_not_enclosed() {
        // inner sticks out past the outer -> not enclosed by any single outer shape
        let lib = lib_with(vec![
            rect_elem(68, 0, 0, 100, 100),
            rect_elem(66, 80, 80, 160, 160),
        ]);
        let v = check_library(&lib, None, &Rules::parse("enclosure 68 66 10\n").unwrap()).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!(v[0].value, -1, "not-enclosed sentinel");
    }

    #[test]
    fn span_via_must_match_metal_width() {
        // a metal on layer 34 running vertically: width 100 in x, 0..600 in y.
        // a cut on layer 25 that spans the full 100-wide metal edge-to-edge passes;
        // one only 60 wide (inset) fails; one protruding past the metal edge fails;
        // a cut on no metal is skipped.
        let rules = Rules::parse("span 25 34\n").unwrap();

        // exact span 0..100 in x -> clean
        let ok = lib_with(vec![
            rect_elem(34, 0, 0, 100, 600),
            rect_elem(25, 0, 250, 100, 350),
        ]);
        assert!(check_library(&ok, None, &rules).unwrap().is_empty());

        // 60-wide cut inset (20..80) -> 20 short on each side, dev 40
        let narrow = lib_with(vec![
            rect_elem(34, 0, 0, 100, 600),
            rect_elem(25, 20, 250, 80, 350),
        ]);
        let v = check_library(&narrow, None, &rules).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].value, v[0].limit), ("span", 40, 0));
        assert!(v[0].b.is_some());

        // cut protruding past the metal low edge (-10..100) -> dev 10
        let over = lib_with(vec![
            rect_elem(34, 0, 0, 100, 600),
            rect_elem(25, -10, 250, 100, 350),
        ]);
        let v = check_library(&over, None, &rules).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!(v[0].value, 10);

        // a cut with no metal under it -> skipped (not this rule's concern)
        let orphan = lib_with(vec![rect_elem(25, 5000, 5000, 5100, 5100)]);
        assert!(check_library(&orphan, None, &rules).unwrap().is_empty());
    }

    #[test]
    fn track_min_width_wires_on_centerline_grid() {
        // width=96, pitch=192, offset=48: a 96-tall horizontal wire's y-centerline must be
        // 48 + 192N. y 0..96 -> cl 48 (on grid); y 96..192 -> cl 144 (off -> flag).
        let rules = Rules::parse("track 40 96 192 48\n").unwrap();
        let t = |lib: &Library| {
            check_library(lib, None, &rules)
                .unwrap()
                .into_iter()
                .filter(|v| v.rule == "track")
                .count()
        };
        assert_eq!(t(&lib_with(vec![rect_elem(40, 0, 0, 500, 96)])), 0); // on-grid wire
        assert_eq!(t(&lib_with(vec![rect_elem(40, 0, 96, 500, 192)])), 1); // off-grid (cl 144)
                                                                           // off-grid wire drawn as two abutting rects -> merged -> still one
        assert_eq!(
            t(&lib_with(vec![
                rect_elem(40, 0, 96, 500, 192),
                rect_elem(40, 500, 96, 900, 192)
            ])),
            1
        );
        // a 2x-wide (192-tall) wire is not a 1x track -> not checked
        assert_eq!(t(&lib_with(vec![rect_elem(40, 0, 96, 500, 288)])), 0);
        // a min-width wire with an off-96-grid edge -> skipped (a grid rule's concern)
        assert_eq!(t(&lib_with(vec![rect_elem(40, 0, 50, 500, 146)])), 0);
    }

    #[test]
    fn grid_flags_offgrid_vertices_merged() {
        // ypitch=100, x free: a wire off-grid in y flags its two horizontal edges'
        // endpoint vertices (4 points); a wire drawn as abutting rects merges to the same 4.
        let rules = Rules::parse("grid 40 1 100\n").unwrap();
        let grid = |lib: &Library| {
            check_library(lib, None, &rules)
                .unwrap()
                .into_iter()
                .filter(|v| v.rule == "grid")
                .count()
        };

        // on-grid wire (y 0..100) -> clean
        assert_eq!(grid(&lib_with(vec![rect_elem(40, 0, 0, 500, 100)])), 0);
        // off-grid wire (y 50..150): y0=50, y1=150 both off the 100-grid -> 4 endpoints
        assert_eq!(grid(&lib_with(vec![rect_elem(40, 0, 50, 500, 150)])), 4);
        // same wire as two abutting rects -> collinear edges merge -> still 4, not 8
        let split = lib_with(vec![
            rect_elem(40, 0, 50, 500, 150),
            rect_elem(40, 500, 50, 1000, 150),
        ]);
        assert_eq!(grid(&split), 4);
    }

    #[test]
    fn venc_enclosure_satisfied_on_one_axis() {
        // major=20, minor=8: a via is enclosed adequately if, on one axis, both sides
        // are >=8 and at least one is >=20.
        let rules = Rules::parse("venc 30 25 20 8\n").unwrap();

        // via fills the wire height (y margins 0) but is deep inside along x -> the
        // x-axis qualifies (100 & 1828), so it passes despite the 0 y-margins.
        let ok = lib_with(vec![
            rect_elem(30, 0, 0, 2000, 136),
            rect_elem(25, 100, 0, 172, 136),
        ]);
        assert!(check_library(&ok, None, &rules).unwrap().is_empty());

        // via inset only 4 dbu on every side of a small pad -> neither axis meets the
        // minor on both sides -> violation, enclosed (value 0, not -1).
        let bad = lib_with(vec![
            rect_elem(30, 0, 0, 100, 100),
            rect_elem(25, 4, 4, 96, 96),
        ]);
        let v = check_library(&bad, None, &rules).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!(
            (v[0].rule, v[0].layer, v[0].limit, v[0].value),
            ("venc", 25, 20, 0)
        );

        // via not inside any single outer shape -> not enclosed sentinel (-1)
        let orphan = lib_with(vec![
            rect_elem(30, 0, 0, 100, 100),
            rect_elem(25, 5000, 5000, 5100, 5100),
        ]);
        let v = check_library(&orphan, None, &rules).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!(v[0].value, -1);
    }

    #[test]
    fn corner_via_must_match_metal_width() {
        // metal wire 100×20; a via spanning the full height sits on the top and bottom
        // metal boundary — no corner departs the metal on both of its edges. Passes.
        let ok = lib_with(vec![
            rect_elem(19, 0, 0, 100, 20),
            rect_elem(18, 40, 0, 60, 20),
        ]);
        assert!(
            check_library(&ok, None, &Rules::parse("corner 19 18\n").unwrap())
                .unwrap()
                .is_empty()
        );
        // a via floating inside the metal (reaching no edge) — every corner departs the
        // merged boundary on both edges. Flagged.
        let bad = lib_with(vec![
            rect_elem(19, 0, 0, 100, 20),
            rect_elem(18, 40, 5, 60, 15),
        ]);
        let v = check_library(&bad, None, &Rules::parse("corner 19 18\n").unwrap()).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].layer), ("corner", 18));
        // a via drawn twice (coincident) is de-duplicated → still one violation
        let dup = lib_with(vec![
            rect_elem(19, 0, 0, 100, 20),
            rect_elem(18, 40, 5, 60, 15),
            rect_elem(18, 40, 5, 60, 15),
        ]);
        assert_eq!(
            check_library(&dup, None, &Rules::parse("corner 19 18\n").unwrap())
                .unwrap()
                .len(),
            1
        );
    }

    #[test]
    fn sep_flags_facing_gap_and_dedups() {
        // two squares 4 dbu apart on layer 19; same-class (self-)spacing within dist 5
        // finds the single facing pair (A's right edge vs B's left edge), deduped.
        let lib = lib_with(vec![
            rect_elem(19, 0, 0, 10, 10),
            rect_elem(19, 14, 0, 24, 10),
        ]);
        let v = check_library(&lib, None, &Rules::parse("sep 19 1 20 1 20 5\n").unwrap()).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].value, v[0].limit), ("sep", 4, 5));
        // gap == dist is not a violation
        assert!(
            check_library(&lib, None, &Rules::parse("sep 19 1 20 1 20 4\n").unwrap())
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn c2c_flags_diagonal_corner_gap() {
        // two squares whose nearest corners are sqrt(32)≈5.66 dbu apart, diagonally
        let lib = lib_with(vec![
            rect_elem(19, 0, 0, 10, 10),
            rect_elem(19, 14, 14, 24, 24),
        ]);
        // dist 6 catches it — one horizontal-edge pair and one vertical-edge pair
        let v = check_library(&lib, None, &Rules::parse("c2c 19 6\n").unwrap()).unwrap();
        assert_eq!(v.len(), 2);
        assert!(v.iter().all(|x| x.rule == "c2c"));
        // dist 5 < 5.66: clean
        assert!(
            check_library(&lib, None, &Rules::parse("c2c 19 5\n").unwrap())
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn runlen_flags_short_parallel_run() {
        // two wide wires 4 dbu apart vertically; the parallel run (width 20) is short
        let lib = lib_with(vec![
            rect_elem(19, 0, 0, 20, 10),
            rect_elem(19, 0, 14, 20, 24),
        ]);
        let v = check_library(&lib, None, &Rules::parse("runlen 19 6 30\n").unwrap()).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].value, v[0].limit), ("runlen", 20, 30));
        // run 20 ≥ min_run 15: clean
        assert!(
            check_library(&lib, None, &Rules::parse("runlen 19 6 15\n").unwrap())
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn fill_raises_coverage_keeping_clearance() {
        // a die boundary (layer 100, 1000×1000) sets the fill region; one sparse
        // layer-68 shape near the origin. fill layer 68 to 10%, 50-square, 50 gap.
        let lib = lib_with(vec![
            rect_elem(100, 0, 0, 1000, 1000),
            rect_elem(68, 0, 0, 100, 100),
        ]);
        let rules = Rules::parse("fill 68 10 1000 50 50\n").unwrap();
        let (filled, n) = fill_library(&lib, None, &rules).unwrap();
        assert!(n > 0, "should place fill shapes");
        assert_eq!(
            filled.cells[0].elements.len(),
            lib.cells[0].elements.len() + n
        );

        let die = Rect::new(0, 0, 1000, 1000);
        let cov = |l: &Library| -> i64 {
            flatten::flatten(l, "top")
                .unwrap()
                .elements
                .iter()
                .filter_map(|e| {
                    if elem_rect(e).0 == Layer::new(68, 0) {
                        elem_rect(e).1
                    } else {
                        None
                    }
                })
                .map(|r| overlap_area(&r, &die))
                .sum()
        };
        assert!(cov(&filled) > cov(&lib), "fill increases layer-68 coverage");

        // every fill shape clears the original metal by the gap
        let orig = Rect::new(0, 0, 100, 100);
        for e in &filled.cells[0].elements {
            if let (l, Some(r)) = elem_rect(e) {
                if l == Layer::new(68, 0) && r != orig {
                    assert!(keeps_gap(&r, &orig, 50), "fill {r:?} too close to existing");
                }
            }
        }
    }

    #[test]
    fn merged_geometry_ignores_same_wire() {
        // A wire drawn as ten abutting 50×200 rectangles is one 500×200 merged shape: it is
        // NOT a spacing violation against itself, and NOT a set of ten 50-wide slivers.
        let mut elems = Vec::new();
        for k in 0..10i32 {
            elems.push(rect_elem(68, k * 50, 0, k * 50 + 50, 200));
        }
        let wire = lib_with(elems);
        assert!(
            check_library(&wire, None, &Rules::parse("space 68 100\n").unwrap())
                .unwrap()
                .is_empty(),
            "same-wire geometry is not a spacing gap"
        );
        assert!(
            check_library(&wire, None, &Rules::parse("width 68 100\n").unwrap())
                .unwrap()
                .is_empty(),
            "the merged wire is 200 wide, not many 50-wide slivers"
        );

        // two separate wires 60 apart (< 100) -> exactly one spacing violation
        let two = lib_with(vec![
            rect_elem(68, 0, 0, 100, 200),
            rect_elem(68, 160, 0, 260, 200),
        ]);
        let v = check_library(&two, None, &Rules::parse("space 68 100\n").unwrap()).unwrap();
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].rule, v[0].value, v[0].limit), ("space", 60, 100));
    }

    #[test]
    fn far_enough_and_touching_pass() {
        // 200 apart (> min 100) -> ok; and a touching pair -> connected, not a space viol
        let lib = lib_with(vec![
            rect_elem(68, 0, 0, 100, 100),
            rect_elem(68, 300, 0, 400, 100), // gap 200
            rect_elem(68, 100, 0, 200, 100), // abuts the first -> merged/connected
        ]);
        let rules = Rules::parse("space 68 100\n").unwrap();
        assert!(check_library(&lib, None, &rules).unwrap().is_empty());
    }

    /// Rules of every kind over a layout with many breaks: the report, order included, is the same on
    /// one thread and on several, and every step is named once.
    #[test]
    fn the_report_does_not_depend_on_the_number_of_threads() {
        let mut shapes = Vec::new();
        for i in 0..40 {
            let (x, y) = (i * 1000, (i % 7) * 50);
            shapes.push(rect_elem(66, x, y, x + 90 + i, y + 400));
            shapes.push(rect_elem(68, x, y, x + 300, y + 300));
            shapes.push(rect_elem(67, x + 20 + i, y + 50, x + 120 + i, y + 150));
        }
        let lib = lib_with(shapes);
        let rules = Rules::parse(
            "width 66 110\nspace 66 950\narea 66 45000\nenclosure 68 67 45\nvenc 68 67 200 45\ngrid 67 3 1\n\
             connect 66 68\nantenna 68 66 1\ndensity 68 60 90 2000\n",
        )
        .unwrap();
        let on = |threads| {
            let names = std::sync::Mutex::new(Vec::new());
            let tell = |s: &str| names.lock().unwrap().push(s.to_string());
            let run = Run { threads, progress: &tell };
            let v = check_library_run(&lib, None, &rules, &run).unwrap().0;
            (format!("{v:?}"), names.into_inner().unwrap())
        };
        let (one, names) = on(1);
        for rule in ["width", "space", "area", "enclosure", "venc", "grid", "antenna", "density"] {
            assert!(one.contains(&format!("rule: \"{rule}\"")), "{rule} finds nothing, so it proves nothing");
            assert_eq!(names.iter().filter(|n| n.contains(&format!(" {rule} "))).count(), 1, "{rule}: {names:?}");
        }
        assert_eq!(on(8).0, one);
    }

    /// The short cut for a shape well inside one tile gives what the search on all four sides gives.
    #[test]
    fn an_enclosure_at_exactly_the_limit_passes_and_one_less_fails_whatever_the_tiles() {
        let rules = Rules::parse("enclosure 68 67 40\n").unwrap();
        let worst = |outer: Vec<Element>, x: i32| {
            let mut e = outer;
            e.push(rect_elem(67, x, 100, x + 50, 150));
            check_library(&lib_with(e), None, &rules).unwrap().iter().map(|v| v.value).collect::<Vec<_>>()
        };
        let whole = || vec![rect_elem(68, 0, 0, 500, 300)];
        // the same area drawn as two abutting halves, the cut across their seam
        let halves = || vec![rect_elem(68, 0, 0, 65, 300), rect_elem(68, 65, 0, 500, 200)];
        for outer in [whole as fn() -> Vec<Element>, halves] {
            assert!(worst(outer(), 40).is_empty());
            assert_eq!(worst(outer(), 39), [39]);
            assert_eq!(worst(outer(), 0), [0]);
            assert_eq!(worst(outer(), -10), [-1]);
        }
    }

    /// A straight or bent path is measured as the wire it draws.
    #[test]
    fn a_path_is_measured_like_the_same_wire_drawn_as_a_shape() {
        let wire = |width, pts: &[(i32, i32)]| Element::Path { layer: 67, datatype: 0, width, pts: pts.to_vec() };
        let values = |e: Vec<Element>, deck: &str| {
            let (v, cell) = check_library_parts(&lib_with(e), None, &Rules::parse(deck).unwrap()).unwrap();
            assert!(inexact_layers(&cell, &Rules::parse(deck).unwrap()).is_empty());
            v.iter().map(|v| v.value).collect::<Vec<_>>()
        };
        // a library cell's rail: contacts inside a path, the first flush with its edges
        let rail = wire(170, &[(0, 0), (920, 0)]);
        let cut = |x| rect_elem(68, x, -85, x + 170, 85);
        assert!(values(vec![rail.clone(), cut(145), cut(605)], "enclosure 67 68 0\n").is_empty());
        assert_eq!(values(vec![rail.clone(), cut(800)], "enclosure 67 68 0\n"), [-1]);
        assert_eq!(values(vec![rail.clone()], "width 67 171\n"), [170]);
        assert_eq!(values(vec![rail, wire(170, &[(0, 300), (500, 300), (500, 900)])], "space 67 170\n"), [130]);
    }

    /// The middle of a finger or of a gap may fall on the seam between two tiles of the merged shape.
    #[test]
    fn a_seam_through_the_middle_hides_no_narrow_wire_and_makes_no_gap() {
        // a finger 150 wide from x = 100 to 250; the bar above starts at its middle, x = 175, which
        // puts a seam there
        let shape = |down: i32| Element::Boundary {
            layer: 66,
            datatype: 0,
            pts: vec![(100, 0), (250, 0), (250, 1000), (600, 1000), (600, 1400), (175, 1400), (175, 1000 - down), (100, 1000 - down), (100, 0)],
        };
        for shift in [0, -10_000] {
            let moved = |e: Element| match e {
                Element::Boundary { layer, datatype, pts } => Element::Boundary {
                    layer,
                    datatype,
                    pts: pts.into_iter().map(|(x, y)| (x + shift, y + shift)).collect(),
                },
                e => e,
            };
            let lib = lib_with(vec![moved(shape(0))]);
            let of = |deck: &str| check_library(&lib, None, &Rules::parse(deck).unwrap()).unwrap();
            assert!(of("space 66 210\n").is_empty(), "solid, not a gap");
            let w = of("width 66 151\n");
            assert!(w.iter().any(|v| v.value == 150), "the finger is narrow: {w:?}");
        }
    }

    /// A sliver one unit wide has no grid point strictly inside: its middle is its lower edge, on both
    /// sides of zero, and the width rule sees it.
    #[test]
    fn the_middle_of_a_sliver_is_on_its_lower_edge_below_zero_too() {
        assert_eq!([middle(2, 3), middle(-3, -2), middle(-2, -3), middle(-1, 0)], [2, -3, -3, -1]);
        for x in [2, -3] {
            let v = check_library(&lib_with(vec![rect_elem(66, x, x, x + 1, x + 50)]), None, &Rules::parse("width 66 10\n").unwrap()).unwrap();
            assert_eq!(v.iter().map(|v| v.value).collect::<Vec<_>>(), [1], "at {x}");
        }
    }
}
