//! EXT / INT / ENC between polygon edges at any angle, for the deck evaluator ([`crate::deck_eval`]),
//! decided exactly (vyges-geom `seg`: integer orientation, squared distances in 256 bits).
//!
//! The stages, called in order by [`measure`]:
//! 1. [`sided_edges`] — every ring edge of the operands with its measured side: the outside of the
//!    polygon for EXT and for the inner layer of ENC, the inside for INT and for the outer layer of ENC.
//!    Rings carry the solid on their left (hulls counter-clockwise, holes clockwise).
//! 2. [`candidates`] — the edge pairs a measurement can take: one-layer EXT every pair, one-layer INT
//!    pairs of one polygon, two-layer forms one edge of each layer; boxes within `d` of each other only.
//! 3. [`pair`] — each candidate decided:
//!    - Edges that meet (a point or a collinear run in common) are a touching pair. A collinear run
//!      with the measured sides facing meets at angle 0. At a point, the pair is measured when each
//!      edge has a part strictly on the measured side of the other; its angle is the opening between
//!      the two measured sides, `angle(n1, -n2)` for measured-side normals `n1`, `n2` (at a polygon's
//!      own vertex that is the inside angle for INT, the outside angle for EXT). `ABUT < a` keeps a
//!      touching pair whose angle is under `a` (distance 0); without ABUT none is kept.
//!    - Edges that do not meet are a pair when their measured sides face (`n1 . n2 < 0`, the edges
//!      under 90 degrees to each other) and each has a part on the measured side of the other closer
//!      than `d` to it (Euclidean; [`seg::near_on_side`]). With OPPOSITE each must have a part within the
//!      band square across the other, on its measured side, under `d` from its line
//!      ([`seg::near_in_strip`]); parallel edges then project onto each other.
//! 4. `SINGULAR` adds each point where two polygons meet vertex to vertex and no pair at that point was
//!    kept (as a corner point-touch on orthogonal shapes).
//!
//! Interpretation (no public specification; each pinned by a unit test): the angle rule for edges that
//! do not meet (under 90 degrees) is KLayout's default and the one the decks' `ABUT < 90` makes for
//! edges that do; the measurement is not shielded by a shape between the two edges (the reference
//! measures through). On orthogonal shapes the pairs found agree with the rectilinear measurement in
//! whether a rule fires (an oracle test in `deck_eval`).

use crate::layout::boolean_any::Polygon;
#[cfg(test)]
use crate::layout::{boolean::Op, boolean_any as ba};
use crate::layout::geom::Rect;
use crate::layout::index::RegionIndex;
use crate::layout::seg::{self, Crossing, Pt};

/// Which measurement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    Ext,
    Int,
    Enc,
}

/// What a measurement takes in.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Spec {
    pub kind: Kind,
    /// The limit, database units (`< d`, or `<= d` with `incl`).
    pub d: i64,
    /// `<= d`: a pair at exactly `d` is in.
    pub incl: bool,
    /// `ABUT < a`: touching pairs under `a` degrees are kept.
    pub abut: Option<f64>,
    pub singular: bool,
    pub opposite: bool,
    /// `PROJ >= p` (database units; 0: no limit): only pairs one of whose edges projects onto the other over at
    /// least `p`, see [`projects_at_least`]. -1: `NOT PROJ`, only pairs where neither projects by a unit. -2:
    /// `CORNER TO CORNER`, those of them whose nearest points are an end of each edge ([`nearest_at_ends`]).
    pub proj: i64,
}

/// An edge and the side it is measured on: `side > 0` the left of `a -> b`, `side < 0` the right.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Sided {
    pub a: Pt,
    pub b: Pt,
    pub side: i8,
    /// Which operand (0 or 1) and which polygon of it.
    pub layer: u8,
    pub poly: usize,
}

/// One measured pair: the two edges whole, and the distance (0 for a touching pair). `parallel`: the
/// edges are parallel and project onto each other over a run of positive length.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Found {
    pub e1: (Pt, Pt),
    pub e2: (Pt, Pt),
    /// Measured sides of `e1` and `e2`.
    pub s1: i8,
    pub s2: i8,
    pub value: i64,
    pub touch: bool,
    pub parallel: bool,
    /// The operand (0 or 1) and polygon of `e1` and of `e2` (`usize::MAX`: an edge layer's edge, or a
    /// singular point).
    pub p1: (u8, usize),
    pub p2: (u8, usize),
}

/// An operand: polygons, or an edge layer (directed edges, the solid on the left of each, as the polygons
/// they came from had them).
#[derive(Clone, Copy)]
pub(crate) enum Operand<'a> {
    Polys(&'a [Polygon]),
    Edges(&'a [(Pt, Pt)]),
}

impl<'a> Operand<'a> {
    fn polys(&self) -> Option<&'a [Polygon]> {
        match self {
            Operand::Polys(p) => Some(p),
            Operand::Edges(_) => None,
        }
    }
}

/// The pairs of a measurement over polygons `a` (and `b` for a two-layer form).
#[cfg(test)]
pub(crate) fn measure(spec: &Spec, a: &[Polygon], b: Option<&[Polygon]>) -> Result<Vec<Found>, String> {
    measure_ops(spec, Operand::Polys(a), b.map(Operand::Polys))
}

/// The pairs of a measurement over operands that may be edge layers. An edge layer's edges are one group
/// (one-layer INT pairs any two of them), and the space between a pair is checked against the polygon
/// operands only (an edge layer does not carry the shapes it came from).
pub(crate) fn measure_ops(spec: &Spec, a: Operand, b: Option<Operand>) -> Result<Vec<Found>, String> {
    let edges = sided_edges(spec.kind, a, b);
    let mut out = Vec::new();
    for (i, j) in candidates(spec, &edges, b.is_some()) {
        if let Some(f) = pair(spec, &edges[i], &edges[j])? {
            if (f.touch || across_the_measured_side(spec.kind, &f, a.polys(), b.and_then(|x| x.polys())))
                && match spec.proj {
                    0 => true,
                    p if p > 0 => projects_at_least(f.e1, f.e2, p) || projects_at_least(f.e2, f.e1, p),
                    -1 => !(projects_at_least(f.e1, f.e2, 1) || projects_at_least(f.e2, f.e1, 1)),
                    _ => !(projects_at_least(f.e1, f.e2, 1) || projects_at_least(f.e2, f.e1, 1)) && nearest_at_ends(f.e1, f.e2),
                }
            {
                out.push(f);
            }
        }
    }
    // a point projects onto nothing: under a projection limit no singular point is a pair; under NOT PROJ each is
    if spec.singular && spec.proj <= 0 {
        out.extend(singular_points(&edges, &out, b.is_some()));
    }
    Ok(out)
}

/// `CORNER TO CORNER` (reading D4 of the sign-off scope, KLayout-checked on joint geometry): the two edges are
/// nearest at an end of each, not at an end of one and inside the other. Exact: no end of either edge lies
/// strictly closer to the inside of the other edge than the nearest two ends lie to each other.
pub(crate) fn nearest_at_ends(a: (Pt, Pt), b: (Pt, Pt)) -> bool {
    let d2 = |p: Pt, q: Pt| {
        let (dx, dy) = (i128::from(p.0) - i128::from(q.0), i128::from(p.1) - i128::from(q.1));
        dx * dx + dy * dy
    };
    let ends = [d2(a.0, b.0), d2(a.0, b.1), d2(a.1, b.0), d2(a.1, b.1)].into_iter().min().expect("four pairs");
    // a point nearer the inside of a segment than `ends`: its foot falls strictly between the ends, and its distance
    // across, squared (cross^2 / len^2), is under `ends`
    let inside_nearer = |p: Pt, (s, t): (Pt, Pt)| {
        let (ux, uy) = (i128::from(t.0) - i128::from(s.0), i128::from(t.1) - i128::from(s.1));
        let (vx, vy) = (i128::from(p.0) - i128::from(s.0), i128::from(p.1) - i128::from(s.1));
        let len2 = ux * ux + uy * uy;
        let dot = ux * vx + uy * vy;
        let cross = ux * vy - uy * vx;
        len2 > 0 && dot > 0 && dot < len2 && cross * cross < ends * len2
    };
    !(inside_nearer(a.0, b) || inside_nearer(a.1, b) || inside_nearer(b.0, a) || inside_nearer(b.1, a))
}

/// `PROJ >= p` on edges at any angle, as the reference flow's checker (KLayout `projection_limits`) decides it:
/// on the two WHOLE edges, before any distance; `b` projected onto the line of `a`, the projection clipped to `a`,
/// and its length rounded to a whole database unit. The pair passes when this holds one way round or the other
/// (the caller tries both). For parallel edges it is the length of their shared run.
pub(crate) fn projects_at_least(a: (Pt, Pt), b: (Pt, Pt), p: i64) -> bool {
    let d = ((a.1 .0 - a.0 .0) as f64, (a.1 .1 - a.0 .1) as f64);
    let l2 = d.0 * d.0 + d.1 * d.1;
    if l2 == 0.0 {
        return false;
    }
    let t = |q: Pt| (((q.0 - a.0 .0) as f64) * d.0 + ((q.1 - a.0 .1) as f64) * d.1) / l2;
    let (t1, t2) = (t(b.0), t(b.1));
    // wholly before or wholly past `a`: no projection (a negative length, under any limit above 0)
    if (t1 < 0.0 && t2 < 0.0) || (t1 > 1.0 && t2 > 1.0) {
        return false;
    }
    let len = l2.sqrt() * (t2.clamp(0.0, 1.0) - t1.clamp(0.0, 1.0)).abs();
    len.round() as i64 >= p
}

/// Stage 1: ring edges with their measured sides.
pub(crate) fn sided_edges(kind: Kind, a: Operand, b: Option<Operand>) -> Vec<Sided> {
    // the solid is on the left of every ring edge
    let (sa, sb) = match kind {
        Kind::Ext => (-1, -1),
        Kind::Int => (1, 1),
        Kind::Enc => (-1, 1),
    };
    let mut out = Vec::new();
    for (layer, op, side) in [(0u8, Some(a), sa), (1u8, b, sb)] {
        match op {
            Some(Operand::Polys(ps)) => {
                for (k, p) in ps.iter().enumerate() {
                    for r in std::iter::once(&p.hull).chain(&p.holes) {
                        for w in r.windows(2) {
                            if w[0] != w[1] {
                                out.push(Sided { a: w[0], b: w[1], side, layer, poly: k });
                            }
                        }
                    }
                }
            }
            Some(Operand::Edges(es)) => {
                out.extend(es.iter().filter(|e| e.0 != e.1).map(|e| Sided { a: e.0, b: e.1, side, layer, poly: usize::MAX }));
            }
            None => {}
        }
    }
    out
}

/// Stage 2: candidate pairs `(i, j)`, boxes within `d` of each other along both axes, found by place (a sweep along
/// one axis takes in most of a layout that is long along the other).
pub(crate) fn candidates(spec: &Spec, edges: &[Sided], two: bool) -> Vec<(usize, usize)> {
    let d = spec.d.max(0) + i64::from(spec.incl);
    let boxes: Vec<Rect> = edges
        .iter()
        .map(|e| Rect { x0: e.a.0.min(e.b.0), y0: e.a.1.min(e.b.1), x1: e.a.0.max(e.b.0), y1: e.a.1.max(e.b.1) })
        .collect();
    let index = RegionIndex::build(&boxes);
    // one unit more than d: the index finds a positive overlap only
    let g = i32::try_from(d + 1).unwrap_or(i32::MAX);
    let apart = |a: (i32, i32), b: (i32, i32)| i64::from(b.0) > i64::from(a.1) + d || i64::from(a.0) > i64::from(b.1) + d;
    let mut out = Vec::new();
    for (i, b) in boxes.iter().enumerate() {
        let near = Rect { x0: b.x0.saturating_sub(g), y0: b.y0.saturating_sub(g), x1: b.x1.saturating_add(g), y1: b.y1.saturating_add(g) };
        for j in index.overlaps(&near) {
            let j = j as usize;
            // each pair once, from its lower edge
            if j <= i || apart((b.x0, b.x1), (boxes[j].x0, boxes[j].x1)) || apart((b.y0, b.y1), (boxes[j].y0, boxes[j].y1)) {
                continue;
            }
            let (ei, ej) = (&edges[i], &edges[j]);
            let keep = if two { ei.layer != ej.layer } else { spec.kind != Kind::Int || ei.poly == ej.poly };
            if keep {
                // a two-layer pair as (A edge, B edge); a one-layer pair in edge order
                out.push(if two && ei.layer != 0 { (j, i) } else { (i, j) });
            }
        }
    }
    out.sort_unstable();
    out
}

/// The measured-side normal of an edge (not normalised).
fn normal(e: &Sided) -> (i128, i128) {
    let (dx, dy) = (i128::from(e.b.0) - i128::from(e.a.0), i128::from(e.b.1) - i128::from(e.a.1));
    let s = i128::from(e.side.signum());
    (-dy * s, dx * s)
}

/// Is some point of `e` strictly on the measured side of `f`?
fn strictly_on_side(e: &Sided, f: &Sided) -> bool {
    let s = i128::from(f.side.signum());
    s * seg::orient(f.a, f.b, e.a) > 0 || s * seg::orient(f.a, f.b, e.b) > 0
}

/// `angle(n1, -n2) < a` degrees, exact at 90 and 45; elsewhere in floating point, refused within 1e-9
/// degrees of the limit (an angle between edges on the grid is never exactly such a limit, but this
/// keeps a rounding from deciding).
fn opening_under(n1: (i128, i128), n2: (i128, i128), a: f64) -> Result<bool, String> {
    let dot = -(n1.0 * n2.0 + n1.1 * n2.1); // n1 . (-n2)
    if a == 90.0 {
        return Ok(dot > 0);
    }
    if a == 45.0 {
        // dot > 0 and dot^2 > |n1|^2 |n2|^2 / 2: in floats only past 2^53, so compare exactly when small
        if dot <= 0 {
            return Ok(false);
        }
        let (l1, l2) = (n1.0 * n1.0 + n1.1 * n1.1, n2.0 * n2.0 + n2.1 * n2.1);
        if let (Some(lhs), Some(r)) = (dot.checked_mul(dot).and_then(|x| x.checked_mul(2)), l1.checked_mul(l2)) {
            return Ok(lhs > r);
        }
        return Err("form not run: ABUT < 45 on edges too long for the exact test".into());
    }
    let cross = (n1.0 * -n2.1 - n1.1 * -n2.0) as f64;
    let ang = cross.abs().atan2(dot as f64).to_degrees();
    if (ang - a).abs() < 1e-9 {
        return Err(format!("form not run: an angle of {ang} degrees against ABUT < {a} (too close to decide)"));
    }
    Ok(ang < a)
}

/// Parallel edges (directions with no cross product) that project onto each other over a run of positive
/// length.
pub(crate) fn projecting(e1: (Pt, Pt), e2: (Pt, Pt)) -> bool {
    let d1 = (i128::from(e1.1 .0) - i128::from(e1.0 .0), i128::from(e1.1 .1) - i128::from(e1.0 .1));
    let d2 = (i128::from(e2.1 .0) - i128::from(e2.0 .0), i128::from(e2.1 .1) - i128::from(e2.0 .1));
    if d1.0 * d2.1 - d1.1 * d2.0 != 0 {
        return false;
    }
    let l = seg::len2(e1.0, e1.1) as i128;
    let (m0, m1) = (seg::dot(e1.0, e1.1, e2.0), seg::dot(e1.0, e1.1, e2.1));
    let (lo, hi) = (m0.min(m1), m0.max(m1));
    lo.max(0) < hi.min(l)
}

/// Parallel edges whose distance apart, rounded to a whole unit, is at least `d`.
///
/// Rule (the reference flow's checker, KLayout `euclidian_near_part_of_edge` and
/// `projected_near_part_of_edge`): for parallel edges the test is `|e.distance(g.p1)| >= d`, where
/// `Edge::distance` rounds the distance from the line to a whole unit, half up. Two parallel 45-degree
/// edges 707 units apart vertically are 499.92 apart and measure as 500, so `< 500` does not hold for them;
/// edges that are not parallel are measured exactly. Decided exactly: round(h) >= d is 2|orient| >=
/// (2d - 1) |e1|, squared.
fn parallel_rounded_at_least(e1: &Sided, e2: &Sided, d: i64) -> bool {
    let d1 = (i128::from(e1.b.0) - i128::from(e1.a.0), i128::from(e1.b.1) - i128::from(e1.a.1));
    let d2 = (i128::from(e2.b.0) - i128::from(e2.a.0), i128::from(e2.b.1) - i128::from(e2.a.1));
    if d1.0 * d2.1 - d1.1 * d2.0 != 0 || d1 == (0, 0) || d <= 0 {
        return false;
    }
    let o = seg::orient(e1.a, e1.b, e2.a).unsigned_abs();
    let len2 = (d1.0 * d1.0 + d1.1 * d1.1) as u128;
    let k = (2 * d - 1) as u128;
    match (o.checked_mul(o).and_then(|x| x.checked_mul(4)), k.checked_mul(k).and_then(|x| x.checked_mul(len2))) {
        (Some(l), Some(r)) => l >= r,
        _ => ((o as f64) / (len2 as f64).sqrt() + 0.5).floor() >= d as f64,
    }
}

/// Stage 3: one candidate pair.
pub(crate) fn pair(spec: &Spec, e1: &Sided, e2: &Sided) -> Result<Option<Found>, String> {
    let (n1, n2) = (normal(e1), normal(e2));
    let facing = n1.0 * n2.0 + n1.1 * n2.1 < 0;
    let found = |value: i64, touch: bool| Found {
        e1: (e1.a, e1.b),
        e2: (e2.a, e2.b),
        s1: e1.side,
        s2: e2.side,
        value,
        touch,
        parallel: projecting((e1.a, e1.b), (e2.a, e2.b)),
        p1: (e1.layer, e1.poly),
        p2: (e2.layer, e2.poly),
    };
    match seg::intersection((e1.a, e1.b), (e2.a, e2.b)) {
        Crossing::Overlap(..) => {
            // a collinear run: angle 0 when the measured sides face each other
            Ok((facing && spec.abut.is_some_and(|a| a > 0.0)).then(|| found(0, true)))
        }
        Crossing::Point(_) => {
            if !(strictly_on_side(e2, e1) && strictly_on_side(e1, e2)) {
                return Ok(None);
            }
            match spec.abut {
                Some(a) if opening_under(n1, n2, a)? => Ok(Some(found(0, true))),
                _ => Ok(None),
            }
        }
        Crossing::None => {
            // each must have a part strictly on the measured side of the other (two collinear edges facing
            // apart have none: the line between them is not across the measured side)
            if !facing || !(strictly_on_side(e2, e1) && strictly_on_side(e1, e2)) {
                return Ok(None);
            }
            if !spec.incl && parallel_rounded_at_least(e1, e2, spec.d) {
                return Ok(None);
            }
            if spec.opposite {
                // square across: a part of each edge within the band across the other, under d from its line
                let strip = |e: &Sided, f: &Sided| seg::near_in_strip_lim((e.a, e.b), (f.a, f.b), f.side, spec.d, spec.incl);
                return match (strip(e2, e1), strip(e1, e2)) {
                    (Some(x), Some(y)) if x && y => {
                        let c = seg::orient(e1.a, e1.b, e2.a).unsigned_abs().min(seg::orient(e1.a, e1.b, e2.b).unsigned_abs());
                        Ok(Some(found(((c as f64) / (seg::len2(e1.a, e1.b) as f64).sqrt()).round() as i64, false)))
                    }
                    (Some(_), Some(_)) => Ok(None),
                    _ => Err("form not run: OPPOSITE on angled edges with a coordinate past 2^26 units (outside the exact range)".into()),
                };
            }
            if seg::near_on_side_lim((e2.a, e2.b), (e1.a, e1.b), e1.side, spec.d, spec.incl) && seg::near_on_side_lim((e1.a, e1.b), (e2.a, e2.b), e2.side, spec.d, spec.incl) {
                let d2 = seg::seg_seg_dist2((e1.a, e1.b), (e2.a, e2.b));
                let v = ((d2.num as f64) / (d2.den as f64)).sqrt().round() as i64;
                Ok(Some(found(v, false)))
            } else {
                Ok(None)
            }
        }
    }
}

/// A pair is measured across its measured side: the midpoint of its closest approach lies inside the shape for INT,
/// inside the outer layer and outside the inner one for ENC (as the orthogonal measurement reads the space between a pair).
/// EXT is measured whatever lies between; only a line from end to end through solid is no spacing (two bends of one
/// shape). Decided in floating point on the midpoint (a
/// filter on which pairs are pairs, not a distance): a point within 1e-6 units of an edge is on it. On a
/// boundary is not across a shape (EXT, the inner layer of ENC) and is inside the shape (INT, the outer layer).
fn across_the_measured_side(kind: Kind, f: &Found, a: Option<&[Polygon]>, b: Option<&[Polygon]>) -> bool {
    let m = if f.parallel { run_midpoint(f.e1, f.e2) } else { closest_midpoint(f.e1, f.e2) };
    let strictly = |ps: &[Polygon]| covers(ps, m) && !on_boundary(ps, m);
    match kind {
        Kind::Ext => {
            // a point a thousandth of a unit from `p` toward `q`, inside the layer of `p` and not on its boundary
            let into = |layer: u8, p: (f64, f64), q: (f64, f64)| {
                let l = ((q.0 - p.0).powi(2) + (q.1 - p.1).powi(2)).sqrt();
                let m = (p.0 + (q.0 - p.0) * 1e-3 / l, p.1 + (q.1 - p.1) * 1e-3 / l);
                (if layer == 0 { a } else { b }).is_some_and(|ps| covers(ps, m) && !on_boundary(ps, m))
            };
            let (p, q) = closest_points(f.e1, f.e2);
            // ... and in a shape at every stretch between the edges it crosses
            let joined = || {
                let (dx, dy) = (q.0 - p.0, q.1 - p.1);
                let mut ts = vec![0.0, 1.0];
                for w in [a, b].into_iter().flatten().flat_map(rings).flat_map(|r| r.windows(2)) {
                    let (c, e) = ((f64::from(w[0].0), f64::from(w[0].1)), (f64::from(w[1].0), f64::from(w[1].1)));
                    let (ex, ey) = (e.0 - c.0, e.1 - c.1);
                    let den = dx * ey - dy * ex;
                    if den != 0.0 {
                        let t = ((c.0 - p.0) * ey - (c.1 - p.1) * ex) / den;
                        if t > 0.0 && t < 1.0 {
                            ts.push(t);
                        }
                    }
                }
                ts.sort_by(f64::total_cmp);
                ts.windows(2).filter(|w| w[1] - w[0] > 1e-6).all(|w| {
                    let t = (w[0] + w[1]) / 2.0;
                    let m = (p.0 + t * dx, p.1 + t * dy);
                    [a, b].into_iter().flatten().any(|ps| covers(ps, m))
                })
            };
            f.touch || f.parallel || !((into(f.p1.0, p, q) || into(f.p2.0, q, p)) && joined())
        }
        // (two layers: the caller asks for an overlap of them between the edges)
        Kind::Int => b.is_some() || a.is_none_or(|a| covers(a, m)),
        Kind::Enc => b.is_none_or(|b| covers(b, m)) && !a.is_some_and(strictly),
    }
}

/// For edges that project onto each other: the middle of the shared run, halfway across.
fn run_midpoint(e1: (Pt, Pt), e2: (Pt, Pt)) -> (f64, f64) {
    let f = |p: Pt| (f64::from(p.0), f64::from(p.1));
    let (a, b) = (f(e1.0), f(e1.1));
    let (dx, dy) = (b.0 - a.0, b.1 - a.1);
    let l = dx * dx + dy * dy;
    let t = |p: (f64, f64)| ((p.0 - a.0) * dx + (p.1 - a.1) * dy) / l;
    let (t0, t1) = (t(f(e2.0)), t(f(e2.1)));
    let tm = (t0.min(t1).max(0.0) + t0.max(t1).min(1.0)) / 2.0;
    let p = (a.0 + tm * dx, a.1 + tm * dy);
    // the foot of p on e2's line
    let (c, e) = (f(e2.0), f(e2.1));
    let (ex, ey) = (e.0 - c.0, e.1 - c.1);
    let u = ((p.0 - c.0) * ex + (p.1 - c.1) * ey) / (ex * ex + ey * ey);
    let q = (c.0 + u * ex, c.1 + u * ey);
    ((p.0 + q.0) / 2.0, (p.1 + q.1) / 2.0)
}

fn closest_midpoint(e1: (Pt, Pt), e2: (Pt, Pt)) -> (f64, f64) {
    let (p, q) = closest_points(e1, e2);
    ((p.0 + q.0) / 2.0, (p.1 + q.1) / 2.0)
}

/// The nearest points of two segments that do not cross, on `e1` and on `e2`.
fn closest_points(e1: (Pt, Pt), e2: (Pt, Pt)) -> ((f64, f64), (f64, f64)) {
    let f = |p: Pt| (f64::from(p.0), f64::from(p.1));
    let foot = |p: (f64, f64), s: (Pt, Pt)| {
        let (a, b) = (f(s.0), f(s.1));
        let (dx, dy) = (b.0 - a.0, b.1 - a.1);
        let t = (((p.0 - a.0) * dx + (p.1 - a.1) * dy) / (dx * dx + dy * dy)).clamp(0.0, 1.0);
        (a.0 + t * dx, a.1 + t * dy)
    };
    let mut best = (f64::INFINITY, (0.0, 0.0), (0.0, 0.0));
    for (first, p, s) in [(true, e1.0, e2), (true, e1.1, e2), (false, e2.0, e1), (false, e2.1, e1)] {
        let (p, q) = (f(p), foot(f(p), s));
        let d = (p.0 - q.0).powi(2) + (p.1 - q.1).powi(2);
        if d < best.0 {
            best = if first { (d, p, q) } else { (d, q, p) };
        }
    }
    (best.1, best.2)
}

fn rings(ps: &[Polygon]) -> impl Iterator<Item = &Vec<Pt>> {
    ps.iter().flat_map(|p| std::iter::once(&p.hull).chain(&p.holes))
}

fn on_boundary(ps: &[Polygon], m: (f64, f64)) -> bool {
    rings(ps).flat_map(|r| r.windows(2)).any(|w| {
        let (a, b) = ((f64::from(w[0].0), f64::from(w[0].1)), (f64::from(w[1].0), f64::from(w[1].1)));
        let (dx, dy) = (b.0 - a.0, b.1 - a.1);
        let t = (((m.0 - a.0) * dx + (m.1 - a.1) * dy) / (dx * dx + dy * dy)).clamp(0.0, 1.0);
        ((a.0 + t * dx - m.0).powi(2) + (a.1 + t * dy - m.1).powi(2)).sqrt() < 1e-6
    })
}

/// Inside the polygons or on their boundary (winding number above zero).
fn covers(ps: &[Polygon], m: (f64, f64)) -> bool {
    if on_boundary(ps, m) {
        return true;
    }
    let mut w = 0i32;
    for r in rings(ps) {
        for s in r.windows(2) {
            let (a, b) = ((f64::from(s[0].0), f64::from(s[0].1)), (f64::from(s[1].0), f64::from(s[1].1)));
            let c = (b.0 - a.0) * (m.1 - a.1) - (b.1 - a.1) * (m.0 - a.0);
            if a.1 <= m.1 && b.1 > m.1 && c > 0.0 {
                w += 1;
            } else if a.1 > m.1 && b.1 <= m.1 && c < 0.0 {
                w -= 1;
            }
        }
    }
    w > 0
}

/// Stage 4: points where two different polygons meet vertex to vertex with no pair kept there.
fn singular_points(edges: &[Sided], kept: &[Found], two: bool) -> Vec<Found> {
    use std::collections::BTreeSet;
    let mut at: BTreeSet<Pt> = BTreeSet::new();
    let mut verts: Vec<(Pt, u8, usize)> = edges.iter().filter(|e| e.poly != usize::MAX).map(|e| (e.a, e.layer, e.poly)).collect();
    verts.sort_unstable();
    verts.dedup();
    for w in verts.windows(2) {
        let ((p, l1, k1), (q, l2, k2)) = (w[0], w[1]);
        if p == q && (l1, k1) != (l2, k2) && (!two || l1 != l2) {
            at.insert(p);
        }
    }
    let near: BTreeSet<Pt> = kept
        .iter()
        .filter(|f| f.touch)
        .flat_map(|f| [f.e1.0, f.e1.1, f.e2.0, f.e2.1])
        .collect();
    at.into_iter()
        .filter(|p| !near.contains(p))
        .map(|p| Found { e1: (p, p), e2: (p, p), s1: 0, s2: 0, value: 0, touch: true, parallel: false, p1: (0, usize::MAX), p2: (0, usize::MAX) })
        .collect()
}

/// The exact region of a parallel pair (`REGION`): the quadrilateral between the two edges over the run
/// where they project onto each other, counter-clockwise. `Err` names why there is no settled region: a
/// touching pair, a pair that is not parallel and projecting, edges that run past each other (outside
/// OPPOSITE, a Euclidean reading can take in their ends), or a vertex off the grid.
pub(crate) fn region_quad(f: &Found, opposite: bool) -> Result<Vec<Pt>, String> {
    if f.touch {
        return Err("form not run: REGION of a touching pair on angled shapes (distance 0, no settled output)".into());
    }
    if !f.parallel {
        return Err("form not run: REGION of an angled pair that is not parallel and facing over a run (no settled output)".into());
    }
    let (p0, p1) = f.e1;
    let l = seg::len2(p0, p1) as i128;
    let (m0, m1) = (seg::dot(p0, p1, f.e2.0), seg::dot(p0, p1, f.e2.1));
    let (lo, hi) = (m0.min(m1), m0.max(m1));
    if !opposite && (lo != 0 || hi != l) {
        return Err("form not run: REGION of an angled pair whose edges run past each other (Euclidean ends not settled)".into());
    }
    let (lo, hi) = (lo.max(0), hi.min(l));
    // a point on e1 at parameter m / l, and its foot on e2's line
    let on = |m: i128, base: Pt, dir: (i128, i128), den: i128| -> Result<Pt, String> {
        let (x, y) = (i128::from(base.0) * den + m * dir.0, i128::from(base.1) * den + m * dir.1);
        if x % den != 0 || y % den != 0 {
            let g = |a: i128, b: i128| {
                let (mut a, mut b) = (a.abs(), b.abs());
                while b != 0 {
                    (a, b) = (b, a % b);
                }
                a.max(1)
            };
            let k = g(g(x, y), den);
            return Err(format!("form not run: REGION vertex off the grid at ({}/{}, {}/{})", x / k, den / k, y / k, den / k));
        }
        Ok(((x / den) as i32, (y / den) as i32))
    };
    let d1 = (i128::from(p1.0) - i128::from(p0.0), i128::from(p1.1) - i128::from(p0.1));
    let a0 = on(lo, p0, d1, l)?;
    let a1 = on(hi, p0, d1, l)?;
    // the feet on e2: a point plus the normal offset; e2's line through q0 with the same direction
    let q0 = f.e2.0;
    let mq = |p: Pt| seg::dot(q0, (q0.0 + (p1.0 - p0.0), q0.1 + (p1.1 - p0.1)), p);
    let b0 = on(mq(a0), q0, d1, l)?;
    let b1 = on(mq(a1), q0, d1, l)?;
    let mut ring = vec![a0, a1, b1, b0];
    let area2: i128 = (0..4)
        .map(|i| {
            let (u, v) = (ring[i], ring[(i + 1) % 4]);
            i128::from(u.0) * i128::from(v.1) - i128::from(v.0) * i128::from(u.1)
        })
        .sum();
    if area2 < 0 {
        ring.reverse();
    }
    ring.push(ring[0]);
    Ok(ring)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::boolean_any::Polygon;

    fn poly(pts: &[Pt]) -> Polygon {
        let mut h = pts.to_vec();
        // counter-clockwise, closed
        let a2: i64 = (0..h.len()).map(|i| {
            let (u, v) = (h[i], h[(i + 1) % h.len()]);
            i64::from(u.0) * i64::from(v.1) - i64::from(v.0) * i64::from(u.1)
        }).sum();
        if a2 < 0 {
            h.reverse();
        }
        h.push(h[0]);
        Polygon { hull: h, holes: vec![] }
    }

    /// Rule (the reference flow's checker, KLayout `edge_projection`): the projected length is taken on whole
    /// edges, `b` onto `a`'s line clipped to `a`, rounded to a whole unit; a pair passes when either way round
    /// reaches the limit. Parallel edges: their shared run. A slanted edge across a long one: its shadow. An edge
    /// wholly beyond the other's end: none.
    #[test]
    fn projection_on_whole_edges_either_way() {
        let (a, b) = (((0, 0), (1000, 0)), ((300, 50), (2000, 50)));
        assert!(projects_at_least(a, b, 700) && !projects_at_least(a, b, 701), "shared run 700");
        let (long, slant) = (((0, 0), (10000, 0)), ((100, 10), (403, 413)));
        assert!(projects_at_least(long, slant, 303) && !projects_at_least(long, slant, 304), "shadow 303");
        // the slanted edge's own length (504.2) bounds the other way round
        assert!(projects_at_least(slant, long, 504) && !projects_at_least(slant, long, 505));
        assert!(!projects_at_least(a, ((1001, 5), (2000, 5)), 1), "wholly past the end");
        // rounded to a whole unit: 600 / sqrt(1.000001) = 599.9997 projects as 600
        let (tilted, flat) = (((0, 0), (1000, 1)), ((0, 10), (600, 10)));
        assert!(projects_at_least(tilted, flat, 600) && !projects_at_least(tilted, flat, 601));
    }

    fn spec(kind: Kind, d: i64) -> Spec {
        Spec { kind, d, abut: Some(90.0), singular: true, opposite: false, incl: false, proj: 0 }
    }

    /// Rule (KLayout 0.30.4 on the box, both metrics): parallel 45-degree bars whose facing edges are `v`
    /// apart vertically are v / sqrt(2) apart, rounded to a unit before the limit: v = 706 (499.2) is under
    /// 500; v = 707 (499.92, measured 500) is not under 500 but under 501; v = 708 (500.6) under neither.
    #[test]
    fn parallel_distance_is_rounded_to_a_unit_before_the_limit() {
        for (v, under500, under501) in [(706, 1, 1), (707, 0, 1), (708, 0, 0)] {
            let a = poly(&[(0, 0), (3000, 3000), (3000, 2000), (1000, 0)]);
            let b = poly(&[(0, v), (3000, 3000 + v), (2000, 3000 + v), (0, 1000 + v)]);
            let ps = [a, b];
            for opposite in [false, true] {
                let n = |d| measure(&Spec { opposite, ..spec(Kind::Ext, d) }, &ps, None).unwrap().len();
                assert_eq!((n(500), n(501)), (under500, under501), "v {v} opposite {opposite}");
            }
        }
    }

    /// Rule: two parallel 45-degree bars are measured across their gap exactly: gap 170 / sqrt(2) =
    /// 120.2 units, so `< 121` holds and `< 120` does not.
    #[test]
    fn parallel_diagonal_space_is_exact() {
        let a = poly(&[(5000, 5000), (4865, 5135), (6865, 7135), (7000, 7000)]);
        let b = poly(&[(4780, 5220), (4645, 5355), (6645, 7355), (6780, 7220)]);
        let ps = [a, b];
        let n = |d| measure(&spec(Kind::Ext, d), &ps, None).unwrap();
        assert_eq!(n(120).len(), 0);
        let f = n(121);
        assert_eq!(f.len(), 1, "{f:?}");
        assert!(f[0].parallel && !f[0].touch && f[0].value == 120);
        // the region is the parallelogram between the facing edges: here a rectangle turned 45 degrees
        let q = region_quad(&f[0], false).unwrap();
        assert_eq!(q.len(), 5);
        for p in [(4865, 5135), (6865, 7135), (6780, 7220), (4780, 5220)] {
            assert!(q.contains(&p), "{q:?}");
        }
    }

    /// Rule: INT at an acute corner of one polygon (inside angle 45) is a touching pair under ABUT < 90 and
    /// not under ABUT < 45; a square's 90-degree corners are not. EXT at the same polygon's outside
    /// angles (315 and 270) keeps nothing; an acute notch (outside angle 45) is kept by EXT.
    #[test]
    fn abut_angles_at_a_polygon_vertex() {
        let tri = poly(&[(0, 0), (1000, 0), (1000, 1000)]); // 45, 90, 45
        let int = |a: f64| measure(&Spec { abut: Some(a), ..spec(Kind::Int, 10) }, std::slice::from_ref(&tri), None).unwrap();
        assert_eq!(int(90.0).iter().filter(|f| f.touch).count(), 2);
        assert_eq!(int(45.0).iter().filter(|f| f.touch).count(), 0);
        assert_eq!(int(46.0).iter().filter(|f| f.touch).count(), 2);
        let ext = measure(&spec(Kind::Ext, 10), std::slice::from_ref(&tri), None).unwrap();
        assert!(ext.is_empty(), "{ext:?}");
        // a V notch: outside angle 45 at (500, 500)
        let v = poly(&[(0, 0), (1000, 0), (1000, 1000), (500, 500), (0, 1000)]);
        let ext = measure(&spec(Kind::Ext, 10), std::slice::from_ref(&v), None).unwrap();
        assert_eq!(ext.iter().filter(|f| f.touch).count(), 0, "outside angle 90 at the notch: {ext:?}");
        let v2 = poly(&[(0, 0), (1000, 0), (1000, 1000), (500, 200), (0, 1000)]);
        let ext2 = measure(&spec(Kind::Ext, 10), std::slice::from_ref(&v2), None).unwrap();
        assert_eq!(ext2.iter().filter(|f| f.touch).count(), 1, "acute notch: {ext2:?}");
        // without ABUT no touching pair is kept
        let none = measure(&Spec { abut: None, ..spec(Kind::Ext, 10) }, std::slice::from_ref(&v2), None).unwrap();
        assert_eq!(none.iter().filter(|f| f.touch).count(), 0);
    }

    /// Rule: a Euclidean corner pair: two squares diagonal to each other, corners 3-4-5 apart, are flagged
    /// under 6 and not under 5; two diamonds tip to tip meet at a point at 90 degrees: only SINGULAR keeps it.
    #[test]
    fn corners_and_singular_points() {
        let a = poly(&[(0, 0), (10, 0), (10, 10), (0, 10)]);
        let b = poly(&[(13, 14), (23, 14), (23, 24), (13, 24)]);
        let ps = [a, b];
        assert!(!measure(&spec(Kind::Ext, 6), &ps, None).unwrap().is_empty());
        assert!(measure(&spec(Kind::Ext, 5), &ps, None).unwrap().is_empty());
        let d1 = poly(&[(0, 100), (100, 0), (200, 100), (100, 200)]);
        let d2 = poly(&[(200, 100), (300, 0), (400, 100), (300, 200)]);
        let ds = [d1, d2];
        let s = measure(&spec(Kind::Ext, 5), &ds, None).unwrap();
        assert_eq!(s.len(), 1, "{s:?}");
        assert_eq!(s[0].e1, ((200, 100), (200, 100)));
        assert!(measure(&Spec { singular: false, ..spec(Kind::Ext, 5) }, &ds, None).unwrap().is_empty());
    }

    /// Rule: ENC measures the inner layer's outside against the outer layer's inside: a diamond inside a
    /// larger diamond by 50 / sqrt(2) = 35.4 on every side is flagged under 36 and not under 35.
    #[test]
    fn enclosure_of_a_diamond() {
        let inner = poly(&[(0, 100), (100, 0), (200, 100), (100, 200)]);
        let outer = poly(&[(-50, 100), (100, -50), (250, 100), (100, 250)]);
        let f = measure(&spec(Kind::Enc, 36), std::slice::from_ref(&inner), Some(std::slice::from_ref(&outer))).unwrap();
        assert_eq!(f.iter().filter(|x| x.parallel).count(), 4, "{f:?}");
        assert!(measure(&spec(Kind::Enc, 35), std::slice::from_ref(&inner), Some(std::slice::from_ref(&outer))).unwrap().is_empty());
        // OPPOSITE: the same four, square across
        let o = measure(&Spec { opposite: true, ..spec(Kind::Enc, 36) }, std::slice::from_ref(&inner), Some(std::slice::from_ref(&outer))).unwrap();
        assert_eq!(o.len(), 4);
        // the edges run past each other, so outside OPPOSITE the region is not settled; with it, the region
        // is the band between each pair (100 sqrt(2) long, 50 / sqrt(2) across: 5000 square units)
        let r = region_quad(&f[0], false).unwrap_err();
        assert!(r.contains("run past each other"), "{r}");
        for x in &o {
            let q = region_quad(x, true).unwrap();
            let a2: i64 = q.windows(2).map(|w| i64::from(w[0].0) * i64::from(w[1].1) - i64::from(w[1].0) * i64::from(w[0].1)).sum();
            assert_eq!(a2, 10000, "{q:?}");
        }
        // the run starts where (11, 0) projects onto e1: (5.5, 5.5), half a unit off the grid
        let off = Found { e1: ((0, 0), (10, 10)), e2: ((21, 10), (11, 0)), s1: -1, s2: -1, value: 8, touch: false, parallel: true, p1: (0, 0), p2: (0, 1) };
        let r2 = region_quad(&off, true).unwrap_err();
        assert!(r2.contains("off the grid at (11/2, 11/2)"), "{r2}");
    }

    /// Rule: the candidates are exactly the pairs whose boxes lie within `d` along both axes (`<= d` with `incl` one
    /// unit further), each once and in order: against every pair tried, on edges of all lengths, one and two layers.
    #[test]
    fn candidates_are_the_pairs_within_d_along_both_axes() {
        let mut x: u64 = 0x2545f4914f6cdd1d;
        let mut rnd = |n: i32| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x % n as u64) as i32
        };
        let ring = |p: &[Pt]| p.iter().chain(&p[..1]).copied().collect::<Vec<_>>();
        let mut layer = |n: usize| -> Vec<Polygon> {
            (0..n)
                .map(|_| {
                    let tall = if rnd(9) == 0 { 4000 } else { 60 };
                    let (x, y, w, h) = (rnd(300), rnd(6000), 1 + rnd(90), 1 + rnd(tall));
                    Polygon { hull: ring(&[(x, y), (x + w, y + rnd(5)), (x + w, y + h + 5), (x, y + h)]), holes: vec![] }
                })
                .collect()
        };
        let (a, b) = (layer(120), layer(120));
        let mut total = 0;
        for (kind, two) in [(Kind::Ext, false), (Kind::Int, false), (Kind::Ext, true), (Kind::Enc, true)] {
            let edges = sided_edges(kind, Operand::Polys(&a), two.then_some(Operand::Polys(&b)));
            for (d, incl) in [(0, false), (0, true), (13, false), (13, true), (70, false)] {
                let spec = Spec { kind, d, abut: None, singular: false, opposite: false, incl, proj: 0 };
                let lim = d + i64::from(incl);
                let gap = |p: (i32, i32), q: (i32, i32)| i64::from((q.0.min(q.1) - p.0.max(p.1)).max(p.0.min(p.1) - q.0.max(q.1)));
                let mut want = Vec::new();
                for i in 0..edges.len() {
                    for j in i + 1..edges.len() {
                        let (p, q) = (&edges[i], &edges[j]);
                        let near = gap((p.a.0, p.b.0), (q.a.0, q.b.0)) <= lim && gap((p.a.1, p.b.1), (q.a.1, q.b.1)) <= lim;
                        if near && if two { p.layer != q.layer } else { kind != Kind::Int || p.poly == q.poly } {
                            want.push(if two && p.layer != 0 { (j, i) } else { (i, j) });
                        }
                    }
                }
                want.sort_unstable();
                assert_eq!(candidates(&spec, &edges, two), want, "{kind:?} two {two} d {d} incl {incl}");
                total += want.len();
            }
        }
        assert!(total > 10_000, "{total}");
    }
}

#[cfg(test)]
mod oracle {
    use super::*;
    use crate::mask_rules::{corner_touches, ext_pairs, narrow, within, Merged};

    fn rnd(x: &mut u64, n: i32) -> i32 {
        *x ^= *x << 13;
        *x ^= *x >> 7;
        *x ^= *x << 17;
        (*x % n as u64) as i32
    }

    fn layout(x: &mut u64, k: usize) -> Vec<Vec<Pt>> {
        (0..k)
            .map(|_| {
                // whole tens: the orthogonal measurement rounds a pair's midpoint to the grid
                let (x0, y0) = (10 * rnd(x, 40), 10 * rnd(x, 40));
                let (w, h) = (10 + 10 * rnd(x, 15), 10 + 10 * rnd(x, 15));
                vec![(x0, y0), (x0 + w, y0), (x0 + w, y0 + h), (x0, y0 + h)]
            })
            .collect()
    }

    /// Rule: EXT at an angle measures through what lies between, as on orthogonal shapes: five bars along (4, 3), each 20 wide
    /// and 30 from the next, have ten pairs under 200 and seven under 100. The two bends of a slanted jog are no spacing.
    #[test]
    fn ext_at_an_angle_measures_through() {
        // (u, v) of the bars' own axes; u along (4, 3) / 5, v along (-3, 4) / 5
        let at = |u: i32, v: i32| ((4 * u - 3 * v) / 5, (3 * u + 4 * v) / 5);
        let rect = |u0: i32, v0: i32, u1: i32, v1: i32| vec![at(u0, v0), at(u1, v0), at(u1, v1), at(u0, v1)];
        let n = |shapes: &[Vec<Pt>], d: i64| {
            let ps = ba::boolean_any(shapes, &[], Op::Or).unwrap();
            measure(&Spec { kind: Kind::Ext, d, abut: Some(90.0), singular: false, opposite: false, incl: false, proj: 0 }, &ps, None).unwrap().len()
        };
        let bars: Vec<_> = (0..5).map(|i| rect(0, 50 * i, 400, 50 * i + 20)).collect();
        assert_eq!((n(&bars, 200), n(&bars, 100)), (10, 7));
        let jog = vec![vec![at(0, -50), at(150, -50), at(150, 25), at(250, 25), at(250, 75), at(100, 75), at(100, 0), at(0, 0)]];
        assert_eq!(n(&jog, 60), 0);
    }

    /// Rule (oracle): INT A B on orthogonal shapes, as the deck evaluator runs it at any angle (an edge of A and one of B,
    /// some of their overlap between them), fires exactly where the orthogonal INT A B does, on layouts where A and B do not
    /// touch without overlapping.
    #[test]
    fn int_two_layers_agrees_with_the_rectilinear_measurement() {
        use crate::deck_eval::abutting;
        use crate::mask_rules::{between_edges, internal_pairs};
        use crate::layout::geom::Rect;
        let bb = |e: (Pt, Pt)| Rect { x0: e.0 .0.min(e.1 .0), y0: e.0 .1.min(e.1 .1), x1: e.0 .0.max(e.1 .0), y1: e.0 .1.max(e.1 .1) };
        let mut x: u64 = 0x9e3779b97f4a7c15;
        let (mut runs, mut fired) = (0, 0);
        for _ in 0..3000 {
            let (ka, kb) = (1 + rnd(&mut x, 3) as usize, 1 + rnd(&mut x, 3) as usize);
            let (a, b) = (layout(&mut x, ka), layout(&mut x, kb));
            let d = i64::from(10 + 10 * rnd(&mut x, 8));
            let (pa, pb) = (ba::boolean_any(&a, &[], Op::Or).unwrap(), ba::boolean_any(&b, &[], Op::Or).unwrap());
            let (ma, mb) = (Merged::from_tiles(&ba::tiles_of(&pa).unwrap()), Merged::from_tiles(&ba::tiles_of(&pb).unwrap()));
            if !corner_touches(&ma, &mb).is_empty() || !abutting(&ma.edges(), &mb.edges()).is_empty() {
                continue;
            }
            let both = ba::tiles_of(&ba::boolean_polygons(&pa, &pb, Op::And).unwrap()).unwrap_or_default();
            let over = |r: Rect| both.iter().any(|t| t.x0.max(r.x0) < t.x1.min(r.x1) && t.y0.max(r.y0) < t.y1.min(r.y1));
            let rect = internal_pairs(&ma, &mb, d, false);
            let any: Vec<_> = measure(&Spec { kind: Kind::Int, d, abut: None, singular: false, opposite: false, incl: false, proj: 0 }, &pa, Some(&pb))
                .unwrap()
                .into_iter()
                .filter(|f| over(between_edges(&bb(f.e1), &bb(f.e2))))
                .collect();
            assert_eq!(rect.is_empty(), any.is_empty(), "INT A B d {d} {a:?} {b:?}\nrect {rect:?}\nany {any:?}");
            runs += 1;
            fired += usize::from(!any.is_empty());
        }
        assert!(runs > 1000 && fired > 100 && fired < runs, "{runs} {fired}");
        eprintln!("INT A B oracle: {runs} layouts, {fired} firing");
    }

    /// Rule (oracle): on orthogonal shapes the any-angle EXT (one layer, ABUT < 90 SINGULAR) fires exactly
    /// where the rectilinear measurement does, and finds every pair it finds; INT with OPPOSITE (square
    /// across, as the rectilinear width is) likewise; ENC of shapes inside the outer layer likewise.
    #[test]
    fn agrees_with_the_rectilinear_measurement() {
        let mut x: u64 = 0x2545f4914f6cdd1d;
        let (mut runs, mut fired, mut seams) = (0, 0, 0);
        for _ in 0..1500 {
            let k = 1 + rnd(&mut x, 4) as usize;
            let shapes = layout(&mut x, k);
            let d = i64::from(10 + 10 * rnd(&mut x, 8));
            let ps = ba::boolean_any(&shapes, &[], Op::Or).unwrap();
            let m = Merged::from_tiles(&ba::tiles_of(&ps).unwrap());
            // EXT
            let e = m.edges();
            let mut rect = ext_pairs(&e, &e, d, &m, &m, None);
            rect.extend(corner_touches(&m, &m));
            let any = measure(&Spec { kind: Kind::Ext, d, abut: Some(90.0), singular: true, opposite: false, incl: false, proj: 0 }, &ps, None).unwrap();
            // (none may be a pair whose gap is all material: the orthogonal measurement once kept some)
            let through = |r: &[crate::mask_rules::Marker]| {
                r.iter().all(|mk| match mk {
                    crate::mask_rules::Marker::Edges { a, b, value } if *value > 0 => {
                        let (e1, e2) = (((a[0], a[1]), (a[2], a[3])), ((b[0], b[1]), (b[2], b[3])));
                        let m = if projecting(e1, e2) { run_midpoint(e1, e2) } else { closest_midpoint(e1, e2) };
                        covers(&ps, m)
                    }
                    _ => false,
                })
            };
            if any.is_empty() && !rect.is_empty() && through(&rect) {
                seams += 1;
            } else {
                assert_eq!(rect.is_empty(), any.is_empty(), "EXT d {d} {shapes:?}\nrect {rect:?}\nany {any:?}");
            }
            // INT, square across
            let rect = narrow(&m, d);
            let any = measure(&Spec { kind: Kind::Int, d, abut: Some(90.0), singular: false, opposite: true, incl: false, proj: 0 }, &ps, None).unwrap();
            assert_eq!(rect.is_empty(), any.is_empty(), "INT d {d} {shapes:?}\nrect {rect:?}\nany {any:?}");
            // ENC: the shapes inside a box around them, some sides close
            let bb = crate::mask_rules::bbox_of(&m.tiles).unwrap();
            let g = [10 * rnd(&mut x, 4), 10 * rnd(&mut x, 4), 10 * rnd(&mut x, 4), 10 * rnd(&mut x, 4)];
            let outer = vec![vec![(bb.x0 - g[0], bb.y0 - g[1]), (bb.x1 + g[2], bb.y0 - g[1]), (bb.x1 + g[2], bb.y1 + g[3]), (bb.x0 - g[0], bb.y1 + g[3])]];
            let pb = ba::boolean_any(&outer, &[], Op::Or).unwrap();
            let mb = Merged::from_tiles(&ba::tiles_of(&pb).unwrap());
            let rect = within(&m, &mb, d);
            let any = measure(&Spec { kind: Kind::Enc, d, abut: Some(90.0), singular: true, opposite: false, incl: false, proj: 0 }, &ps, Some(&pb)).unwrap();
            assert_eq!(rect.is_empty(), any.is_empty(), "ENC d {d} {shapes:?} {outer:?}\nrect {rect:?}\nany {any:?}");
            runs += 3;
            fired += usize::from(!any.is_empty());
        }
        assert!(runs > 4000 && fired > 200 && seams == 0, "{runs} {fired} {seams}");
        eprintln!("oracle: {runs} measurements, {fired} with a pair, {seams} rectilinear seam cases");
    }
}

/// The external oracle (KLayout's region checks): random angled layouts and this module's verdicts, written
/// as text for `tests/data/measure_oracle_klayout.py`. Run by hand:
/// `ANGLE_MEASURE_OUT=cases.txt ANGLE_MEASURE_SEED=1 cargo test --release -- --ignored write_klayout_cases`.
#[cfg(test)]
mod klayout_cases {
    use super::*;
    use crate::layout::boolean::Op;
    use crate::layout::boolean_any as ba;
    use std::io::Write;

    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 >> 33
        }
        fn range(&mut self, lo: i32, hi: i32) -> i32 {
            lo + (self.next() % (hi - lo + 1) as u64) as i32
        }
    }

    /// A star-shaped polygon: random directions from a centre, sorted by angle (45-degree and axis
    /// directions only when `diag`).
    fn star(g: &mut Lcg, span: i32, diag: bool) -> Vec<Pt> {
        let (cx, cy) = (g.range(0, span), g.range(0, span));
        let n = g.range(3, 7) as usize;
        let mut dirs: Vec<(i32, i32)> = Vec::new();
        while dirs.len() < n {
            let d = if diag {
                let r = g.range(2, span / 3);
                [(r, 0), (r, r), (0, r), (-r, r), (-r, 0), (-r, -r), (0, -r), (r, -r)][g.range(0, 7) as usize]
            } else {
                (g.range(-span / 3, span / 3), g.range(-span / 3, span / 3))
            };
            if d != (0, 0) {
                dirs.push(d);
            }
        }
        let half = |d: &(i32, i32)| if d.1 > 0 || (d.1 == 0 && d.0 > 0) { 0 } else { 1 };
        dirs.sort_by(|a, b| half(a).cmp(&half(b)).then_with(|| 0i64.cmp(&(i64::from(a.0) * i64::from(b.1) - i64::from(a.1) * i64::from(b.0)))));
        dirs.dedup_by(|a, b| i64::from(a.0) * i64::from(b.1) == i64::from(a.1) * i64::from(b.0) && half(a) == half(b));
        if dirs.len() < 3 {
            return vec![(cx, cy), (cx + 4, cy), (cx + 4, cy + 4)];
        }
        dirs.iter().map(|d| (cx + d.0, cy + d.1)).collect()
    }

    fn pts(r: &[Pt]) -> String {
        r.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(" ")
    }

    fn write_polys(f: &mut impl Write, tag: &str, ps: &[Polygon]) {
        for p in ps {
            writeln!(f, "{tag} {}", pts(&p.hull[..p.hull.len() - 1])).unwrap();
            for h in &p.holes {
                writeln!(f, "{tag}H {}", pts(&h[..h.len() - 1])).unwrap();
            }
        }
    }

    #[test]
    #[ignore]
    fn write_klayout_cases() {
        let out = std::env::var("ANGLE_MEASURE_OUT").unwrap_or_else(|_| "measure_cases.txt".into());
        let seed: u64 = std::env::var("ANGLE_MEASURE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
        let count: usize = std::env::var("ANGLE_MEASURE_COUNT").ok().and_then(|s| s.parse().ok()).unwrap_or(2000);
        let mut g = Lcg(seed);
        let mut f = std::io::BufWriter::new(std::fs::File::create(&out).unwrap());
        let (mut written, mut skipped) = (0, 0);
        for case in 0..count {
            let span = [40, 120, 400, 4000][case % 4];
            let diag = case % 2 == 0;
            let raw: Vec<Vec<Pt>> = (0..g.range(1, 4)).map(|_| star(&mut g, span, diag)).collect();
            let outer: Vec<Vec<Pt>> = (0..g.range(1, 2)).map(|_| star(&mut g, span, diag)).collect();
            let (Ok(a), Ok(b)) = (ba::boolean_any(&raw, &[], Op::Or), ba::boolean_any(&outer, &[], Op::Or)) else {
                skipped += 1;
                continue;
            };
            // the inner layer of ENC: A within B (every inner shape inside the outer layer)
            let Ok(inner) = ba::boolean_polygons(&a, &b, Op::And) else {
                skipped += 1;
                continue;
            };
            let d = i64::from(g.range(1, span / 6));
            writeln!(f, "case {case} {d}").unwrap();
            write_polys(&mut f, "A", &a);
            write_polys(&mut f, "B", &b);
            write_polys(&mut f, "I", &inner);
            for (name, kind, x, y, opposite) in [
                ("space", Kind::Ext, &a, None, false),
                ("width", Kind::Int, &a, None, false),
                ("space_proj", Kind::Ext, &a, None, true),
                ("width_proj", Kind::Int, &a, None, true),
                ("enc", Kind::Enc, &inner, Some(&b), false),
            ] {
                let spec = Spec { kind, d, abut: Some(90.0), singular: false, opposite, incl: false, proj: 0 };
                match measure(&spec, x, y.map(|v| v.as_slice())) {
                    Ok(fs) => {
                        let touch = fs.iter().filter(|q| q.touch).count();
                        writeln!(f, "check {name} {} {touch}", fs.len()).unwrap();
                    }
                    Err(e) => writeln!(f, "check {name} refused {e}").unwrap(),
                }
            }
            written += 1;
        }
        eprintln!("{written} cases written, {skipped} skipped (a refused boolean)");
    }
}
