//! `deck-check --waive FILE`: waivers for layout-check results, as Tcl `waive_drc` commands, one
//! per waiver, in the style of the constraint checker's `waive_finding`:
//!
//! ```tcl
//! waive_drc -id W-0001 -rule {M1.S.1 M2.S.1} -cell sram_1kx32 -region {0 0 5 200} \
//!     -reason {vendor-qualified macro: spacing inside it is the vendor's sign-off} \
//!     -owner {pd lead} -approved_by {pd lead} -approved_on 2026-12-18 -expires 2027-06-30
//! ```
//!
//! - `-rule`: rule names as the deck spells them, or `*` for every rule.
//! - `-region {x0 y0 x1 y1}` (repeatable): a rectangle in microns, corners in any order.
//! - `-cell NAME`: the regions are in that cell's coordinates and apply at EVERY placement of it
//!   under the top cell (each reference's reflection, magnification, rotation and translation, and
//!   every element of an array), so a waiver follows an IP block wherever it is placed. `-cell`
//!   with no region: the cell's extent (what it draws) at each placement.
//! - `-layer L/D`: the waived areas are the shapes drawn on that layer, inside `-cell` when it is
//!   given (an IP carries its waiver geometry in its own layout), else in the top cell flattened.
//!   It is an alternative to `-region`, not a filter on it.
//! - Neither `-cell`, `-region` nor `-layer`: every result of the rules.
//! - A result is waived when its rule is named and its box touches a waived area (edges
//!   included). Waivers are applied after the check, to whole results: the geometry is never cut.
//!
//! The rules every waiver form obeys (a reason, real dates, expiry, stale, duplicate, malformed)
//! and the per-waiver report are loom's (`vyges_loom::waiver_rules`): each command is read into
//! the shared waiver record.

use std::collections::HashMap;

use vyges_loom::waiver_rules::{list, Ledger, Malformed, Record, Region, Scope};

use crate::deck_eval::{drawn_of, marker_box, Drawn, RuleRun};
use crate::layout::gds::{Cell, Element, Library};
use crate::layout::geom::Rect;
use crate::mask_rules::Marker;

/// The options of `waive_drc`.
pub const OPTIONS: [&str; 10] = [
    "-id", "-rule", "-cell", "-region", "-layer", "-reason", "-owner", "-approved_by",
    "-approved_on", "-expires",
];

/// A waiver file read: its waivers as shared records, and each command that is not a valid waiver.
#[derive(Debug, Clone, Default)]
pub struct WaiverFile {
    pub records: Vec<Record>,
    pub malformed: Vec<Malformed>,
}

/// Read `waive_drc` commands. `source` names the file in the records. A command that is not a
/// valid waiver is listed in [`WaiverFile::malformed`], with why, and the rest are still read.
#[must_use]
pub fn parse(text: &str, source: &str) -> WaiverFile {
    let (cmds, other) = vyges_loom::waiver_rules::read_commands(text, "waive_drc", &OPTIONS);
    let mut out = WaiverFile { malformed: other, ..WaiverFile::default() };
    for c in cmds {
        let id = c.last("-id").unwrap_or_default();
        let read = c.bad.clone().map_or_else(|| record(&c, source), Err);
        match read.and_then(|r| r.check().map(|()| r)) {
            Ok(r) => out.records.push(r),
            Err(why) => out.malformed.push(Malformed { index: c.index, id: Some(id), why }),
        }
    }
    out.malformed.sort_by_key(|m| m.index);
    out
}

fn record(c: &vyges_loom::waiver_rules::Command, source: &str) -> Result<Record, String> {
    let rules = c.last("-rule").map(|r| list(&r)).unwrap_or_default();
    if rules.is_empty() {
        return Err("no `-rule` (rule names, or `*` for every rule)".into());
    }
    let mut regions = Vec::new();
    for r in c.all("-region") {
        let v: Vec<f64> = list(r).iter().filter_map(|x| x.parse().ok()).collect();
        if v.len() != 4 || list(r).len() != 4 || v.iter().any(|x| !x.is_finite()) {
            return Err(format!("`-region {{{r}}}` is not four numbers, x0 y0 x1 y1 in microns"));
        }
        regions.push(Region { x0: v[0], y0: v[1], x1: v[2], y1: v[3] });
    }
    let layer = match c.last("-layer") {
        None => None,
        Some(l) => {
            let ld = l.split_once('/').and_then(|(a, b)| Some((a.parse().ok()?, b.parse().ok()?)));
            let Some(ld) = ld else {
                return Err(format!("`-layer {l}` is not LAYER/DATATYPE"));
            };
            Some(ld)
        }
    };
    if layer.is_some() && !regions.is_empty() {
        return Err("`-layer` and `-region` are alternatives: the shapes on the layer, or the \
                    rectangles"
            .into());
    }
    Ok(Record {
        id: c.last("-id").unwrap_or_default(),
        scope: Scope::Drc { rules, cell: c.last("-cell"), regions, layer },
        reason: c.last("-reason").unwrap_or_default(),
        owner: c.last("-owner"),
        approved_by: c.last("-approved_by"),
        approved_on: c.last("-approved_on"),
        expires: c.last("-expires"),
        source: source.to_string(),
        index: c.index,
    })
}

/// Where a waiver applies, in the top cell's database units.
#[derive(Debug, Clone, PartialEq)]
pub enum Area {
    /// Every result of its rules.
    Everywhere,
    /// The results touching any of these polygons.
    Polygons(Vec<Vec<(i64, i64)>>),
}

/// A placement's transform, as the GDS applies a reference: reflection about x, magnification,
/// rotation, then translation, composed down the hierarchy (the layout flattener's order).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Placement {
    m: [[f64; 2]; 2],
    t: (f64, f64),
}

impl Placement {
    #[must_use]
    pub fn identity() -> Placement {
        Placement { m: [[1.0, 0.0], [0.0, 1.0]], t: (0.0, 0.0) }
    }

    /// One reference's transform (a magnification of 0 or less is 1, as the flattener reads it).
    #[must_use]
    pub fn reference(x: i32, y: i32, reflect: bool, mag: f64, angle_deg: f64) -> Placement {
        let mag = if mag <= 0.0 { 1.0 } else { mag };
        let (s, c) = angle_deg.to_radians().sin_cos();
        let ry = if reflect { -1.0 } else { 1.0 };
        let m = [[c * mag, -s * mag * ry], [s * mag, c * mag * ry]];
        Placement { m, t: (f64::from(x), f64::from(y)) }
    }

    /// `self` after `inner`: `inner` applied first.
    #[must_use]
    pub fn then(&self, inner: &Placement) -> Placement {
        let (a, b) = (self.m, inner.m);
        let m = [
            [a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]],
            [a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]],
        ];
        let t = (
            a[0][0] * inner.t.0 + a[0][1] * inner.t.1 + self.t.0,
            a[1][0] * inner.t.0 + a[1][1] * inner.t.1 + self.t.1,
        );
        Placement { m, t }
    }

    /// A point in the cell's coordinates, in the top's, to the nearest database unit.
    #[must_use]
    pub fn apply(&self, p: (f64, f64)) -> (i64, i64) {
        let x = self.m[0][0] * p.0 + self.m[0][1] * p.1 + self.t.0;
        let y = self.m[1][0] * p.0 + self.m[1][1] * p.1 + self.t.1;
        (x.round() as i64, y.round() as i64)
    }
}

/// Every placement of `cell` under `top`, in the order the hierarchy is walked (elements in file
/// order, arrays column by column). `top` itself is one placement of itself. A reference to a
/// missing cell or one that would make a cycle is skipped, as the flattener skips it.
#[must_use]
pub fn placements(lib: &Library, top: &str, cell: &str) -> Vec<Placement> {
    let map: HashMap<&str, &Cell> = lib.cells.iter().map(|c| (c.name.as_str(), c)).collect();
    let mut out = Vec::new();
    let mut stack = Vec::new();
    walk(top, cell, &map, Placement::identity(), &mut out, &mut stack);
    out
}

fn walk<'l>(
    name: &'l str,
    cell: &str,
    map: &HashMap<&str, &'l Cell>,
    tf: Placement,
    out: &mut Vec<Placement>,
    stack: &mut Vec<&'l str>,
) {
    if name == cell {
        out.push(tf);
        return;
    }
    if stack.len() > 64 || stack.contains(&name) {
        return;
    }
    let Some(c) = map.get(name) else { return };
    stack.push(name);
    for el in &c.elements {
        match el {
            Element::Sref { sname, x, y, reflect, mag, angle } => {
                let child = tf.then(&Placement::reference(*x, *y, *reflect, *mag, *angle));
                walk(sname, cell, map, child, out, stack);
            }
            Element::Aref { sname, cols, rows, pts, reflect, mag, angle } if pts.len() >= 3 => {
                let (cols, rows) = (i32::from((*cols).max(1)), i32::from((*rows).max(1)));
                let o = pts[0];
                let colstep = ((pts[1].0 - o.0) / cols, (pts[1].1 - o.1) / cols);
                let rowstep = ((pts[2].0 - o.0) / rows, (pts[2].1 - o.1) / rows);
                for cc in 0..cols {
                    for rr in 0..rows {
                        let ox = o.0 + cc * colstep.0 + rr * rowstep.0;
                        let oy = o.1 + cc * colstep.1 + rr * rowstep.1;
                        let child = tf.then(&Placement::reference(ox, oy, *reflect, *mag, *angle));
                        walk(sname, cell, map, child, out, stack);
                    }
                }
            }
            _ => {}
        }
    }
    stack.pop();
}

/// A rectangle's four corners, as a polygon.
fn corners(x0: f64, y0: f64, x1: f64, y1: f64) -> Vec<(f64, f64)> {
    vec![(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
}

/// Where the waiver `r` applies in the top cell `top` of `lib`: `top_drawn` is the top's drawn
/// shapes (for `-layer` without `-cell`), `per_um` database units per micron. `Err` when its cell
/// is not in the layout (it then covers nothing).
pub fn area(
    r: &Record,
    lib: &Library,
    top: &str,
    top_drawn: &Drawn,
    per_um: f64,
) -> Result<Area, String> {
    let Scope::Drc { cell, regions, layer, .. } = &r.scope else {
        return Ok(Area::Polygons(Vec::new()));
    };
    let um = |v: f64| v * per_um;
    let rects: Vec<Vec<(f64, f64)>> =
        regions.iter().map(|g| corners(um(g.x0), um(g.y0), um(g.x1), um(g.y1))).collect();
    let as_f = |p: &Vec<(i32, i32)>| -> Vec<(f64, f64)> {
        p.iter().map(|&(x, y)| (f64::from(x), f64::from(y))).collect()
    };
    let Some(cell) = cell else {
        if let Some(ld) = layer {
            let shapes = top_drawn.get(ld).map(Vec::as_slice).unwrap_or(&[]);
            let id = Placement::identity();
            return Ok(Area::Polygons(shapes.iter().map(|p| on(&as_f(p), &id)).collect()));
        }
        if rects.is_empty() {
            return Ok(Area::Everywhere);
        }
        return Ok(Area::Polygons(rects.iter().map(|p| on(p, &Placement::identity())).collect()));
    };
    if !lib.cells.iter().any(|c| &c.name == cell) {
        return Err(format!("cell `{cell}` is not in the layout"));
    }
    // the cell's own shapes, in its coordinates: what -layer and the extent read
    let shapes: Vec<Vec<(f64, f64)>> = if rects.is_empty() {
        let flat = crate::layout::flatten::flatten(lib, cell)?;
        let drawn = drawn_of(&flat.elements);
        match layer {
            Some(ld) => drawn.get(ld).map(Vec::as_slice).unwrap_or(&[]).iter().map(as_f).collect(),
            None => {
                let pts: Vec<&(i32, i32)> = drawn.values().flatten().flatten().collect();
                let xs = pts.iter().map(|p| f64::from(p.0));
                let ys = pts.iter().map(|p| f64::from(p.1));
                let (x0, x1) = xs.fold((f64::MAX, f64::MIN), |(a, b), x| (a.min(x), b.max(x)));
                let (y0, y1) = ys.fold((f64::MAX, f64::MIN), |(a, b), y| (a.min(y), b.max(y)));
                if pts.is_empty() { Vec::new() } else { vec![corners(x0, y0, x1, y1)] }
            }
        }
    } else {
        rects
    };
    let mut polys = Vec::new();
    for p in placements(lib, top, cell) {
        for s in &shapes {
            polys.push(on(s, &p));
        }
    }
    Ok(Area::Polygons(polys))
}

fn on(poly: &[(f64, f64)], p: &Placement) -> Vec<(i64, i64)> {
    poly.iter().map(|&q| p.apply(q)).collect()
}

/// Whether the box `b` and the polygon `poly` touch, edges and corners included.
#[must_use]
pub fn touches(b: &Rect, poly: &[(i64, i64)]) -> bool {
    if poly.is_empty() {
        return false;
    }
    let (bx0, by0, bx1, by1) = (i64::from(b.x0), i64::from(b.y0), i64::from(b.x1), i64::from(b.y1));
    let inside_box = |&(x, y): &(i64, i64)| bx0 <= x && x <= bx1 && by0 <= y && y <= by1;
    if poly.iter().any(inside_box) {
        return true;
    }
    let edges: Vec<((i64, i64), (i64, i64))> =
        (0..poly.len()).map(|i| (poly[i], poly[(i + 1) % poly.len()])).collect();
    let bc = [(bx0, by0), (bx1, by0), (bx1, by1), (bx0, by1)];
    for i in 0..4 {
        let be = (bc[i], bc[(i + 1) % 4]);
        if edges.iter().any(|e| segments_meet(*e, be)) {
            return true;
        }
    }
    // the box wholly inside the polygon: one corner is (crossing number)
    let (px, py) = bc[0];
    let mut inside = false;
    for &((x1, y1), (x2, y2)) in &edges {
        if (y1 > py) != (y2 > py) {
            // x of the edge at py, compared without division
            let lhs = (px - x1) * (y2 - y1);
            let rhs = (x2 - x1) * (py - y1);
            if (y2 > y1 && lhs < rhs) || (y2 < y1 && lhs > rhs) {
                inside = !inside;
            }
        }
    }
    inside
}

fn segments_meet(a: ((i64, i64), (i64, i64)), b: ((i64, i64), (i64, i64))) -> bool {
    let orient = |p: (i64, i64), q: (i64, i64), r: (i64, i64)| {
        let v = i128::from(q.0 - p.0) * i128::from(r.1 - p.1)
            - i128::from(q.1 - p.1) * i128::from(r.0 - p.0);
        v.signum()
    };
    let on_seg = |p: (i64, i64), q: (i64, i64), r: (i64, i64)| {
        q.0.min(r.0) <= p.0 && p.0 <= q.0.max(r.0) && q.1.min(r.1) <= p.1 && p.1 <= q.1.max(r.1)
    };
    let (p1, p2, q1, q2) = (a.0, a.1, b.0, b.1);
    let (d1, d2) = (orient(q1, q2, p1), orient(q1, q2, p2));
    let (d3, d4) = (orient(p1, p2, q1), orient(p1, p2, q2));
    if d1 * d2 < 0 && d3 * d4 < 0 {
        return true;
    }
    (d1 == 0 && on_seg(p1, q1, q2))
        || (d2 == 0 && on_seg(p2, q1, q2))
        || (d3 == 0 && on_seg(q1, p1, p2))
        || (d4 == 0 && on_seg(q2, p1, p2))
}

/// Apply the ledger's waivers AFTER the check: a result of a rule that ran is set aside whole when
/// a waiver for its rule (or `*`) that waives covers it. Each waiver whose area covers a result
/// counts it ([`Ledger::hit`]), whether or not it waives (no reason, expired), so the report says
/// what it would have waived. The geometry is never cut: removing the waived region before
/// checking would make new edges and change what the rule finds next to it. A rule that did not
/// run keeps its NOT RUN; a waiver never turns it into a result. `areas[k]` is the area of the
/// ledger's `k`-th usable waiver. Returns, per rule run (same order), its waived results.
pub fn apply(runs: &mut [RuleRun], ledger: &mut Ledger, areas: &[Area]) -> Vec<Vec<Marker>> {
    let mut per_rule = Vec::with_capacity(runs.len());
    for r in runs.iter_mut() {
        let mut waived = Vec::new();
        if r.not_run.is_none() {
            let mine: Vec<usize> = (0..ledger.usable.len())
                .filter(|&k| match &ledger.record(k).scope {
                    Scope::Drc { rules, .. } => rules.iter().any(|x| x == "*" || *x == r.name),
                    Scope::Sdc { .. } => false,
                })
                .collect();
            let mut kept = Vec::with_capacity(r.markers.len());
            for m in r.markers.drain(..) {
                let b = marker_box(&m);
                let mut set_aside = false;
                for &k in &mine {
                    let covers = match &areas[k] {
                        Area::Everywhere => true,
                        Area::Polygons(ps) => ps.iter().any(|p| touches(&b, p)),
                    };
                    if covers && ledger.hit(k) {
                        set_aside = true;
                    }
                }
                if set_aside {
                    waived.push(m);
                } else {
                    kept.push(m);
                }
            }
            r.markers = kept;
        }
        per_rule.push(waived);
    }
    per_rule
}

#[cfg(test)]
mod tests {
    use super::*;

    const TODAY: &str = "2026-12-18";

    fn rect(x0: i32, y0: i32, x1: i32, y1: i32) -> Rect {
        Rect { x0, y0, x1, y1 }
    }

    fn sh(x0: i32, y0: i32, x1: i32, y1: i32) -> Marker {
        Marker::Shape { rect: rect(x0, y0, x1, y1), value: 4 }
    }

    fn boundary(layer: i16, x0: i32, y0: i32, x1: i32, y1: i32) -> Element {
        Element::Boundary { layer, datatype: 0, pts: vec![(x0, y0), (x1, y0), (x1, y1), (x0, y1), (x0, y0)] }
    }

    fn sref(sname: &str, x: i32, y: i32, reflect: bool, mag: f64, angle: f64) -> Element {
        Element::Sref { sname: sname.into(), x, y, reflect, mag, angle }
    }

    fn lib(cells: Vec<(&str, Vec<Element>)>) -> Library {
        let cells = cells.into_iter().map(|(n, e)| Cell { name: n.into(), elements: e }).collect();
        Library { cells, ..Library::default() }
    }

    /// Rule: a `waive_drc` command is read by Tcl's rules into the shared waiver record: `-rule`
    /// is a list (`*` allowed), `-region` repeats and is four numbers in microns, `-layer` is
    /// LAYER/DATATYPE; the who/when options are kept.
    #[test]
    fn a_command_reads_into_the_shared_record() {
        let f = parse(
            "waive_drc -id W-0001 -rule {M1.S.1 M2.S.1} -cell sram -region {0 0 5 200} \\\n\
             -region {2 3 0.5 1.25} -reason {vendor sign-off} -owner {pd} -approved_by {lead} \\\n\
             -approved_on 2026-12-18 -expires 2027-06-30\n\
             waive_drc -id W-0002 -rule * -cell io -layer 81/4 -reason {r}\n",
            "w.tcl",
        );
        assert!(f.malformed.is_empty(), "{:?}", f.malformed);
        let r = &f.records[0];
        assert_eq!((r.id.as_str(), r.index, r.source.as_str()), ("W-0001", 1, "w.tcl"));
        assert_eq!((r.approved_by.as_deref(), r.expires.as_deref()), (Some("lead"), Some("2027-06-30")));
        let Scope::Drc { rules, cell, regions, layer } = &r.scope else { panic!("{r:?}") };
        assert_eq!(rules, &["M1.S.1", "M2.S.1"]);
        assert_eq!(cell.as_deref(), Some("sram"));
        assert_eq!(regions[1], Region { x0: 2.0, y0: 3.0, x1: 0.5, y1: 1.25 });
        assert_eq!(*layer, None);
        let Scope::Drc { rules, layer, .. } = &f.records[1].scope else { panic!() };
        assert_eq!((rules.as_slice(), *layer), (&["*".to_string()][..], Some((81, 4))));
    }

    /// Rule: a command that is not a valid waiver is malformed, with why, and the others still
    /// read: no `-rule`, a region that is not four numbers, a layer that is not L/D, `-layer` with
    /// `-region`, an unknown option, a date the calendar lacks, another command.
    #[test]
    fn a_bad_command_is_malformed_and_the_rest_still_read() {
        let f = parse(
            "waive_drc -id A -reason {r}\n\
             waive_drc -id B -rule R -region {0 0 1} -reason {r}\n\
             waive_drc -id C -rule R -layer 81 -reason {r}\n\
             waive_drc -id D -rule R -layer 81/4 -region {0 0 1 1} -reason {r}\n\
             waive_drc -id E -rule R -size 3 -reason {r}\n\
             waive_drc -id F -rule R -expires 2026-02-31 -reason {r}\n\
             set x 1\n\
             waive_drc -id G -rule R -reason {ok}\n",
            "w.tcl",
        );
        assert_eq!(f.records.len(), 1);
        assert_eq!(f.records[0].id, "G");
        let got: Vec<(usize, &str)> = f.malformed.iter().map(|m| (m.index, m.why.as_str())).collect();
        assert_eq!(got.len(), 7, "{got:?}");
        assert!(got[0].1.contains("no `-rule`"));
        assert!(got[1].1.contains("four numbers"));
        assert!(got[2].1.contains("LAYER/DATATYPE"));
        assert!(got[3].1.contains("alternatives"));
        assert!(got[4].1.contains("`-size`"));
        assert!(got[5].1.contains("YYYY-MM-DD"));
        assert_eq!(f.malformed[6].to_string(), "command 7: `set` is not `waive_drc`");
        assert_eq!(f.malformed[1].to_string(), "command 2 (B): `-region {0 0 1}` is not four numbers, x0 y0 x1 y1 in microns");
    }

    /// Rule: a placement composes as the GDS does: reflection about x, then magnification, then
    /// rotation, then translation, and a reference inside a reference applies the inner first.
    #[test]
    fn a_placement_composes_reflection_magnification_rotation_and_translation() {
        let p = Placement::reference(100, 0, true, 2.0, 90.0);
        // (3, 1): reflect -> (3, -1); x2 -> (6, -2); rotate 90 -> (2, 6); +100 -> (102, 6)
        assert_eq!(p.apply((3.0, 1.0)), (102, 6));
        let outer = Placement::reference(0, 1000, false, 1.0, 180.0);
        assert_eq!(outer.then(&p).apply((3.0, 1.0)), (-102, 994));
        assert_eq!(Placement::reference(5, 5, false, 0.0, 0.0).apply((1.0, 1.0)), (6, 6), "mag 0 is 1");
    }

    /// Rule: a cell is found at every placement under the top, through nested references and
    /// every element of an array; the top is a placement of itself; a missing cell has none.
    #[test]
    fn every_placement_of_a_cell_is_found() {
        let l = lib(vec![
            ("top", vec![
                sref("mid", 1000, 0, false, 1.0, 0.0),
                sref("ip", 0, 0, false, 1.0, 90.0),
                Element::Aref { sname: "ip".into(), cols: 2, rows: 1, pts: vec![(0, 5000), (400, 5000), (0, 5100)], reflect: false, mag: 1.0, angle: 0.0 },
            ]),
            ("mid", vec![sref("ip", 10, 20, true, 1.0, 0.0)]),
            ("ip", vec![boundary(1, 0, 0, 10, 10)]),
        ]);
        let origins: Vec<(i64, i64)> = placements(&l, "top", "ip").iter().map(|p| p.apply((0.0, 0.0))).collect();
        assert_eq!(origins, [(1010, 20), (0, 0), (0, 5000), (200, 5000)]);
        let up: Vec<(i64, i64)> = placements(&l, "top", "ip").iter().map(|p| p.apply((0.0, 1.0))).collect();
        assert_eq!(up[0], (1010, 19), "mirrored about x inside mid");
        assert_eq!(up[1], (-1, 0), "rotated 90");
        assert_eq!(placements(&l, "top", "top").len(), 1);
        assert!(placements(&l, "top", "nope").is_empty());
    }

    /// Rule: a box and a polygon touch when they overlap, share an edge or a corner, or one holds
    /// the other; a gap of one unit is not touching.
    #[test]
    fn a_box_touches_a_polygon_by_overlap_edge_corner_or_containment() {
        let sq = vec![(0, 0), (10, 0), (10, 10), (0, 10)];
        assert!(touches(&rect(5, 5, 20, 20), &sq), "overlap");
        assert!(touches(&rect(10, 2, 20, 5), &sq), "a shared edge");
        assert!(touches(&rect(10, 10, 20, 20), &sq), "a shared corner");
        assert!(touches(&rect(2, 2, 3, 3), &sq), "the box inside the polygon");
        assert!(touches(&rect(-5, -5, 50, 50), &sq), "the polygon inside the box");
        assert!(!touches(&rect(11, 0, 20, 10), &sq), "a gap");
        let diamond = vec![(10, 0), (20, 10), (10, 20), (0, 10)];
        assert!(!touches(&rect(0, 0, 4, 4), &diamond), "inside the bounding box, outside the polygon");
        assert!(touches(&rect(4, 4, 6, 6), &diamond), "across the slanted edge");
        let cross = vec![(0, 4), (20, 4), (20, 6), (0, 6)];
        assert!(touches(&rect(8, 0, 12, 10), &cross), "crossing with no corner inside either");
    }

    fn ledger_areas<'r>(f: &'r WaiverFile, l: &Library, top: &str, per_um: f64) -> (Ledger<'r>, Vec<Area>) {
        let ledger = Ledger::new(&f.records, f.malformed.clone(), "drc", "w.tcl", TODAY);
        let top_drawn = drawn_of(&crate::layout::flatten::flatten(l, top).unwrap().elements);
        let areas = (0..ledger.usable.len()).map(|k| area(ledger.record(k), l, top, &top_drawn, per_um).unwrap()).collect();
        (ledger, areas)
    }

    /// Rule (waivers are applied after the check): a result whose box touches a waiver's region,
    /// edges included, is set aside WHOLE (not clipped), for the named rule or `*` only; results
    /// elsewhere and other rules' results stay; a NOT RUN rule stays NOT RUN with nothing waived;
    /// a waiver that matched nothing is stale; the region is in microns.
    #[test]
    fn waivers_set_results_aside_after_the_check() {
        let l = lib(vec![("top", vec![boundary(1, 0, 0, 1000, 1000)])]);
        let f = parse(
            "waive_drc -id W1 -rule A -region {0.1 0.1 0.15 0.15} -reason {r}\n\
             waive_drc -id W2 -rule A -region {0.01 0.01 0.02 0.02} -reason {r}\n\
             waive_drc -id W3 -rule * -region {0.505 0.505 0.6 0.6} -reason {r}\n\
             waive_drc -id W4 -rule C -reason {r}\n\
             waive_drc -id W5 -rule A -region {0.9 0.9 0.901 0.901} -reason {r}\n",
            "w.tcl",
        );
        let mut runs = vec![
            RuleRun { name: "A".into(), not_run: None, markers: vec![sh(0, 0, 10, 10), sh(95, 95, 200, 200), sh(300, 300, 310, 310)] },
            RuleRun { name: "B".into(), not_run: None, markers: vec![sh(0, 0, 10, 10)] },
            RuleRun { name: "C".into(), not_run: Some("form not run: X".into()), markers: vec![] },
            RuleRun { name: "D".into(), not_run: None, markers: vec![sh(500, 500, 510, 510)] },
        ];
        let (mut ledger, areas) = ledger_areas(&f, &l, "top", 1000.0);
        let got = apply(&mut runs, &mut ledger, &areas);
        let n = |r: &RuleRun| r.markers.len();
        assert_eq!(runs.iter().map(n).collect::<Vec<_>>(), [1, 1, 0, 0], "A keeps only the far result; B untouched");
        assert_eq!(got.iter().map(Vec::len).collect::<Vec<_>>(), [2, 0, 0, 1]);
        assert_eq!(got[0][1], sh(95, 95, 200, 200), "a result partly inside is waived whole, not clipped");
        assert_eq!(runs[2].not_run.as_deref(), Some("form not run: X"));
        let stale: Vec<String> = ledger.notes("result").iter().filter(|x| x.code == "waiver-stale").map(|x| x.message.clone()).collect();
        assert_eq!(stale.len(), 2, "{stale:?}");
        assert!(stale[0].contains("`W4`") && stale[1].contains("`W5`"), "{stale:?}");
    }

    /// Rule: with `-cell`, the region is in the cell's coordinates and applies at every placement
    /// of the cell (here a plain one and one rotated 90 degrees and mirrored); without a region,
    /// the cell's extent at each placement; a result of the same rule away from every placement
    /// stays.
    #[test]
    fn a_cell_waiver_follows_the_cell_to_every_placement() {
        let l = lib(vec![
            ("top", vec![sref("ip", 0, 0, false, 1.0, 0.0), sref("ip", 5000, 0, true, 1.0, 90.0)]),
            ("ip", vec![boundary(1, 0, 0, 1000, 2000)]),
        ]);
        // region (0..0.1, 0..0.1) um in ip: at (0,0) it is 0..100; mirrored then rotated 90 the
        // axes swap, so at (5000,0) it is x 5000..5100, y 0..100
        let f = parse("waive_drc -id W1 -rule A -cell ip -region {0 0 0.1 0.1} -reason {r}\n", "w.tcl");
        let markers = vec![sh(50, 50, 60, 60), sh(5020, 20, 5030, 30), sh(4000, 20, 4010, 30), sh(500, 1500, 510, 1510)];
        let mut runs = vec![RuleRun { name: "A".into(), not_run: None, markers: markers.clone() }];
        let (mut ledger, areas) = ledger_areas(&f, &l, "top", 1000.0);
        let got = apply(&mut runs, &mut ledger, &areas);
        assert_eq!(got[0], [sh(50, 50, 60, 60), sh(5020, 20, 5030, 30)], "{:?}", areas);
        // the extent: the plain copy spans 0..1000 x 0..2000, the other x 5000..7000, y 0..1000
        let f = parse("waive_drc -id W1 -rule A -cell ip -reason {r}\n", "w.tcl");
        let mut runs = vec![RuleRun { name: "A".into(), not_run: None, markers: markers.clone() }];
        let (mut ledger, areas) = ledger_areas(&f, &l, "top", 1000.0);
        let got = apply(&mut runs, &mut ledger, &areas);
        assert_eq!(got[0].len(), 3, "all but the result between the copies");
        assert_eq!(runs[0].markers, [sh(4000, 20, 4010, 30)]);
        let far = vec![sh(8000, 8000, 8010, 8010)];
        let mut runs = vec![RuleRun { name: "A".into(), not_run: None, markers: far }];
        let got = apply(&mut runs, &mut ledger, &areas);
        assert!(got[0].is_empty());
        let missing = parse("waive_drc -id W1 -rule A -cell nope -reason {r}\n", "w.tcl");
        let top_drawn = Drawn::new();
        assert!(area(&missing.records[0], &l, "top", &top_drawn, 1000.0).unwrap_err().contains("`nope`"));
    }

    /// Rule: with `-layer L/D`, the waived areas are the shapes drawn on that layer: inside
    /// `-cell` at each placement when it is given (the IP carries its waiver geometry), else in
    /// the top flattened; a result touching no such shape stays.
    #[test]
    fn a_waiver_layer_waives_what_its_shapes_touch() {
        let l = lib(vec![
            ("top", vec![sref("ip", 10_000, 0, false, 1.0, 0.0), boundary(81, 0, 0, 100, 100)]),
            ("ip", vec![boundary(1, 0, 0, 1000, 1000), boundary(81, 200, 200, 300, 300)]),
        ]);
        let markers = vec![sh(10_250, 250, 10_260, 260), sh(10_600, 600, 10_610, 610), sh(50, 50, 60, 60)];
        let f = parse("waive_drc -id W1 -rule A -cell ip -layer 81/0 -reason {r}\n", "w.tcl");
        let mut runs = vec![RuleRun { name: "A".into(), not_run: None, markers: markers.clone() }];
        let (mut ledger, areas) = ledger_areas(&f, &l, "top", 1000.0);
        let got = apply(&mut runs, &mut ledger, &areas);
        assert_eq!(got[0], [sh(10_250, 250, 10_260, 260)], "only the result on the IP's waiver shape");
        let f = parse("waive_drc -id W1 -rule A -layer 81/0 -reason {r}\n", "w.tcl");
        let mut runs = vec![RuleRun { name: "A".into(), not_run: None, markers }];
        let (mut ledger, areas) = ledger_areas(&f, &l, "top", 1000.0);
        let got = apply(&mut runs, &mut ledger, &areas);
        assert_eq!(got[0].len(), 2, "the top flattened holds both waiver shapes");
    }

    /// Rule: a waiver with no reason, or past its `-expires` day, waives nothing; it still counts
    /// what it covers, so the report says no-reason or expired rather than stale. With neither
    /// `-cell`, `-region` nor `-layer` a waiver covers every result of its rules.
    #[test]
    fn a_waiver_without_a_reason_or_expired_waives_nothing() {
        let l = lib(vec![("top", vec![boundary(1, 0, 0, 1000, 1000)])]);
        let f = parse(
            "waive_drc -id W1 -rule A -reason {}\n\
             waive_drc -id W2 -rule A -reason {r} -expires 2026-12-17\n\
             waive_drc -id W3 -rule A -reason {r} -expires 2026-12-18\n",
            "w.tcl",
        );
        let mut runs = vec![RuleRun { name: "A".into(), not_run: None, markers: vec![sh(0, 0, 1, 1)] }];
        let (mut ledger, areas) = ledger_areas(&f, &l, "top", 1000.0);
        let got = apply(&mut runs, &mut ledger, &areas);
        assert_eq!(got[0].len(), 1, "W3 applies through its day");
        let tags: Vec<&str> = ledger.report().iter().map(|r| r.status.tag()).collect();
        assert_eq!(tags, ["no-reason", "expired", "applied"]);
    }
}
