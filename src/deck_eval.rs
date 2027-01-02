//! Rule-deck evaluation: runs the rule checks of a deck read by [`crate::deck`] over a layout.
//!
//! The stages, each one function, called in order by [`run`]:
//! 1. [`layer_map`] — `LAYER name n...` and `LAYER MAP g DATATYPE [==] d n`: which drawn (layer, datatype)
//!    pairs each declared layer reads.
//! 2. [`definitions`] — every `name = expression` at deck level.
//! 3. [`eval_rule`] — per rule, each body statement that is not an assignment is an output; layers are
//!    evaluated on demand and kept (a deck-level derived layer is computed once for the whole run). A layer
//!    defined inside a rule body is local to that rule: it shadows a deck-level name of the same spelling for
//!    that rule only, and is computed afresh for each rule (many rules reuse local names such as `v`).
//!
//! Operations run only in the exact forms listed in [`FORMS`], each with the option set it was proven with;
//! any other form makes the rule NOT RUN with the form named, never a silent pass.
//!
//! Semantics (no specification is public; each is a stated interpretation pinned by a unit test):
//! - Distances are given in microns and compared strictly (`< d`); converted to database units of the layout.
//! - `A INTERACT B`: polygons of A that overlap B or share an edge with it; a contact at a corner point only
//!   counts with `SINGULAR ALSO`. `NOT INTERACT` is the rest of A.
//! - `A INSIDE B`: polygons of A wholly covered by B (a shared edge is inside). `OUTSIDE`: polygons of A that
//!   share no area with B. `NOT INSIDE` / `NOT OUTSIDE` are the rest of A.
//! - Polygons are the connected parts of the merged layer (an edge in common joins; a corner point does not).
//! - `A COIN EDGE B`: the parts of A's edges (a polygon layer's boundary, or an edge layer) that lie on an edge
//!   of B, either side and either direction; a point in common is not a part. `NOT COIN EDGE` is the rest of A's
//!   edges. The result is an edge layer.
//! - `CONVEX EDGE L ANGLEk c a LENGTHk c l ... WITH LENGTH c w`: the maximal boundary edges of L whose corner at
//!   each end has an angle (inside the solid, degrees: 90 convex, 270 concave) and a neighbouring edge length
//!   meeting that end's constraints, and whose own length meets WITH LENGTH. Which end is 1 is not settled by
//!   any public source: constraints that differ run only where both ways round give the same edges.
//! - `EXT|INT|ENC ... REGION`: the area between each measured pair (see [`Region`]); exact where the facing edges
//!   share their run, else bounded, and then used only where every reading gives the same answer.
//! - `X INSIDE CELL "pattern" WITH LAYER W` / `X NOT INSIDE CELL ...`: the parts of X from placements of the cells
//!   that match the pattern and hold W, and the rest of X. Which cells qualify (the top cell included or not; W
//!   in the cell itself or anywhere below it) and what of a DERIVED X counts as coming from a cell both depend on
//!   the hierarchy, and no public source settles them. The evaluator works on the flattened layout, so the form
//!   runs only where every reading agrees: W is a drawn layer and the layout holds none of it, so no cell
//!   qualifies; INSIDE CELL is then empty and NOT INSIDE CELL is all of X. With W present it does not run.
//! - Angled shapes: a layer holding a polygon with an edge that is neither horizontal nor vertical is kept as
//!   exact polygons ([`Value::Angled`], merged by the any-angle boolean of the layout kernel). The forms marked
//!   "(any angle)" in [`FORMS`] run on it exactly; every other form on it is NOT RUN, naming the angled shapes.
//!   Where the kernel would have to round (two edges crossing between grid points) or a drawn polygon crosses
//!   itself (its reading would depend on a fill rule), the rule is NOT RUN with that reason. A result with no
//!   angled edge left is an ordinary rectilinear layer again.
//! - Angled `EXT|INT|ENC`: Euclidean edge pairs at any angle, decided exactly ([`crate::any_measure`]). On angled
//!   layers one-layer INT is Euclidean (corner-to-corner pairs across the inside included, the reference's
//!   default metric); on orthogonal layers it stays the square-across width it was proven with.
//! - Angled `A INTERACT B`: a polygon of A interacts when it has area in common with B or a boundary run of
//!   positive length on B's boundary; a single point in common (a vertex on an edge, or two vertices) counts
//!   only with `SINGULAR ALSO`, as a corner point does on rectilinear shapes.

#![cfg_attr(not(test), deny(clippy::unwrap_used))]

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use crate::deck_store::{Got, Key, Made, Store};

use crate::any_measure;
use crate::deck::{items, signature, Item, Stmt, Symbols, Tok};
use crate::drc::bbox_edge;
use crate::layout::boolean::{self, Op};
use crate::layout::boolean_any::{self as ba, Polygon};
use crate::layout::edges::{edges_and, edges_not, Axis, Edge, EdgeCover};
use crate::layout::geom::Rect;
use crate::layout::index::RegionIndex;
use crate::mask_rules::{
    axis_span, bbox_of, components, corner_touches, covered_runs, every_polygon, ext_pairs_lim, grown, narrow_lim, corner_widths, internal_pairs, open_parts, open_runs, wide_part, within_lim,
    within_through, Marker, Merged,
};

/// The forms that run (per parenthesis level, groups as `L`, values as `n`).
pub const FORMS: &[&str] = &[
    "L AND L",
    "L NOT L",
    "L OR L",
    "OR L L...",
    "COPY L",
    "PUSH L [LOCATE L] (the layout is flat: the same shapes)",
    "DFM COPY L [L]... (polygon layers)",
    "DFM PROPERTY L L... OVERLAP ABUT ALSO MULTI [name = expression]... (no limit, no division: the first layer)",
    "EXTENT",
    "HOLES INNER L (as HOLES L INNER)",
    "EXPAND TEXT s|n L BY n [PRIMARY ONLY] (`?` in a name: any run of characters; a variable may list names)",
    "VERTEX L cmp n [cmp n] (polygons with no hole, no angled edge)",
    "L WITH WIDTH == n, WITH WIDTH L == n (rectangles, and polygons with no part that wide)",
    "EXTENTS L CENTERS n (where the square lands on the grid)",
    "MERGE L BY - n (the merged layer; an interpretation)",
    "[NOT] NET L name..., L [NOT] NET name... (polygons on the nets with these labels; `?` in a quoted name: any run of characters)",
    "PATHCHK POWER [PORTS ALSO] [L] POWERNAME name... (only where no net has such a name: nothing)",
    "L [NOT] INTERACT L cmp n BY NET (the nets met are counted, not the polygons)",
    "L INTERACT L",
    "L INTERACT L SINGULAR ALSO",
    "L NOT INTERACT L",
    "L INSIDE L",
    "L NOT INSIDE L",
    "L OUTSIDE L",
    "L NOT OUTSIDE L",
    "EXT L < n ABUT < 90 SINGULAR [REGION] (ABUT < a, 0 < a <= 90, the same on orthogonal shapes)",
    "EXT L L < n ABUT < 90 SINGULAR [REGION]",
    "INT L < n ABUT < 90 SINGULAR [REGION]",
    "L ENC L < n ABUT < 90 SINGULAR [REGION]",
    "ENC L L < n ABUT < 90 SINGULAR [REGION]",
    "(a REGION output) [NOT] INTERACT|INSIDE|OUTSIDE L (where every reading of the region agrees)",
    "AREA L < n",
    "NOT RECTANGLE L ORTHOGONAL ONLY",
    "L COIN EDGE L",
    "L [NOT] INSIDE EDGE L",
    "L [NOT] TOUCH L [cmp n]",
    "TOUCH L L",
    "L [NOT] OUTSIDE EDGE L",
    "L INSIDE CELL s WITH LAYER L (W drawn and absent from the layout)",
    "L NOT INSIDE CELL s WITH LAYER L (W drawn and absent from the layout)",
    "L NOT COIN EDGE L",
    "CONVEX EDGE L ANGLE1 c n [LENGTH1 c n] ANGLE2 c n [LENGTH2 c n] [WITH LENGTH c n [c n]] (where both ways round agree)",
    "L [NOT] CUT L, [NOT] CUT L L",
    "L [NOT] LENGTH|ANGLE|AREA cmp n, NOT LENGTH|AREA L cmp n",
    "L [NOT] INTERACT|ENCLOSE|WITH EDGE|TOUCH L cmp n, != n (a polygon with none refused where readings part)",
    "L [NOT] INTERACT L cmp n SINGULAR ALSO",
    "L WITH WIDTH cmp n cmp n, L NOT WITH WIDTH cmp n",
    "WITH NEIGHBOR L [L] cmp n SPACE cmp n CENTERS",
    "L [NOT] TOUCH EDGE L ENDPOINT ONLY|ALSO (an end on an end)",
    "EXT|INT|ENC [L] ... OPPOSITE (the parts measured), EXT|INT|ENC (NAME) ... OPPOSITE (the parts not measured)",
    "OFFGRID L n (with PRECISION)",
    "EXT|INT L <[=] n ABUT == 90 INTERSECTING ONLY [REGION EXTENTS], EXT|INT [L] ... (the corners)",
    "OPPOSITE SYMMETRIC; L ENC L < n ... INSIDE ALSO (where the option changes nothing)",
    "EXPAND EDGE L BY n [CORNER FILL] (both sides)",
    "INT L == n OPPOSITE REGION CENTERLINE n [PARA ONLY]",
    "L AND|NOT|OR|XOR L, AND|NOT|XOR L L, OR L L..., COPY L (any angle)",
    "L [NOT] INTERACT L [SINGULAR ALSO], L [NOT] INSIDE L, L [NOT] OUTSIDE L (any angle)",
    "AREA L cmp n [cmp n] (any angle)",
    "L [NOT] COIN EDGE L, L [NOT] TOUCH EDGE L, L [NOT] INSIDE EDGE L, L [NOT] OUTSIDE EDGE L (any angle)",
    "ANGLE L cmp n [cmp n] with n 0, 45 or 90 (any angle; exact)",
    "L [NOT] TOUCH L [cmp n], TOUCH L L, L [NOT] ENCLOSE L [cmp n], L [NOT] WITH EDGE L [cmp n] (any angle)",
    "L WITH WIDTH cmp n, WITH WIDTH L cmp n (any angle: an angled polygon only where its box is no wider than n)",
    "SIZE L BY [-] n [UNDEROVER|OVERUNDER] (any angle: edges of whole-unit length, corners of 90 degrees or more, every moved vertex on the grid)",
    "SIZE L BY n TRUNCATE n [UNDEROVER|OVERUNDER] (orthogonal shapes only, where it is the same SIZE)",
    "GROW|SHRINK L LEFT|RIGHT|TOP|BOTTOM BY n ... (either operand order; orthogonal shapes only)",
    "[NOT] RECTANGLE L cmp n BY cmp n [ORTHOGONAL ONLY], [NOT] RECTANGLE L == n [ORTHOGONAL ONLY] (whichever way it lies)",
    "EXT L [L] < n, INT L < n, [L] ENC L [L] < n [ABUT < a] [SINGULAR] [OPPOSITE] [REGION] (any angle; Euclidean, exact; REGION where exact and on the grid; ENC with every inner shape inside)",
];

/// What an expression evaluates to.
#[derive(Clone)]
pub(crate) enum Value {
    Poly(Arc<Merged>),
    Results(Arc<Vec<Marker>>),
    /// An edge layer: directed boundary edges (or parts of them), the solid on the left of each.
    Edges(Arc<Vec<Edge>>),
    /// The regions of a check's measured pairs (`REGION`), each bounded by what every reading holds and a box
    /// every reading lies within (see [`Region`]).
    Regions(Arc<Vec<Region>>),
    /// A polygon layer holding angled edges: its merged polygons, exact (connected through an edge in common,
    /// not through a point).
    Angled(Arc<Vec<Polygon>>),
    /// An edge layer holding an angled edge: directed edges (or parts of them), the solid on the left of each.
    /// Kept apart from [`Value::Edges`] so a form with no any-angle reading never takes it as rectilinear.
    AngledEdges(Arc<Vec<Edge>>),
}

/// One measured pair's region (`EXT|INT|ENC ... REGION`). The region of a pair is the area between its two
/// measured edge parts. Where the facing edges project onto each other, every reading holds the rectangle
/// between them over the shared run (`lo`); a Euclidean measurement can also take in the ends of the longer
/// edge past that run (up to `d` further), and a corner-to-corner pair is an angled quadrilateral, so `hi` is a
/// box every reading lies within. Exact when `lo == Some(hi)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Region {
    pub lo: Option<Rect>,
    pub hi: Rect,
}

impl Region {
    fn exact(&self) -> bool {
        self.lo == Some(self.hi)
    }
}

/// The region of one measured pair (two edges `(x1, y1, x2, y2)` and their distance), for a check measured
/// below `d`. A corner point-touch (SINGULAR) and an enclosure crossing have no settled region: an error.
/// `INT L cmp n OPPOSITE REGION [CENTERLINE w] [PARA ONLY] [PROJ cmp n [cmp n]]`.
fn strips_form(form: &str) -> bool {
    let Some((head, r)) = form.split_once(" OPPOSITE REGION") else { return false };
    let r = r.strip_prefix(" CENTERLINE n").unwrap_or(r);
    let r = r.strip_prefix(" PARA ONLY").unwrap_or(r);
    let limits = |r: &str| r.split(' ').enumerate().all(|(i, w)| if i % 2 == 0 { ["<", "<=", ">", ">="].contains(&w) } else { w == "n" });
    ["INT L == n", "INT L < n", "INT L <= n"].contains(&head) && (r.is_empty() || r.strip_prefix(" PROJ ").is_some_and(limits))
}

/// The layer whose polygons a definition selects from or cuts, so whose nets its pieces are on: the first operand of
/// INTERACT, INSIDE, ..., AND, NOT, or of COPY, through parentheses.
fn net_origin(its: &[Item]) -> Option<String> {
    let of = |i: &Item| match i {
        Item::Layer(l) => Some(l.clone()),
        Item::Group(g) => net_origin(g),
        _ => None,
    };
    match its {
        [one] => of(one),
        [Item::Words(w), l] if w[..] == ["COPY"] => of(l),
        [Item::Words(w), l, ..] if w[..] == ["NET", "AREA", "RATIO"] || w[..] == ["NET"] || w[..] == ["NOT", "NET"] => of(l),
        [l, Item::Words(w), ..] => {
            let op = if w[0] == "NOT" { w.get(1).map_or("NOT", String::as_str) } else { w[0].as_str() };
            if op == "NET" {
                return of(l);
            }
            let keeps = ["AND", "NOT", "INTERACT", "INSIDE", "OUTSIDE", "ENCLOSE", "TOUCH", "CUT"].contains(&op);
            (keeps && w.get(1).map(String::as_str) != Some("EDGE") && w.get(2).map(String::as_str) != Some("EDGE")).then(|| of(l))?
        }
        _ => None,
    }
}

/// The CONNECT statements of a deck, how many of them each definition sees, and how many each rule (in deck order). An empty
/// entry is a DISCONNECT: the nets of what follows start after the last one seen.
pub(crate) fn connectivity(stmts: &[Stmt]) -> (Vec<Vec<String>>, HashMap<String, usize>, Vec<usize>) {
    // CONNECT statements in deck order; with incremental connect, each definition and rule sees those before it
    let word = |t: &Tok| if let Tok::Word(w) = t { Some(w.to_ascii_uppercase()) } else { None };
    let incremental = stmts.iter().any(|st| {
        matches!(st, Stmt::Plain { toks, .. } if toks.iter().filter_map(word).collect::<Vec<_>>() == ["DRC", "INCREMENTAL", "CONNECT", "YES"])
    });
    let mut connects: Vec<Vec<String>> = Vec::new();
    let mut def_conn = HashMap::new();
    let mut at: Vec<usize> = Vec::new();
    for st in stmts {
        match st {
            Stmt::Plain { toks, .. } if toks.first().and_then(word).as_deref() == Some("CONNECT") => {
                connects.push(toks[1..].iter().filter_map(|t| if let Tok::Word(w) = t { Some(w.clone()) } else { None }).collect());
            }
            // all nets made so far are dropped, and the CONNECTs that follow start anew: an entry with no words
            Stmt::Plain { toks, .. } if incremental && toks.len() == 1 && toks.first().and_then(word).as_deref() == Some("DISCONNECT") => {
                connects.push(Vec::new());
            }
            Stmt::Plain { toks, .. } => {
                if let Some((n, _)) = assignment(toks) {
                    def_conn.insert(n.clone(), connects.len());
                }
            }
            Stmt::Rule { .. } => at.push(connects.len()),
            _ => {}
        }
    }
    let total = connects.len();
    if !incremental {
        def_conn.values_mut().for_each(|v| *v = total);
        at.iter_mut().for_each(|v| *v = total);
    }
    (connects, def_conn, at)
}

/// The connected layer whose net the pieces of a CONNECTED operand take: a layer in the connectivity itself; for
/// `A AND B` (either spelling) the one of A and B that is (a piece lies inside it, so inside one of its polygons);
/// for `A NOT B` A, as for what selects whole polygons of A. `None` where no single layer is settled: both operands of AND connected, neither, or another
/// operation.
pub(crate) fn net_source(it: &Item, connected: &dyn Fn(&str) -> bool) -> Option<String> {
    match it {
        Item::Layer(n) => connected(n).then(|| n.clone()),
        Item::Group(g) => {
            let ops: Vec<&Item> = g.iter().filter(|i| matches!(i, Item::Layer(_) | Item::Group(_))).collect();
            match level_form(g).as_str() {
                "L" => net_source(ops[0], connected),
                "L AND L" | "AND L L" => {
                    let s: Vec<String> = ops.iter().filter_map(|o| net_source(o, connected)).collect();
                    (s.len() == 1).then(|| s[0].clone())
                }
                "L NOT L" | "NOT L L" => net_source(ops[0], connected),
                // whole polygons of the first layer
                f if f.starts_with("NET AREA RATIO L ") && !f.contains("ACCUMULATE") => net_source(ops[0], connected),
                f if ["INTERACT", "INSIDE", "OUTSIDE", "ENCLOSE", "TOUCH", "CUT"].iter().any(|w| {
                    f.strip_prefix("L ").is_some_and(|r| r.strip_prefix("NOT ").unwrap_or(r).strip_prefix(w).is_some_and(|r| r.starts_with(" L")))
                }) =>
                {
                    net_source(ops[0], connected)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Two parallel segments that project onto each other over a run of positive length.
fn projecting(a: [i32; 4], b: [i32; 4]) -> bool {
    let (ah, bh) = (a[1] == a[3] && a[0] != a[2], b[1] == b[3] && b[0] != b[2]);
    let (av, bv) = (a[0] == a[2] && a[1] != a[3], b[0] == b[2] && b[1] != b[3]);
    let over = |p0: i32, p1: i32, q0: i32, q1: i32| p0.min(p1).max(q0.min(q1)) < p0.max(p1).min(q0.max(q1));
    (ah && bh && over(a[0], a[2], b[0], b[2])) || (av && bv && over(a[1], a[3], b[1], b[3]))
}

/// The region of one measured pair; `opposite`: measured square across, so a projecting pair's region is the
/// rectangle over the shared run, exact.
fn region_of(a: [i32; 4], b: [i32; 4], value: i64, d: i64, opposite: bool) -> Result<Region, String> {
    let bb = |s: [i32; 4]| Rect { x0: s[0].min(s[2]), y0: s[1].min(s[3]), x1: s[0].max(s[2]), y1: s[1].max(s[3]) };
    let (ra, rb) = (bb(a), bb(b));
    if value == 0 {
        return Err(if ra.x0 == ra.x1 && ra.y0 == ra.y1 {
            "form not run: REGION of a corner point-touch (no settled output)".to_string()
        } else if a == b && (ra.x0 == ra.x1 || ra.y0 == ra.y1) {
            "form not run: REGION of abutting edges, distance 0 (no settled output)".to_string()
        } else {
            "form not run: REGION of a shape crossing the enclosing layer (no settled output)".to_string()
        });
    }
    let d = i32::try_from(d).unwrap_or(i32::MAX / 4);
    let horiz = |r: &Rect| r.y0 == r.y1 && r.x1 > r.x0;
    let vert = |r: &Rect| r.x0 == r.x1 && r.y1 > r.y0;
    // facing parallel edges with a shared run: the rectangle between them over the run, widened in `hi` by at
    // most d at an end where one edge goes on past the run
    let span = |a0: i32, a1: i32, b0: i32, b1: i32| -> Option<(i32, i32, i32, i32)> {
        let (lo, hi) = (a0.max(b0), a1.min(b1));
        if hi <= lo {
            return None;
        }
        let ext_lo = if a0.min(b0) < lo { a0.min(b0).max(lo - d) } else { lo };
        let ext_hi = if a1.max(b1) > hi { a1.max(b1).min(hi + d) } else { hi };
        Some((lo, hi, ext_lo, ext_hi))
    };
    if horiz(&ra) && horiz(&rb) {
        if let Some((lo, hi, el, eh)) = span(ra.x0, ra.x1, rb.x0, rb.x1) {
            let (y0, y1) = (ra.y0.min(rb.y0), ra.y0.max(rb.y0));
            let (el, eh) = if opposite { (lo, hi) } else { (el, eh) };
            return Ok(Region { lo: Some(Rect { x0: lo, y0, x1: hi, y1 }), hi: Rect { x0: el, y0, x1: eh, y1 } });
        }
    }
    if vert(&ra) && vert(&rb) {
        if let Some((lo, hi, el, eh)) = span(ra.y0, ra.y1, rb.y0, rb.y1) {
            let (x0, x1) = (ra.x0.min(rb.x0), ra.x0.max(rb.x0));
            let (el, eh) = if opposite { (lo, hi) } else { (el, eh) };
            return Ok(Region { lo: Some(Rect { x0, y0: lo, x1, y1: hi }), hi: Rect { x0, y0: el, x1, y1: eh } });
        }
    }
    // a corner-to-corner pair: within the two edges' box, near the two closest ends
    let ends = |s: [i32; 4]| [(s[0], s[1]), (s[2], s[3])];
    let mut best = (i64::MAX, (0, 0), (0, 0));
    for p in ends(a) {
        for q in ends(b) {
            let dd = (i64::from(p.0) - i64::from(q.0)).pow(2) + (i64::from(p.1) - i64::from(q.1)).pow(2);
            if dd < best.0 {
                best = (dd, p, q);
            }
        }
    }
    let (p, q) = (best.1, best.2);
    let near = Rect { x0: p.0.min(q.0) - d, y0: p.1.min(q.1) - d, x1: p.0.max(q.0) + d, y1: p.1.max(q.1) + d };
    let both = Rect { x0: ra.x0.min(rb.x0), y0: ra.y0.min(rb.y0), x1: ra.x1.max(rb.x1), y1: ra.y1.max(rb.y1) };
    let hi = Rect { x0: both.x0.max(near.x0), y0: both.y0.max(near.y0), x1: both.x1.min(near.x1), y1: both.y1.min(near.y1) };
    Ok(Region { lo: None, hi })
}

/// Edges of `ea` lying on an edge of `eb` that faces it (two shapes abutting, each outside the other) over a run
/// of positive length, as distance-0 pairs. `ABUT < 90` takes these in: abutting edges meet at an angle of 0.
pub(crate) fn abutting(ea: &[Edge], eb: &[Edge]) -> Vec<Marker> {
    let line = |e: &Edge| if e.axis() == Axis::Horizontal { (0, e.a.1) } else { (1, e.a.0) };
    let span = |e: &Edge| if e.axis() == Axis::Horizontal { (e.a.0.min(e.b.0), e.a.0.max(e.b.0)) } else { (e.a.1.min(e.b.1), e.a.1.max(e.b.1)) };
    let mut by_line: HashMap<(u8, i32), Vec<&Edge>> = HashMap::new();
    for e in eb {
        by_line.entry(line(e)).or_default().push(e);
    }
    let mut out = Vec::new();
    for a in ea {
        let (oa, (a0, a1)) = (crate::drc::outward_edge(a), span(a));
        for b in by_line.get(&line(a)).map(Vec::as_slice).unwrap_or(&[]) {
            let ob = crate::drc::outward_edge(b);
            let facing = ob == (-oa.0, -oa.1);
            let (b0, b1) = span(b);
            let (lo, hi) = (a0.max(b0), a1.min(b1));
            if facing && hi > lo {
                let s = seg_of(a, lo, hi);
                out.push(Marker::Edges { a: s, b: s, value: 0 });
            }
        }
    }
    out
}

/// Regions whose boxes overlap or touch, grouped (a derived layer's polygons are merged, so regions that meet
/// form one polygon): indices per group, in first-seen order.
fn region_groups(rs: &[Region]) -> Vec<Vec<usize>> {
    let mut parent: Vec<usize> = (0..rs.len()).collect();
    fn find(p: &mut [usize], i: usize) -> usize {
        let mut r = i;
        while p[r] != r {
            r = p[r];
        }
        p[i] = r;
        r
    }
    for i in 0..rs.len() {
        for j in i + 1..rs.len() {
            let (a, b) = (rs[i].hi, rs[j].hi);
            if a.x0 <= b.x1 && b.x0 <= a.x1 && a.y0 <= b.y1 && b.y0 <= a.y1 {
                let (x, y) = (find(&mut parent, i), find(&mut parent, j));
                parent[x] = y;
            }
        }
    }
    let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for i in 0..rs.len() {
        let r = find(&mut parent, i);
        groups.entry(r).or_default().push(i);
    }
    let mut v: Vec<Vec<usize>> = groups.into_values().collect();
    v.sort_by_key(|g| g[0]);
    v
}

/// A selection (INTERACT, INSIDE, OUTSIDE and their NOT forms) of regions, run only where every reading of
/// every region gives the same answer: per region, `decide(lo, hi)` is Some(answer) when settled. Regions that
/// meet are one polygon: when all are exact the polygons are the pieces of their union, each decided exactly;
/// otherwise the regions of one group must all give the same answer.
fn select_regions(rs: &[Region], decide: impl Fn(Option<&[Rect]>, &[Rect]) -> Option<bool>) -> Result<Vec<Region>, String> {
    let unsettled = || "form not run: a REGION shape not settled by any public source decides this selection".to_string();
    let mut out = Vec::new();
    for g in region_groups(rs) {
        if g.iter().all(|&i| rs[i].exact()) {
            let tiles: Vec<Rect> = g.iter().map(|&i| rs[i].hi).collect();
            let m = Merged::from_tiles(&tiles);
            for c in components(&m) {
                let ts: Vec<Rect> = c.iter().map(|&i| m.tiles[i]).collect();
                if decide(Some(&ts), &ts).ok_or_else(unsettled)? {
                    out.extend(ts.iter().map(|&t| Region { lo: Some(t), hi: t }));
                }
            }
            continue;
        }
        let mut answer = None;
        for &i in &g {
            let lo: Option<Vec<Rect>> = rs[i].lo.map(|r| vec![r]);
            let a = decide(lo.as_deref(), &[rs[i].hi]).ok_or_else(unsettled)?;
            if answer.is_some_and(|x| x != a) {
                return Err(unsettled());
            }
            answer = Some(a);
        }
        if answer == Some(true) {
            out.extend(g.iter().map(|&i| rs[i]));
        }
    }
    Ok(out)
}

/// One rule's outcome.
#[derive(Debug, Clone)]
pub struct RuleRun {
    pub name: String,
    /// `None` when it ran; the reason when it did not.
    pub not_run: Option<String>,
    pub markers: Vec<Marker>,
}

/// Declared layer name -> the drawn (layer, datatype) pairs it reads; `None` datatype = any.
/// Drawn polygons by (layer, datatype).
pub type Drawn = BTreeMap<(i16, i16), Vec<Vec<(i32, i32)>>>;

pub type LayerSources = HashMap<String, Vec<(i16, Option<i16>)>>;

/// Text labels of the top cell by (layer, texttype): position and string. Only the top cell's own labels: the
/// decks set TEXT DEPTH PRIMARY, and labels in placed cells are not read.
pub type Texts = BTreeMap<(i16, i16), Vec<(i32, i32, String)>>;

/// Brings a layout to the grid the deck works on (`PRECISION n`, steps per user unit): a deck measures and grows by
/// less than one step of a coarse layout (an edge by 0.0004 um on a 0.001 um grid), and rounding that to the
/// layout's steps loses it. Everything in the library is multiplied; the factor is returned, 1 when the layout is
/// as fine already or the deck does not say. `Err` when the statements disagree or a coordinate would not fit.
pub fn to_deck_grid(stmts: &[Stmt], lib: &mut crate::layout::gds::Library) -> Result<i32, String> {
    use crate::layout::gds::Element as E;
    let mut want: BTreeSet<i64> = BTreeSet::new();
    for s in stmts {
        let Stmt::Plain { toks, .. } = s else { continue };
        match &toks[..] {
            [Tok::Word(w), Tok::Num(n)] if w.eq_ignore_ascii_case("PRECISION") && *n >= 1.0 && n.fract() == 0.0 => {
                want.insert(*n as i64);
            }
            [Tok::Word(w), ..] if w.eq_ignore_ascii_case("PRECISION") => return Err("PRECISION form not read".into()),
            _ => {}
        }
    }
    let have = (1e-6 / lib.db_unit).round() as i64;
    let n = match want.len() {
        0 => return Ok(1),
        1 => *want.first().expect("one value is in the set"),
        _ => return Err(format!("the deck gives more than one PRECISION: {want:?}")),
    };
    if have < 1 || ((1e-6 / lib.db_unit) - have as f64).abs() > 1e-6 * have as f64 {
        return Err(format!("the layout has {} steps per micron, not a whole number", 1e-6 / lib.db_unit));
    }
    // the smallest grid both lie on
    let gcd = |mut a: i64, mut b: i64| {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    let k = i32::try_from(n / gcd(n, have)).map_err(|_| format!("PRECISION {n} is too fine"))?;
    if k == 1 {
        return Ok(1);
    }
    let mut fits = true;
    let mut up = |v: &mut i32| match v.checked_mul(k) {
        Some(x) => *v = x,
        None => fits = false,
    };
    for e in lib.cells.iter_mut().flat_map(|c| &mut c.elements) {
        match e {
            E::Boundary { pts, .. } | E::Box { pts, .. } | E::Aref { pts, .. } => {
                for p in pts {
                    up(&mut p.0);
                    up(&mut p.1);
                }
            }
            E::Path { width, pts, .. } => {
                up(width);
                for p in pts {
                    up(&mut p.0);
                    up(&mut p.1);
                }
            }
            E::Sref { x, y, .. } | E::Text { x, y, .. } => {
                up(x);
                up(y);
            }
        }
    }
    if !fits {
        return Err(format!("the layout does not fit in 32 bits on the deck's grid of {n} steps per micron"));
    }
    lib.db_unit /= f64::from(k);
    lib.user_unit /= f64::from(k);
    Ok(k)
}

/// The top cell's own text labels.
pub fn texts_of(elements: &[crate::layout::gds::Element]) -> Texts {
    use crate::layout::gds::Element;
    let mut t: Texts = BTreeMap::new();
    for e in elements {
        if let Element::Text { layer, texttype, x, y, string } = e {
            t.entry((*layer, *texttype)).or_default().push((*x, *y, string.clone()));
        }
    }
    t
}

/// One source of a `LAYER name source...` statement: a layer number, or the name of another declared layer.
#[derive(Clone, Debug)]
enum LayerRef {
    Num(i64),
    Name(String),
}

/// The `LAYER name source...` statements in deck order, and those with a source that is neither a number nor a
/// name (a range): reading such a layer without it would leave shapes out, so it is not read at all.
fn layer_statements(stmts: &[Stmt]) -> (Vec<(String, Vec<LayerRef>)>, Vec<String>) {
    let (mut names, mut problems) = (Vec::new(), Vec::new());
    for st in stmts {
        let Stmt::Plain { toks, at } = st else { continue };
        let (Some(Tok::Word(h)), Some(Tok::Word(name))) = (toks.first(), toks.get(1)) else { continue };
        if !h.eq_ignore_ascii_case("LAYER") || name.eq_ignore_ascii_case("MAP") {
            continue;
        }
        let src: Option<Vec<LayerRef>> = toks[2..]
            .iter()
            .map(|t| match t {
                Tok::Num(x) => Some(LayerRef::Num(*x as i64)),
                Tok::Word(w) => Some(LayerRef::Name(w.clone())),
                _ => None,
            })
            .collect();
        match src {
            Some(v) if !v.is_empty() => names.push((name.clone(), v)),
            _ => problems.push(format!("{}:{} LAYER {name}: a source that is neither a number nor a layer name; the layer is not read", at.0, at.1)),
        }
    }
    (names, problems)
}

/// The layer numbers behind each declared name, names among the sources followed to theirs. A source that is not
/// declared, or a layer that reaches itself, leaves the whole layer out and is named: never a part of it.
fn layer_numbers(names: &[(String, Vec<LayerRef>)], problems: &mut Vec<String>) -> HashMap<String, Vec<i64>> {
    fn of(n: &str, all: &HashMap<&str, &Vec<LayerRef>>, depth: usize) -> Result<Vec<i64>, String> {
        let src = all.get(n).ok_or_else(|| format!("{n} is not a declared layer"))?;
        if depth > all.len() {
            return Err(format!("{n} reaches itself"));
        }
        let mut v = Vec::new();
        for r in src.iter() {
            match r {
                LayerRef::Num(x) => v.push(*x),
                LayerRef::Name(m) => v.extend(of(m, all, depth + 1)?),
            }
        }
        Ok(v)
    }
    let all: HashMap<&str, &Vec<LayerRef>> = names.iter().map(|(n, v)| (n.as_str(), v)).collect();
    let mut out = HashMap::new();
    for (name, _) in names {
        match of(name, &all, 0) {
            Ok(v) => {
                out.insert(name.clone(), v);
            }
            Err(e) => problems.push(format!("LAYER {name}: {e}; the layer is not read")),
        }
    }
    out
}

/// Stage 1: declared layer name -> the drawn (layer, datatype) pairs it reads; `None` datatype = any.
pub fn layer_map(stmts: &[Stmt]) -> (LayerSources, Vec<String>) {
    let mut maps: HashMap<i64, Vec<(i16, Option<i16>)>> = HashMap::new();
    let (names, mut problems) = layer_statements(stmts);
    for st in stmts {
        let Stmt::Plain { toks, at } = st else { continue };
        let w = |i: usize| if let Some(Tok::Word(w)) = toks.get(i) { Some(w.as_str()) } else { None };
        let n = |i: usize| if let Some(Tok::Num(v)) = toks.get(i) { Some(*v as i64) } else { None };
        if !w(0).is_some_and(|h| h.eq_ignore_ascii_case("LAYER")) {
            continue;
        }
        if w(1).is_some_and(|m| m.eq_ignore_ascii_case("MAP")) {
            // LAYER MAP g DATATYPE [==] d n
            let ok = (|| {
                let g = n(2)?;
                if !w(3)?.eq_ignore_ascii_case("DATATYPE") {
                    return None;
                }
                let (d, k) = match toks.get(4)? {
                    Tok::Sym(e) if e == "==" => (n(5)?, 6),
                    Tok::Num(v) => (*v as i64, 5),
                    _ => return None,
                };
                let t = n(k)?;
                Some((g, d, t))
            })();
            match ok {
                Some((g, d, t)) => maps.entry(t).or_default().push((g as i16, Some(d as i16))),
                None => {
                    // TEXTTYPE maps and ranges carry no polygons of this milestone
                    if !toks.iter().any(|t| matches!(t, Tok::Word(x) if x.eq_ignore_ascii_case("TEXTTYPE"))) {
                        problems.push(format!("{}:{} LAYER MAP form not read", at.0, at.1));
                    }
                }
            }
        }
    }
    let mut out = HashMap::new();
    for (name, v) in layer_numbers(&names, &mut problems) {
        let mut src = Vec::new();
        for n in v {
            match maps.get(&n) {
                Some(m) => src.extend(m.iter().copied()),
                None => src.push((n as i16, None)),
            }
        }
        out.insert(name, src);
    }
    (out, problems)
}

/// The text layers: `LAYER MAP g TEXTTYPE [==] t n` and `LAYER name n`, name -> (layer, texttype) sources.
pub fn text_map(stmts: &[Stmt]) -> HashMap<String, Vec<(i16, i16)>> {
    let mut maps: HashMap<i64, Vec<(i16, i16)>> = HashMap::new();
    for st in stmts {
        let Stmt::Plain { toks, .. } = st else { continue };
        let w = |i: usize| if let Some(Tok::Word(w)) = toks.get(i) { Some(w.to_ascii_uppercase()) } else { None };
        let n = |i: usize| if let Some(Tok::Num(v)) = toks.get(i) { Some(*v as i64) } else { None };
        if w(0).as_deref() != Some("LAYER") {
            continue;
        }
        if w(1).as_deref() == Some("MAP") {
            let eq = usize::from(matches!(toks.get(4), Some(Tok::Sym(e)) if e == "=="));
            if let (Some(g), Some("TEXTTYPE"), Some(t), Some(k)) = (n(2), w(3).as_deref(), n(4 + eq), n(5 + eq)) {
                maps.entry(k).or_default().push((g as i16, t as i16));
            }
        }
    }
    // what cannot be read is reported by `layer_map`, which reads the same statements
    layer_numbers(&layer_statements(stmts).0, &mut Vec::new())
        .into_iter()
        .filter_map(|(name, v)| {
            let src: Vec<(i16, i16)> = v.iter().filter_map(|k| maps.get(k)).flatten().copied().collect();
            (!src.is_empty()).then_some((name, src))
        })
        .collect()
}

/// A text pattern of the decks: `?` stands for any run of characters (none included); the rest matches as
/// written.
fn text_matches(pat: &str, s: &str) -> bool {
    let parts: Vec<&str> = pat.split('?').collect();
    if parts.len() == 1 {
        return pat == s;
    }
    let mut rest = s;
    for (i, p) in parts.iter().enumerate() {
        if i == 0 {
            match rest.strip_prefix(p) {
                Some(r) => rest = r,
                None => return false,
            }
        } else if i == parts.len() - 1 {
            return rest.ends_with(p);
        } else {
            match rest.find(p) {
                Some(k) => rest = &rest[k + p.len()..],
                None => return false,
            }
        }
    }
    true
}

/// `name = expression`: the name and the tokens of the right side.
pub(crate) fn assignment(toks: &[Tok]) -> Option<(&String, &[Tok])> {
    match (toks.first(), toks.get(1)) {
        (Some(Tok::Word(n)), Some(Tok::Sym(e))) if e == "=" => Some((n, &toks[2..])),
        _ => None,
    }
}

/// Stage 2: every `name = expression` at deck level, as tokens of the right side. Definitions inside a rule
/// body are not here: they are local to their rule ([`eval_rule`]).
pub fn definitions(stmts: &[Stmt]) -> HashMap<String, Vec<Tok>> {
    let mut d = HashMap::new();
    for st in stmts {
        if let Stmt::Plain { toks, .. } = st {
            if let Some((n, rhs)) = assignment(toks) {
                d.insert(n.clone(), rhs.to_vec());
            }
        }
    }
    d
}

/// The items of a form that does not run, each word that is a layer's name in other capitals (`Rx` for `RX`) read
/// as that layer: names do not differ by case alone. Only a form refused as written is read so, so a keyword that
/// is also some layer's name in other capitals stays the keyword. `None`: no such word, or one that fits two names.
pub(crate) fn respelt(its: &[Item], layers: &std::collections::HashSet<String>) -> Option<Vec<Item>> {
    let mut out: Vec<Item> = Vec::new();
    let mut any = false;
    for it in its {
        // a layer whose name starts with a digit is written in quotes
        if let Item::Str(n) = it {
            if layers.contains(n) {
                any = true;
                out.push(Item::Layer(n.clone()));
                continue;
            }
        }
        let Item::Words(ws) = it else {
            out.push(it.clone());
            continue;
        };
        let mut phrase: Vec<String> = Vec::new();
        for w in ws {
            let mut fits = layers.iter().filter(|l| l.eq_ignore_ascii_case(w));
            match (fits.next(), fits.next()) {
                (Some(l), None) => {
                    any = true;
                    if !phrase.is_empty() {
                        out.push(Item::Words(std::mem::take(&mut phrase)));
                    }
                    out.push(Item::Layer(l.clone()));
                }
                (Some(_), Some(_)) => return None,
                _ => phrase.push(w.clone()),
            }
        }
        if !phrase.is_empty() {
            out.push(Item::Words(phrase));
        }
    }
    any.then_some(out)
}

/// A reading of HOLES for a hole holding an island of the layer, which no public source settles: whether the output
/// is the filled hole or the hole less its island. INNER keeps such a hole (it leaves out only one holding another
/// hole): decks define a device as the INNER hole of a ring with the device's middle, of the ring's layer, in it,
/// and left out, none of them could ever be found. [`devices_measured`] runs every reading and keeps what they agree on; a rule
/// check runs none.
#[derive(Clone, Copy, Debug, PartialEq)]
struct HoleReading {
    less_island: bool,
}

/// The evaluation state: drawn polygons, definitions, values computed so far, units.
pub(crate) struct Ctx<'a> {
    /// How a hole holding an island is read; `None`: the form does not run.
    holes: Option<HoleReading>,
    /// Such a hole was met.
    holes_met: bool,
    pub sy: &'a Symbols,
    pub defs: &'a HashMap<String, Vec<Tok>>,
    pub map: &'a LayerSources,
    /// drawn polygons by (layer, datatype)
    pub drawn: &'a Drawn,
    /// the top cell's text labels, and the text layers of the deck (LAYER MAP ... TEXTTYPE): name -> sources
    pub texts: &'a Texts,
    pub text_map: &'a HashMap<String, Vec<(i16, i16)>>,
    pub vars: &'a HashMap<String, f64>,
    /// database units per micron
    pub per_um: f64,
    /// the deck's PRECISION (its own units per micron), when stated
    pub precision: Option<f64>,
    /// the layers and nets made once for all threads, and which thread this is
    store: &'a Store,
    me: usize,
    /// the deck-level layers being derived on this thread, and those of this rule that are not for the others: read
    /// on the way to themselves, or made while their maker waited for us
    memo: HashMap<String, Result<Value, String>>,
    /// seconds spent so far in layers read by the layer being derived, and the layers that took a second or more
    /// by themselves since the last rule ended
    pub inner: f64,
    pub slow: Vec<(String, f64)>,
    /// the definitions of the rule being evaluated, and their values (cleared per rule)
    pub locals: HashMap<String, Vec<Tok>>,
    pub local_memo: HashMap<String, Result<Value, String>>,
    /// parenthesised expressions computed under the local names in force, by connectivity seen and text
    pub group_memo: HashMap<(usize, String), Result<Value, String>>,
    /// device extraction: a layer of the connectivity that does not evaluate is left out and listed here, where a
    /// rule check would not run. Leaving one out can only part a net, never join two.
    pub lenient: Option<Vec<String>>,
    /// device extraction: `SCONNECT upper lower [BY contact]`, and the shapes of a lower layer found on two nets
    pub soft: Vec<(String, String, Option<String>)>,
    pub soft_conflicts: Vec<String>,
    /// CONNECT statements in deck order (their words), and how many of them the current evaluation sees:
    /// (an empty entry is a DISCONNECT); with DRC INCREMENTAL CONNECT YES those before the statement evaluated, otherwise all
    pub connects: Vec<Vec<String>>,
    pub conn: usize,
    /// `ATTACH textlayer layer`: a label of the text layer on a polygon of the layer names its net
    attach: Vec<(String, String)>,
    /// the variables that list names: `VARIABLE V "a" "b"`
    name_lists: &'a HashMap<String, Vec<String>>,
    /// the labels of each net, by connectivity seen
    net_labels: HashMap<usize, Arc<BTreeMap<usize, BTreeSet<String>>>>,
    /// per deck-level definition, the CONNECTs before it
    pub def_conn: HashMap<String, usize>,
    /// values carried by the ACCUMULATE outputs this rule has read
    pub acc: HashMap<String, Accumulated>,
    /// the values an ACCUMULATE statement just produced, kept under the name it is assigned to
    pub last_acc: Option<Accumulated>,
    /// the values of DFM PROPERTY NET statements, by connectivity seen, name and property
    net_values: HashMap<(usize, String, String), Arc<NetValues>>,
}

/// Connectivity from a prefix of the CONNECT statements: per layer, its polygons and each polygon's net.
pub(crate) struct Nets {
    /// layer name -> (layer, its polygons' tiles, the net of each polygon)
    layers: HashMap<String, NetLayer>,
    /// a layer holding angled shapes -> its exact polygons and the net of each
    angled: HashMap<String, (Arc<Vec<Polygon>>, Vec<usize>)>,
    /// the lower layers of a soft connection with a shape reached by two nets, or not looked at: no net is right for it
    torn: BTreeSet<String>,
}

/// How the error for a definition met again while it is being evaluated ends, after the name.
const READS_ITSELF: &str = " reads itself";

/// The values a DFM PROPERTY NET statement gives the nets: those of the first entry holding the net, else `last`.
struct NetValues {
    listed: BTreeSet<String>,
    by_net: Vec<(BTreeSet<usize>, f64)>,
    last: f64,
}

impl Nets {
    /// The net of the polygon of `name` with the edge `s`: the one at the point one unit inside from its middle.
    fn beside(&self, form: &str, name: &str, s: [i32; 4]) -> Result<usize, String> {
        let (m, _, net, of) = self.layers.get(name).ok_or_else(|| self.absent(form, name))?;
        if s[0] == s[2] && s[1] == s[3] {
            return Err(format!("form not run: {form} CONNECTED on a corner point-touch"));
        }
        let e = Edge { a: (s[0], s[1]), b: (s[2], s[3]) };
        let (ox, oy) = crate::drc::outward_edge(&e);
        let (mx, my) = ((s[0] + s[2]) / 2 - ox as i32, (s[1] + s[3]) / 2 - oy as i32);
        let j = m
            .idx
            .overlaps(&Rect { x0: mx, y0: my, x1: mx + 1, y1: my + 1 })
            .into_iter()
            .find(|&j| {
                let t = m.tiles[j as usize];
                t.x0 <= mx && mx < t.x1 && t.y0 <= my && my < t.y1
            })
            .ok_or_else(|| format!("form not run: {form} with an edge not found on its layer"))?;
        Ok(net[of[j as usize]])
    }

    /// Why a layer has no tiles in the connectivity: it holds angled shapes, or no CONNECT names it.
    fn absent(&self, form: &str, name: &str) -> String {
        if self.angled.contains_key(name) {
            format!("form not run: {form} with {name} holding angled shapes in the connectivity")
        } else {
            format!("form not run: {form} with {name} not in the connectivity")
        }
    }
}

/// The nets of a layer selecting whole polygons of a connected layer: as tiles, or as exact polygons (angled
/// shapes on either side) with the net of each.
enum SelNet {
    Tiles(NetLayer),
    Exact(Arc<Vec<Polygon>>, Vec<usize>),
}

impl SelNet {
    /// The polygons on the nets asked for.
    fn kept(&self, want: impl Fn(usize) -> bool) -> Value {
        match self {
            SelNet::Tiles((_, ts, net, _)) => {
                let kept: Vec<Rect> = ts.iter().zip(net).filter(|(_, n)| want(**n)).flat_map(|(t, _)| t.iter().copied()).collect();
                Value::Poly(Arc::new(Merged::from_tiles(&kept)))
            }
            SelNet::Exact(ps, net) => angled_value(ps.iter().zip(net).filter(|(_, n)| want(**n)).map(|(p, _)| p.clone()).collect()),
        }
    }
}

/// The layers a `CONNECT a b c...` without BY joins: the first with each of the others (decks list a contact and every
/// kind of diffusion it lands on), and each with the next.
fn connected_pairs(c: &[String]) -> Vec<(&String, &String)> {
    let first = c.iter().skip(2).map(|b| (&c[0], b));
    c.windows(2).map(|w| (&w[0], &w[1])).chain(first).collect()
}

/// The pairs (piece of `a`, piece of `b`) sharing area, where `a` or `b` holds angled shapes (exact). A piece is
/// the polygons of one connected part of a layer. `side`: or sharing a length of side.
fn angled_overlaps(a: &[Vec<Polygon>], b: &[Vec<Polygon>], side: bool) -> Result<Vec<(usize, usize)>, String> {
    let bx = |ps: &[Polygon]| ps.iter().map(hull_box).reduce(|u, v| Rect { x0: u.x0.min(v.x0), y0: u.y0.min(v.y0), x1: u.x1.max(v.x1), y1: u.y1.max(v.y1) });
    let bb: Vec<Option<Rect>> = b.iter().map(|q| bx(q)).collect();
    let mut out = Vec::new();
    for (i, p) in a.iter().enumerate() {
        let Some(pb) = bx(p) else { continue };
        for (j, q) in b.iter().enumerate() {
            let Some(qb) = bb[j] else { continue };
            let boxes_overlap = pb.x0.max(qb.x0) < pb.x1.min(qb.x1) && pb.y0.max(qb.y0) < pb.y1.min(qb.y1);
            if (boxes_overlap && !ba::boolean_polygons(p, q, Op::And).map_err(refused)?.is_empty())
                || (side && boxes_meet(&pb, &qb) && p.iter().any(|x| contact_angled(x, q).0))
            {
                out.push((i, j));
            }
        }
    }
    Ok(out)
}

/// Per gate polygon (its bounding box) the value of its net, as `ACCUMULATE` leaves it beside its layer.
pub(crate) type Accumulated = Arc<Vec<(Rect, f64)>>;

/// One layer in the connectivity: the layer, its polygons' tiles, the net of each polygon, the polygon of each
/// tile of the layer.
type NetLayer = (Arc<Merged>, Vec<Vec<Rect>>, Vec<usize>, Vec<usize>);

/// The deck's variables that are numbers: written as one, or as arithmetic on numbers and variables above it
/// (`VARIABLE S (1/10 * 25)`). One that is anything else has no value, and a rule that uses it is not run.
pub(crate) fn variables(stmts: &[Stmt], sy: &crate::deck::Symbols) -> HashMap<String, f64> {
    let mut vars: HashMap<String, f64> = HashMap::new();
    for st in stmts {
        let Stmt::Plain { toks, .. } = st else { continue };
        let [Tok::Word(h), Tok::Word(n), value @ ..] = &toks[..] else { continue };
        if !h.eq_ignore_ascii_case("VARIABLE") {
            continue;
        }
        let num = |i: &Item| match i {
            Item::Num(v) => Some(*v),
            Item::Var(n) => vars.get(n).copied(),
            _ => None,
        };
        let v = match &items(value, sy)[..] {
            [Item::Group(g)] => constant(g, &num),
            [one] => num(one),
            many => constant(many, &num),
        };
        if let Some(v) = v {
            vars.insert(n.clone(), v);
        }
    }
    vars
}

/// The value of a group holding only numbers, + - * / (products first) and FLOOR, CEIL, SQRT of such a group, to a
/// part in 1e9.
pub(crate) fn constant(g: &[Item], num: &dyn Fn(&Item) -> Option<f64>) -> Option<f64> {
    if g.windows(2).any(|w| matches!(w, [Item::Words(_), Item::Group(_)])) {
        let mut flat: Vec<Item> = Vec::new();
        let mut it = g.iter().peekable();
        while let Some(i) = it.next() {
            let (Item::Words(w), Some(Item::Group(h))) = (i, it.peek()) else {
                flat.push(i.clone());
                continue;
            };
            let v = if let [one] = &h[..] { num(one)? } else { constant(h, num)? };
            flat.push(Item::Num(match w.iter().map(String::as_str).collect::<Vec<_>>()[..] {
                ["FLOOR"] => v.floor(),
                ["CEIL"] => v.ceil(),
                ["SQRT"] if v >= 0.0 => v.sqrt(),
                _ => return None,
            }));
            it.next();
        }
        return match flat[..] {
            [Item::Num(v)] => Some((v * 1e9).round() / 1e9),
            _ => constant(&flat, num),
        };
    }
    let mut v: Vec<f64> = Vec::new();
    let mut ops: Vec<&str> = Vec::new();
    for (k, it) in g.iter().enumerate() {
        if k % 2 == 0 {
            v.push(match it {
                Item::Group(h) => constant(h, num)?,
                _ => num(it)?,
            });
        } else {
            match it {
                Item::Sym(o) if ["+", "-", "*", "/"].contains(&o.as_str()) => ops.push(o.as_str()),
                _ => return None,
            }
        }
    }
    if v.len() != ops.len() + 1 || ops.is_empty() {
        return None;
    }
    // products first, then sums, left to right
    let (mut terms, mut signs) = (vec![v[0]], Vec::new());
    for (o, x) in ops.iter().zip(&v[1..]) {
        match *o {
            "*" => *terms.last_mut()? *= x,
            "/" if *x != 0.0 => *terms.last_mut()? /= x,
            "/" => return None,
            s => {
                signs.push(s);
                terms.push(*x);
            }
        }
    }
    let mut r = terms[0];
    for (s, t) in signs.iter().zip(&terms[1..]) {
        r = if *s == "+" { r + t } else { r - t };
    }
    Some((r * 1e9).round() / 1e9)
}

impl<'a> Ctx<'a> {
    fn um(&self, v: f64) -> i64 {
        (v * self.per_um).round() as i64
    }

    /// [`constant`] with this deck's variables.
    fn constant(&self, g: &[Item]) -> Option<f64> {
        constant(g, &|i| self.num(i))
    }

    fn num(&self, it: &Item) -> Option<f64> {
        match it {
            Item::Num(v) => Some(*v),
            Item::Var(n) => self.vars.get(n).copied(),
            _ => None,
        }
    }

    /// A named layer: local to the rule being evaluated, drawn, or derived at deck level (evaluated once).
    fn layer(&mut self, name: &str) -> Result<Value, String> {
        if let Some(toks) = self.locals.get(name).cloned() {
            if let Some(v) = self.local_memo.get(name) {
                return v.clone();
            }
            self.local_memo.insert(name.to_string(), Err(format!("{name}{READS_ITSELF}")));
            let its = items(&toks, self.sy);
            self.last_acc = None;
            let v = self.expr(&its);
            if let Some(a) = self.last_acc.take() {
                self.acc.insert(name.to_string(), a);
            }
            self.local_memo.insert(name.to_string(), v.clone());
            return v;
        }
        // a deck-level layer is the same for every rule: it never sees a rule's local names, and it sees the
        // connectivity at its own place in the deck
        let locals = std::mem::take(&mut self.locals);
        let groups = std::mem::take(&mut self.group_memo);
        let conn = self.conn;
        if let Some(&c) = self.def_conn.get(name) {
            self.conn = c;
        }
        let v = self.deck_layer(name);
        self.locals = locals;
        self.group_memo = groups;
        self.conn = conn;
        v
    }

    /// `NET AREA RATIO`: see the form's comment in `expr`.
    fn net_area_ratio(&mut self, its: &[Item], form: &str) -> Result<Value, String> {
        // `a OVER b` between two operands is `a b`
        if let [head, a, Item::Words(w), b, rest @ ..] = its {
            if w[..] == ["OVER"] {
                let v: Vec<Item> = [head, a, b].into_iter().cloned().chain(rest.iter().cloned()).collect();
                return self.net_area_ratio(&v, form);
            }
        }
        // `a b == 0`: a's polygons on the nets that hold none of b (an interpretation, from decks that find a floating
        // gate this way, layer after layer: a polygon has an area, so no other net has the ratio 0)
        if let [_, a, b, Item::Cmp(c), lim] = its {
            if c == "==" && self.num(lim) == Some(0.0) {
                let nets = self.nets()?;
                let held: BTreeSet<usize> = if self.is_empty(b) {
                    BTreeSet::new()
                } else {
                    match self.on_nets(b, &nets, form)? {
                        SelNet::Tiles((_, _, net, _)) | SelNet::Exact(_, net) => net.into_iter().collect(),
                    }
                };
                return Ok(self.on_nets(a, &nets, form)?.kept(|n| !held.contains(&n)));
            }
        }
        let mut layers: Vec<String> = Vec::new();
        // operands written as expressions, under a name of their own
        let mut made: Vec<(String, &[Item])> = Vec::new();
        let (mut cmp, mut lim, mut accumulate, mut prior, mut expr) = (None, None, false, None, None);
        let mut i = 0;
        while i < its.len() {
            match &its[i] {
                Item::Words(w) if w.iter().all(|x| ["NET", "AREA", "RATIO"].contains(&x.as_str())) => {}
                Item::Words(w) if w.len() == 1 && w[0] == "ACCUMULATE" => {
                    accumulate = true;
                    if let Some(Item::Layer(n)) = its.get(i + 1) {
                        prior = Some(n.clone());
                        i += 1;
                    }
                }
                Item::Layer(n) if cmp.is_none() => layers.push(n.clone()),
                Item::Group(g) if cmp.is_none() => {
                    let name = format!("({g:?})");
                    layers.push(name.clone());
                    made.push((name, g));
                }
                Item::Cmp(c) if cmp.is_none() => {
                    cmp = Some(c.clone());
                    lim = its.get(i + 1).and_then(|x| self.num(x));
                    i += 1;
                }
                Item::Bracket(b) => expr = Some(b.clone()),
                // the rest names a report and the layers written to it
                Item::Words(w) if w[0] == "RDB" && cmp.is_some() => break,
                _ => return Err(format!("form not run: {form}")),
            }
            i += 1;
        }
        let (Some(cmp), Some(lim)) = (cmp, lim) else { return Err(format!("form not run: {form}")) };
        if layers.len() < 2 || (expr.is_none() && layers.len() != 2) {
            return Err(format!("form not run: {form}"));
        }
        let gate = layers.last().expect("two layers or more").clone();
        let nets = self.nets()?;
        // a listed layer that selects whole polygons of a connected layer (`X NOT INTERACT Y`) keeps their nets
        let mut extra: HashMap<String, NetLayer> = HashMap::new();
        let mut extra_angled: HashMap<String, (Arc<Vec<Polygon>>, Vec<usize>)> = HashMap::new();
        for l in &layers {
            if let Some(x) = self.origin_in(l, &nets).filter(|x| nets.torn.contains(x)) {
                return Err(format!("form not run: {form} with a shape of {x} softly connected to two nets, or one not looked at"));
            }
            if !nets.layers.contains_key(l) && !nets.angled.contains_key(l) {
                let got = match made.iter().find(|m| m.0 == *l) {
                    Some((_, g)) => {
                        let v = self.expr(g)?;
                        let x = net_origin(g).and_then(|x| self.origin_in(&x, &nets));
                        let x = x.ok_or_else(|| format!("form not run: {form} of an expression whose nets are not known"))?;
                        let got = self.pieces_of(v, &x, &nets)?;
                        Some(got.ok_or_else(|| format!("form not run: {form} of an expression with a shape not on one net"))?)
                    }
                    None => match (self.selected_net_layer(l, &nets)?, self.origin_in(l, &nets)) {
                        (None, Some(x)) => {
                            let v = self.layer(l)?;
                            self.pieces_of(v, &x, &nets)?
                        }
                        (got, _) => got,
                    },
                };
                match got {
                    Some(SelNet::Tiles(x)) => {
                        extra.insert(l.clone(), x);
                    }
                    Some(SelNet::Exact(ps, net)) => {
                        extra_angled.insert(l.clone(), (ps, net));
                    }
                    None => {}
                }
            }
        }
        let nets = Arc::new(Nets {
            layers: nets.layers.iter().map(|(k, v)| (k.clone(), v.clone())).chain(extra).collect(),
            angled: nets.angled.iter().map(|(k, v)| (k.clone(), v.clone())).chain(extra_angled).collect(),
            torn: nets.torn.clone(),
        });
        let pu = self.per_um;
        // per net: area and perimeter per listed layer
        let mut stats: BTreeMap<usize, HashMap<String, (f64, f64)>> = BTreeMap::new();
        for l in &layers {
            // a listed layer no CONNECT names yet shares no net with the gate: it adds nothing
            // a layer with angled shapes: exact area; the perimeter is a sum of square roots, in floating point
            if let Some((ps, net)) = nets.angled.get(l) {
                for (j, p) in ps.iter().enumerate() {
                    let per: f64 = std::iter::once(&p.hull)
                        .chain(&p.holes)
                        .flat_map(|r| r.windows(2))
                        .map(|w| (f64::from(w[1].0 - w[0].0)).hypot(f64::from(w[1].1 - w[0].1)))
                        .sum();
                    let e = stats.entry(net[j]).or_default().entry(l.clone()).or_default();
                    e.0 += area2(p) as f64 / 2.0 / (pu * pu);
                    e.1 += per / pu;
                }
                continue;
            }
            let Some((_, ts, net, _)) = nets.layers.get(l) else {
                self.poly(&Item::Layer(l.clone()))?;
                continue;
            };
            for (j, t) in ts.iter().enumerate() {
                let m = Merged::from_tiles(t);
                let per: i64 = m.edges().iter().map(|e| e.len()).sum();
                let e = stats.entry(net[j]).or_default().entry(l.clone()).or_default();
                e.0 += t.iter().map(area).sum::<i64>() as f64 / (pu * pu);
                e.1 += per as f64 / pu;
            }
        }
        let (gbox, gnet): (Vec<Rect>, Vec<usize>) = match (nets.layers.get(&gate), nets.angled.get(&gate)) {
            (Some((_, gts, gnet, _)), _) => (gts.iter().map(|t| bbox_of(t).expect("a polygon has a tile")).collect(), gnet.clone()),
            (None, Some((ps, gnet))) => (ps.iter().map(hull_box).collect(), gnet.clone()),
            _ => return Err(nets.absent(form, &gate)),
        };
        let prior_vals: Option<Arc<Vec<(Rect, f64)>>> = match &prior {
            Some(p) => {
                // the prior output evaluates (and keeps its values) at its own place
                self.layer(p)?;
                Some(self.acc.get(p).cloned().ok_or_else(|| format!("form not run: {form} with {p} not an ACCUMULATE output"))?)
            }
            None => None,
        };
        // both looked up once per net: a search through every gate there made a whole-block deck quadratic
        let mut gates_of: HashMap<usize, Vec<usize>> = HashMap::new();
        for (j, n) in gnet.iter().enumerate() {
            gates_of.entry(*n).or_default().push(j);
        }
        let key = |r: &Rect| (r.x0, r.y0, r.x1, r.y1);
        let mut prior_at: HashMap<_, f64> = HashMap::new();
        for (r, x) in prior_vals.iter().flat_map(|pv| pv.iter()) {
            prior_at.entry(key(r)).or_insert(*x); // the first value given to a box
        }
        // in rising order, as `stats` is walked
        let mut kept_nets: Vec<usize> = Vec::new();
        let mut keep_vals: Vec<(Rect, f64)> = Vec::new();
        for (net, st) in &stats {
            let g = st.get(&gate).map_or(0.0, |x| x.0);
            if g <= 0.0 {
                continue;
            }
            let get = |f: &str, l: &str| -> Result<f64, String> {
                if !layers.iter().any(|x| x == l) {
                    return Err(format!("form not run: {form} reading {l}, not a listed layer"));
                }
                match f {
                    "AREA" => Ok(st.get(l).map_or(0.0, |x| x.0)),
                    "PERIMETER" => Ok(st.get(l).map_or(0.0, |x| x.1)),
                    _ => Err(format!("form not run: {form} reading {f}({l})")),
                }
            };
            let mut v = match &expr {
                Some(e) => match ratio_expr(e, &get) {
                    // over a limit of more than 0: such a net is not
                    Err(w) if w == ZERO_OVER_ZERO && cmp.starts_with('>') && lim > 0.0 && prior.is_none() && !accumulate => continue,
                    // a net with no shape of the layer given out: nothing to give
                    Err(_) if prior.is_none() && !accumulate && st.get(&layers[0]).is_none_or(|x| x.0 <= 0.0) => continue,
                    // x / 0 is under no limit (`AREA(a) / !!AREA(pad) < n` leaves out the nets with no pad)
                    Err(w) if w == OVER_ZERO && cmp.starts_with('<') && prior.is_none() && !accumulate => continue,
                    r => r.map_err(|w| format!("form not run: {form} ({w})"))?,
                },
                None => get("AREA", &layers[0])? / g,
            };
            let gates: &[usize] = gates_of.get(net).map_or(&[], |g| g);
            if prior_vals.is_some() {
                let mut seen: Vec<f64> = Vec::new();
                for &j in gates {
                    match prior_at.get(&key(&gbox[j])) {
                        Some(x) if !seen.iter().any(|y| (y - x).abs() < 1e-9) => seen.push(*x),
                        Some(_) => {}
                        None => return Err(format!("form not run: {form} with a gate the prior output did not see")),
                    }
                }
                if seen.len() > 1 {
                    return Err(format!(
                        "form not run: {form} with gates of different prior values on one net (how they combine is not settled)"
                    ));
                }
                v += seen.first().copied().unwrap_or(0.0);
            }
            if accumulate {
                keep_vals.extend(gates.iter().map(|&j| (gbox[j], v)));
            }
            // the value to a part in 1e9, so a limit met exactly (0.1 / 0.01 against 10) is met, not missed by
            // the last bit of a binary fraction
            let snapped = (v * 1e9).round() / 1e9;
            if compare_f(snapped, &cmp, lim) {
                // A net with none of the measured layer (the expression's first AREA or PERIMETER layer) that
                // passes on its prior alone: whether such a net is checked at this stage is not settled. A
                // value carrier (>= 0, its output unused) is exempt: it keeps values either way.
                let carrier = cmp == ">=" && lim == 0.0;
                let measured = expr.as_ref().and_then(|e| first_measured(e)).unwrap_or_else(|| layers[0].clone());
                let has = st.get(&measured).is_some_and(|x| x.0 > 0.0);
                if prior_vals.is_some() && !has && !carrier {
                    return Err(format!(
                        "form not run: {form} with a net holding no {measured} over the limit on its prior alone (whether such a net is checked at this stage is not settled)"
                    ));
                }
                kept_nets.push(*net);
            }
        }
        if accumulate {
            self.last_acc = Some(Arc::new(keep_vals));
        }
        if let Some((ps, fnet)) = nets.angled.get(&layers[0]) {
            let keep: Vec<Polygon> = ps.iter().enumerate().filter(|(j, _)| kept_nets.binary_search(&fnet[*j]).is_ok()).map(|(_, p)| p.clone()).collect();
            return Ok(angled_value(keep));
        }
        let Some((_, fts, fnet, _)) = nets.layers.get(&layers[0]) else {
            return Err(nets.absent(form, &layers[0]));
        };
        let keep: Vec<Rect> = fts.iter().enumerate().filter(|(j, _)| kept_nets.binary_search(&fnet[*j]).is_ok()).flat_map(|(_, t)| t.iter().copied()).collect();
        Ok(Value::Poly(Arc::new(Merged::from_tiles(&keep))))
    }

    /// A layer defined as whole polygons selected from a connected layer (`X INTERACT ...`, `X NOT INSIDE ...`
    /// and the other selections): each polygon keeps the net of the polygon of X it is. None when the layer is
    /// not such a selection.
    fn selected_net_layer(&mut self, name: &str, nets: &Nets) -> Result<Option<SelNet>, String> {
        let toks = match self.locals.get(name).or_else(|| self.defs.get(name)) {
            Some(t) => t.clone(),
            None => return Ok(None),
        };
        let word = |i: usize| if let Some(Tok::Word(w)) = toks.get(i) { Some(w.to_ascii_uppercase()) } else { None };
        let sel = ["INTERACT", "INSIDE", "OUTSIDE", "ENCLOSE", "TOUCH", "CUT", "WITH"];
        let op_ok = match (word(1), word(2)) {
            (Some(a), _) if sel.contains(&a.as_str()) => true,
            (Some(n), Some(b)) if n == "NOT" && sel.contains(&b.as_str()) => true,
            _ => false,
        };
        // NET AREA RATIO X ...: whole polygons of its first layer, X
        let nar = word(0).as_deref() == Some("NET") && word(1).as_deref() == Some("AREA") && word(2).as_deref() == Some("RATIO");
        // DFM PROPERTY X Y NODAL ...: whole polygons of X
        let nodal = word(0).as_deref() == Some("DFM") && word(1).as_deref() == Some("PROPERTY") && word(4).as_deref() == Some("NODAL");
        let first = if nar { 3 } else if nodal { 2 } else { 0 };
        let Some(x) = (if let Some(Tok::Word(w)) = toks.get(first) { Some(w.clone()) } else { None }) else { return Ok(None) };
        if !op_ok && !nar && !nodal {
            return Ok(None);
        }
        let v = self.layer(name)?;
        self.pieces_of(v, &x, nets)
    }

    /// A layer whose polygons each lie in one polygon of the connected layer `x`, with the nets they take from it.
    /// `None`: one lies in none, or over two nets.
    fn pieces_of(&mut self, v: Value, x: &str, nets: &Nets) -> Result<Option<SelNet>, String> {
        // angled shapes on either side: each polygon takes the one net of the pieces of X it shares area with
        if nets.angled.contains_key(x) || matches!(v, Value::Angled(_)) {
            let (xs, xnet): (Vec<Vec<Polygon>>, &[usize]) = match (nets.angled.get(x), nets.layers.get(x)) {
                (Some((ps, net)), _) => (ps.iter().map(|p| vec![p.clone()]).collect(), net),
                (None, Some((_, ts, net, _))) => (ts.iter().map(|t| ba::polygons_of_rects(t)).collect(), net),
                _ => return Ok(None),
            };
            let sel = as_polygons(v)?;
            let groups: Vec<Vec<Polygon>> = sel.iter().map(|p| vec![p.clone()]).collect();
            let mut seen: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); sel.len()];
            for (i, j) in angled_overlaps(&groups, &xs, false)? {
                seen[i].insert(xnet[j]);
            }
            if seen.iter().any(|n| n.len() != 1) {
                return Ok(None);
            }
            return Ok(Some(SelNet::Exact(sel, seen.iter().map(|n| *n.iter().next().expect("one net")).collect())));
        }
        let Some((xm, _, xnet, xof)) = nets.layers.get(x) else { return Ok(None) };
        let m = as_poly(v)?;
        let cs = components(&m);
        let mut of = vec![0usize; m.tiles.len()];
        let mut netv = Vec::new();
        for (j, c) in cs.iter().enumerate() {
            let mut seen: BTreeSet<usize> = BTreeSet::new();
            for &i in c {
                of[i] = j;
                let t = m.tiles[i];
                for k in xm.idx.overlaps(&t) {
                    let u = xm.tiles[k as usize];
                    if t.x0.max(u.x0) < t.x1.min(u.x1) && t.y0.max(u.y0) < t.y1.min(u.y1) {
                        seen.insert(xnet[xof[k as usize]]);
                    }
                }
            }
            if seen.len() != 1 {
                return Ok(None);
            }
            netv.push(*seen.iter().next().expect("one net"));
        }
        let tiles: Vec<Vec<Rect>> = cs.iter().map(|c| c.iter().map(|&i| m.tiles[i]).collect()).collect();
        Ok(Some(SelNet::Tiles((m, tiles, netv, of))))
    }

    /// The nets holding a shape of a layer: one in the connectivity, or taken from one that is by selecting or cutting
    /// its polygons (`GATE = PC AND RX`, `THICK = GATE INTERACT EG`, as deep as the deck goes). `None`: not known.
    fn nets_holding(&mut self, name: &str, nets: &Nets) -> Result<Option<BTreeSet<usize>>, String> {
        if let Some((_, _, net, _)) = nets.layers.get(name) {
            return Ok(Some(net.iter().copied().collect()));
        }
        if let Some((_, net)) = nets.angled.get(name) {
            return Ok(Some(net.iter().copied().collect()));
        }
        if self.is_empty(&Item::Layer(name.to_string())) {
            return Ok(Some(BTreeSet::new()));
        }
        let Some(x) = self.origin_in(name, nets) else { return Ok(None) };
        let v = self.layer(name)?;
        Ok(self.pieces_of(v, &x, nets)?.map(|got| match got {
            SelNet::Tiles((_, _, net, _)) => net.into_iter().collect(),
            SelNet::Exact(_, net) => net.into_iter().collect(),
        }))
    }

    /// The labels on each net (`ATTACH textlayer layer`: a label of the text layer on a polygon of the layer names its
    /// net), and the layers whose labels are not read: those holding angled shapes.
    fn labelled(&self, nets: &Nets) -> (BTreeMap<usize, BTreeSet<String>>, Vec<String>) {
        let mut named: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
        let mut unread = Vec::new();
        for (text, layer) in &self.attach {
            // a text layer given another name (A = B) is that layer
            let mut text = text;
            for _ in 0..16 {
                match self.defs.get(text).map(|t| t.as_slice()) {
                    Some([Tok::Word(b)]) => text = b,
                    _ => break,
                }
            }
            let Some(srcs) = self.text_map.get(text) else { continue };
            let mut labels = srcs.iter().flat_map(|k| self.texts.get(k).into_iter().flatten()).peekable();
            if labels.peek().is_some() && nets.angled.contains_key(layer) {
                unread.push(layer.clone());
            }
            let Some((m, _, net, of)) = nets.layers.get(layer) else { continue };
            for (x, y, t) in labels {
                let here = Rect { x0: x - 1, y0: y - 1, x1: x + 1, y1: y + 1 };
                for i in m.idx.overlaps(&here) {
                    let u = m.tiles[i as usize];
                    if u.x0 <= *x && *x <= u.x1 && u.y0 <= *y && *y <= u.y1 {
                        named.entry(net[of[i as usize]]).or_default().insert(t.trim().to_string());
                    }
                }
            }
        }
        (named, unread)
    }

    /// The polygons of a layer or expression, each with its net: a layer of the connectivity, or whole polygons of
    /// one selected or cut out of it.
    fn on_nets(&mut self, it: &Item, nets: &Nets, form: &str) -> Result<SelNet, String> {
        let unknown = || format!("form not run: {form} of a layer whose nets are not known");
        let origin = match it {
            Item::Layer(l) => self.origin_in(l, nets),
            Item::Group(g) => net_origin(g).and_then(|x| self.origin_in(&x, nets)),
            _ => None,
        };
        if let Some(l) = origin.filter(|l| nets.torn.contains(l)) {
            return Err(format!("form not run: {form} with a shape of {l} softly connected to two nets, or one not looked at"));
        }
        let from = match it {
            Item::Layer(l) => {
                if let Some(x) = nets.layers.get(l) {
                    return Ok(SelNet::Tiles(x.clone()));
                }
                if let Some((ps, net)) = nets.angled.get(l) {
                    return Ok(SelNet::Exact(ps.clone(), net.clone()));
                }
                if let Some(x) = self.selected_net_layer(l, nets)? {
                    return Ok(x);
                }
                self.origin_in(l, nets)
            }
            Item::Group(g) => net_origin(g).and_then(|x| self.origin_in(&x, nets)),
            _ => None,
        };
        let v = self.value(it)?;
        let none = match &v {
            Value::Poly(m) => m.tiles.is_empty(),
            Value::Angled(ps) => ps.is_empty(),
            _ => false,
        };
        if none {
            return Ok(SelNet::Tiles((Arc::new(Merged::from_tiles(&[])), Vec::new(), Vec::new(), Vec::new())));
        }
        let from = from.ok_or_else(unknown)?;
        self.pieces_of(v, &from, nets)?.ok_or_else(|| format!("form not run: {form} with a shape not on one net"))
    }

    /// `NET L name...`: the polygons of L on the nets that carry one of the names as a label, `?` standing for any run
    /// of characters; `NOT NET`: L's other polygons, those on nets with no label among them. Letter case is not
    /// looked at (an interpretation), so labels that differ in nothing else are refused.
    fn on_named_nets(&mut self, its: &[Item], form: &str) -> Result<Value, String> {
        let [Item::Words(op), of, names @ ..] = its else { return Err(format!("form not run: {form}")) };
        let nets = self.nets()?;
        let wanted = self.nets_named(names, &nets, form)?;
        let keep = op[0] != "NOT";
        Ok(self.on_nets(of, &nets, form)?.kept(|n| wanted.contains(&n) == keep))
    }

    /// `PATHCHK POWER [PORTS ALSO] [L] POWERNAME name...`: the polygons (of L) on the nets with a path, through devices, to a
    /// supply of one of the names. Run only where no net has such a name, and so no net a path to it: nothing.
    fn no_path_to(&mut self, its: &[Item], form: &str) -> Result<Value, String> {
        // with no layer the words run on: PATHCHK POWER ... POWERNAME name
        let (w, names) = match its {
            [Item::Words(_), Item::Layer(_), Item::Words(w), names @ ..] | [Item::Words(w), names @ ..] => (w, names),
            _ => return Err(format!("form not run: {form}")),
        };
        let Some(at) = w.iter().position(|x| x == "POWERNAME") else { return Err(format!("form not run: {form}")) };
        let first = Item::Words(w[at + 1..].to_vec());
        let names: Vec<Item> = std::iter::once(first).filter(|f| !matches!(f, Item::Words(w) if w.is_empty())).chain(names.iter().cloned()).collect();
        let nets = self.nets()?;
        if !self.nets_named(&names, &nets, form)?.is_empty() {
            return Err(format!("form not run: {form} with such a supply in the layout"));
        }
        Ok(Value::Poly(Arc::new(Merged::from_tiles(&[]))))
    }

    /// The nets with one of the names among their labels, see `on_named_nets`.
    fn nets_named(&mut self, names: &[Item], nets: &Nets, form: &str) -> Result<BTreeSet<usize>, String> {
        let mut pats: Vec<String> = Vec::new();
        for x in names {
            match x {
                Item::Words(w) => pats.extend(w.iter().map(|v| v.to_ascii_uppercase())),
                Item::Str(v) | Item::Layer(v) => pats.push(v.to_ascii_uppercase()),
                _ => return Err(format!("form not run: {form} with a net name not read")),
            }
        }
        if pats.is_empty() {
            return Err(format!("form not run: {form} without a net name"));
        }
        let labels = match self.net_labels.get(&self.conn) {
            Some(l) => l.clone(),
            None => {
                let (named, unread) = self.labelled(nets);
                if let Some(l) = unread.first() {
                    return Err(format!("form not run: {form} with labels on {l}, which holds angled shapes"));
                }
                let l = Arc::new(named);
                self.net_labels.insert(self.conn, l.clone());
                l
            }
        };
        let mut wanted: BTreeSet<usize> = BTreeSet::new();
        let mut spelt: BTreeMap<String, &String> = BTreeMap::new();
        for (n, ts) in labels.iter() {
            for t in ts {
                let up = t.to_ascii_uppercase();
                if pats.iter().any(|p| text_matches(p, &up)) {
                    if spelt.get(&up).is_some_and(|other| *other != t) {
                        return Err(format!("form not run: {form} with labels that differ only in letter case"));
                    }
                    spelt.insert(up, t);
                    wanted.insert(*n);
                }
            }
        }
        Ok(wanted)
    }

    /// `A [NOT] INTERACT B cmp n BY NET`: the polygons of A by the number of different nets of B they meet.
    fn interact_nets(&mut self, its: &[Item], form: &str) -> Result<Value, String> {
        let [a, Item::Words(op), b, Item::Cmp(cmp), lim, Item::Words(_)] = its else { return Err(format!("form not run: {form}")) };
        let lim = self.num(lim).ok_or_else(|| format!("form not run: {form}"))?.round() as i64;
        let want = op[0] != "NOT";
        let nets = self.nets()?;
        let av = self.value(a)?;
        match (self.on_nets(b, &nets, form)?, av) {
            (SelNet::Tiles((bm, _, net, of)), Value::Poly(am)) => {
                let mut kept: Vec<Rect> = Vec::new();
                for c in components(&am) {
                    let ts: Vec<Rect> = c.iter().map(|&i| am.tiles[i]).collect();
                    let mut met: BTreeSet<usize> = BTreeSet::new();
                    for t in &ts {
                        for j in bm.idx.within(t, 1, None) {
                            let u = bm.tiles[j as usize];
                            let ox = i64::from(t.x1.min(u.x1)) - i64::from(t.x0.max(u.x0));
                            let oy = i64::from(t.y1.min(u.y1)) - i64::from(t.y0.max(u.y0));
                            if ox >= 0 && oy >= 0 && (ox > 0 || oy > 0) {
                                met.insert(net[of[j as usize]]);
                            }
                        }
                    }
                    if compare(met.len() as i64, cmp, lim) == want {
                        kept.extend(ts);
                    }
                }
                Ok(Value::Poly(Arc::new(Merged::from_tiles(&kept))))
            }
            (bn, av) => {
                let (bs, net) = match bn {
                    SelNet::Exact(ps, net) => (ps.iter().map(|p| vec![p.clone()]).collect::<Vec<_>>(), net),
                    SelNet::Tiles((_, ts, net, _)) => (ts.iter().map(|t| ba::polygons_of_rects(t)).collect(), net),
                };
                let ps = as_polygons(av)?;
                let mut met: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); ps.len()];
                for (p, m) in ps.iter().zip(&mut met) {
                    let pb = hull_box(p);
                    for (q, n) in bs.iter().zip(&net) {
                        if m.contains(n) || !q.iter().any(|x| boxes_meet(&pb, &hull_box(x))) {
                            continue;
                        }
                        let over = !ba::boolean_polygons(std::slice::from_ref(p), q, Op::And).map_err(refused)?.is_empty();
                        if over || contact_angled(p, q).0 {
                            m.insert(*n);
                        }
                    }
                }
                Ok(angled_value(ps.iter().zip(&met).filter(|(_, m)| compare(m.len() as i64, cmp, lim) == want).map(|(p, _)| p.clone()).collect()))
            }
        }
    }

    /// The layer of the connectivity a layer is selected from or cut out of, through any number of definitions.
    fn origin_in(&self, name: &str, nets: &Nets) -> Option<String> {
        let mut at = name.to_string();
        // decks chain a hundred selections, each from the one before; the end is there for a layer made of itself
        for _ in 0..4096 {
            if nets.layers.contains_key(&at) || nets.angled.contains_key(&at) {
                return Some(at);
            }
            at = net_origin(&items(self.locals.get(&at).or_else(|| self.defs.get(&at))?, self.sy))?;
        }
        None
    }

    /// DFM PROPERTY A P NODAL MULTI [- = PROPERTY(P, v)] cmp n, with
    /// `P = DFM PROPERTY NET a b ... [v = (COUNT(a) > 0) ? x : (COUNT(b) > 0) ? y : ... z]`: P gives each net a value, that of
    /// the first listed layer in the chain with a shape on the net (the decks mark a net's voltage so); the result is
    /// A's polygons on the nets whose value meets the limit. `None`: not of this kind.
    fn net_property(&mut self, its: &[Item], form: &str) -> Result<Option<Value>, String> {
        let [Item::Words(_), Item::Layer(a), Item::Layer(p), Item::Words(_), Item::Bracket(b), Item::Cmp(cmp), lim] = its else { return Ok(None) };
        let (Some(lim), [Item::Sym(_), Item::Sym(_), Item::Words(w), Item::Group(g)]) = (self.num(lim), &b[..]) else { return Ok(None) };
        let (true, [Item::Layer(q), Item::Sym(_), prop]) = (w[..] == ["PROPERTY"], &g[..]) else { return Ok(None) };
        let named = |i: &Item| match i {
            Item::Words(w) if w.len() == 1 => Some(w[0].to_ascii_uppercase()),
            Item::Var(v) | Item::Layer(v) => Some(v.to_ascii_uppercase()),
            _ => None,
        };
        let (true, Some(prop)) = (p == q, named(prop)) else { return Ok(None) };
        if self.def_conn.get(p).is_some_and(|c| *c != self.conn) {
            return Err(format!("form not run: {form} ({p} was made with other CONNECT statements in force)"));
        }
        let nets = self.nets()?;
        let Some((m, _, net, of)) = nets.layers.get(a) else { return Err(nets.absent(form, a)) };
        let key = (self.conn, p.clone(), prop.clone());
        let values = match self.net_values.get(&key) {
            Some(v) => v.clone(),
            None => {
                let v = Arc::new(self.net_values_of(p, &prop, &nets).map_err(|why| format!("form not run: {form} ({p}: {why})"))?);
                self.net_values.insert(key, v.clone());
                v
            }
        };
        if !values.listed.contains(a) {
            return Err(format!("form not run: {form} ({p} does not list {a})"));
        }
        let mut value_of: HashMap<usize, f64> = HashMap::new();
        for (ns, x) in &values.by_net {
            for n in ns {
                value_of.entry(*n).or_insert(*x); // the first group a net is in
            }
        }
        let keep: Vec<bool> = net
            .iter()
            .map(|n| compare_f(value_of.get(n).copied().unwrap_or(values.last), cmp, lim))
            .collect();
        let tiles: Vec<Rect> = m.tiles.iter().zip(of).filter(|(_, k)| keep[**k]).map(|(t, _)| *t).collect();
        Ok(Some(Value::Poly(Arc::new(Merged::from_tiles(&tiles)))))
    }

    fn net_values_of(&mut self, p: &str, prop: &str, nets: &Nets) -> Result<NetValues, String> {
        let toks = self.defs.get(p).cloned().ok_or("no such statement")?;
        let its = items(&toks, self.sy);
        if !matches!(its.first(), Some(Item::Words(w)) if w[..] == ["DFM", "PROPERTY", "NET"]) {
            return Err("not a DFM PROPERTY NET statement".into());
        }
        let listed: BTreeSet<String> = its.iter().filter_map(|i| if let Item::Layer(l) = i { Some(l.clone()) } else { None }).collect();
        let body = its.iter().find_map(|i| match i {
            Item::Bracket(b) => match &b[..] {
                [Item::Words(w), Item::Sym(e), rest @ ..] if e == "=" && w.len() == 1 && w[0].eq_ignore_ascii_case(prop) => Some(rest.to_vec()),
                _ => None,
            },
            _ => None,
        });
        let body = body.ok_or_else(|| format!("no property {prop}"))?;
        let mut by_net = Vec::new();
        let mut at = &body[..];
        while let [Item::Group(g), Item::Sym(q), v, Item::Sym(c), rest @ ..] = at {
            let (true, true, Some(v)) = (q == "?", c == ":", self.num(v)) else { return Err("a choice not read".into()) };
            let [Item::Words(w), Item::Group(l), Item::Cmp(gt), zero] = &g[..] else { return Err("a condition not read".into()) };
            let [Item::Layer(l)] = &l[..] else { return Err("a count not of a layer".into()) };
            if w[..] != ["COUNT"] || gt != ">" || self.num(zero) != Some(0.0) || !listed.contains(l) {
                return Err(format!("a condition on {l} not read"));
            }
            let on = self.nets_holding(l, nets)?.ok_or_else(|| format!("the nets of {l} are not known"))?;
            if !on.is_empty() {
                by_net.push((on, v));
            }
            at = rest;
        }
        let [last] = at else { return Err("a choice not read".into()) };
        let last = self.num(last).ok_or("a choice not read")?;
        Ok(NetValues { listed, by_net, last })
    }

    /// The net of each polygon of `ps`, the polygons of the connected layer `name` (any angle): the one net of the
    /// pieces of `name` in the connectivity it shares area with. A polygon over none, or over two, is not run.
    fn polygon_nets(&mut self, form: &str, name: &str, ps: &Arc<Vec<Polygon>>) -> Result<Vec<usize>, String> {
        let nets = self.nets()?;
        if let Some((qs, net)) = nets.angled.get(name) {
            if Arc::ptr_eq(qs, ps) {
                return Ok(net.clone());
            }
        }
        let (xs, xnet): (Vec<Vec<Polygon>>, &[usize]) = match (nets.angled.get(name), nets.layers.get(name)) {
            (Some((qs, net)), _) => (qs.iter().map(|p| vec![p.clone()]).collect(), net),
            (None, Some((_, ts, net, _))) => (ts.iter().map(|t| ba::polygons_of_rects(t)).collect(), net),
            _ => return Err(nets.absent(form, name)),
        };
        let groups: Vec<Vec<Polygon>> = ps.iter().map(|p| vec![p.clone()]).collect();
        let mut seen: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); ps.len()];
        for (i, j) in angled_overlaps(&groups, &xs, false)? {
            seen[i].insert(xnet[j]);
        }
        seen.iter()
            .map(|n| match n.len() {
                1 => Ok(*n.iter().next().expect("one net")),
                _ => Err(format!("form not run: {form} with a polygon of {name} not on one net")),
            })
            .collect()
    }

    /// The nets of the CONNECT statements this evaluation sees. CONNECT a b: polygons of a and b that overlap
    /// are one net (in device extraction also those sharing a length of side: an interpretation, a gate beside the
    /// rest of its poly, held by a cell library's known netlists); CONNECT a b ... BY v: each of a, b, ... joins the polygons of v it overlaps. Overlap is a
    /// shared area.
    fn nets(&mut self) -> Result<Arc<Nets>, String> {
        let k = self.conn;
        // given up on the way out when the nets cannot be made, or not whole
        let claim = match self.stored(&Key::Nets(k)) {
            Got::Made(Made::Nets(n)) => return Ok(n),
            Got::Make(c) => Some(c),
            _ => None,
        };
        let mut names: Vec<String> = Vec::new();
        // STAMP S = STAMP A BY B: S's polygons take the net of the polygons of B they overlap (a stamped layer is
        // connected through B; one overlapping two nets of B is not run)
        let mut stamps: Vec<(String, String)> = self
            .defs
            .iter()
            .filter_map(|(n, t)| match t.as_slice() {
                [Tok::Word(s), Tok::Word(_), Tok::Word(by), Tok::Word(b)] if s.eq_ignore_ascii_case("STAMP") && by.eq_ignore_ascii_case("BY") => Some((n.clone(), b.clone())),
                _ => None,
            })
            .collect();
        stamps.sort();
        // those in force: after the last DISCONNECT
        let from = self.connects[..k].iter().rposition(Vec::is_empty).map_or(0, |i| i + 1);
        let connects: Vec<Vec<String>> = self.connects[from..k].to_vec();
        for c in &connects {
            for w in c {
                if w != "BY" && !names.contains(w) {
                    names.push(w.clone());
                }
            }
        }
        let soft = self.soft.clone();
        for (a, b, c) in &soft {
            for w in [Some(a), Some(b), c.as_ref()].into_iter().flatten() {
                if !names.contains(w) {
                    names.push(w.clone());
                }
            }
        }
        // (one written in another section of the deck, between other DISCONNECTs, has the nets of that section)
        stamps.retain(|(sname, b)| {
            names.contains(b) && !names.contains(sname) && self.def_conn.get(sname).is_none_or(|c| from <= *c && *c <= k)
        });
        // A stamped layer takes nets and joins none, so the nets stand without it: one being made from these very nets
        // is left out this time (and this answer is not kept).
        let mut whole = true;
        stamps.retain(|(sname, _)| {
            let kept = !matches!(self.layer(sname), Err(why) if why.ends_with(READS_ITSELF));
            whole &= kept;
            kept
        });
        if !whole {
            // what failed on the way only for that reason is made again when next asked for
            self.group_memo.retain(|_, v| !matches!(v, Err(why) if why.ends_with(READS_ITSELF)));
            self.memo.retain(|k, v| !matches!(v, Err(why) if why.ends_with(READS_ITSELF) && *why != format!("{k}{READS_ITSELF}")));
        }
        for (sname, _) in &stamps {
            names.push(sname.clone());
        }
        let mut layers: HashMap<String, NetLayer> = HashMap::new();
        let mut angled: HashMap<String, (Arc<Vec<Polygon>>, Vec<usize>)> = HashMap::new();
        let mut base: HashMap<String, usize> = HashMap::new();
        let mut comp_of: HashMap<String, Vec<usize>> = HashMap::new();
        let mut n = 0;
        for name in &names {
            // a layer with angled shapes joins as exact polygons (each polygon one piece of a net)
            let v = match (self.layer(name), &mut self.lenient) {
                (Ok(v), _) => v,
                (Err(why), Some(l)) => {
                    l.push(format!("{name}: {why}"));
                    Value::Poly(Arc::new(Merged::from_tiles(&[])))
                }
                (Err(why), None) => return Err(why),
            };
            if let Value::Angled(ps) = v {
                base.insert(name.clone(), n);
                n += ps.len();
                angled.insert(name.clone(), (ps, Vec::new()));
                continue;
            }
            let m = as_poly(v)?;
            let cs = components(&m);
            let mut of = vec![0usize; m.tiles.len()];
            for (j, c) in cs.iter().enumerate() {
                for &i in c {
                    of[i] = j;
                }
            }
            let tiles: Vec<Vec<Rect>> = cs.iter().map(|c| c.iter().map(|&i| m.tiles[i]).collect()).collect();
            base.insert(name.clone(), n);
            n += tiles.len();
            comp_of.insert(name.clone(), of.clone());
            layers.insert(name.clone(), (m, tiles, Vec::new(), of));
        }
        let mut parent: Vec<usize> = (0..n).collect();
        fn find(p: &mut [usize], mut x: usize) -> usize {
            while p[x] != x {
                p[x] = p[p[x]];
                x = p[x];
            }
            x
        }
        // per rectilinear polygon, its exact polygons (for a join with an angled layer), made when first needed
        let mut exact: HashMap<String, Arc<Vec<Vec<Polygon>>>> = HashMap::new();
        let mut as_exact = |name: &str| -> Arc<Vec<Vec<Polygon>>> {
            exact
                .entry(name.to_string())
                .or_insert_with(|| match angled.get(name) {
                    Some((ps, _)) => Arc::new(ps.iter().map(|p| vec![p.clone()]).collect()),
                    // per piece of the layer, in piece order, its polygons
                    None => Arc::new(layers[name].1.iter().map(|ts| ba::polygons_of_rects(ts)).collect()),
                })
                .clone()
        };
        for c in &connects {
            let by = c.iter().position(|w| w == "BY");
            let pairs: Vec<(&String, &String)> = match by {
                Some(p) => c[..p].iter().map(|a| (a, &c[p + 1])).collect(),
                None => connected_pairs(c),
            };
            for (a, b) in pairs {
                if angled.contains_key(a) || angled.contains_key(b) {
                    let (pa, pb) = (as_exact(a), as_exact(b));
                    // without a contact between them, sharing a length of side joins two shapes too
                    for (i, j) in angled_overlaps(&pa, &pb, by.is_none())? {
                        let (x, y) = (find(&mut parent, base[a] + i), find(&mut parent, base[b] + j));
                        parent[x] = y;
                    }
                }
            }
        }
        let join = |a: &str, b: &str, side: bool, parent: &mut Vec<usize>| {
            if angled.contains_key(a) || angled.contains_key(b) {
                return;
            }
            let (la, lb) = (&layers[a], &layers[b]);
            for (j, ts) in la.1.iter().enumerate() {
                for t in ts {
                    let near = Rect { x0: t.x0 - 1, y0: t.y0 - 1, x1: t.x1 + 1, y1: t.y1 + 1 };
                    for i in lb.0.idx.overlaps(if side { &near } else { t }) {
                        let u = lb.0.tiles[i as usize];
                        if (side && meet(t, &u)) || (t.x0.max(u.x0) < t.x1.min(u.x1) && t.y0.max(u.y0) < t.y1.min(u.y1)) {
                            let (x, y) = (find(parent, base[a] + j), find(parent, base[b] + comp_of[b][i as usize]));
                            parent[x] = y;
                        }
                    }
                }
            }
        };
        for c in &connects {
            if let Some(p) = c.iter().position(|w| w == "BY") {
                let v = &c[p + 1];
                for a in &c[..p] {
                    join(a, v, false, &mut parent);
                }
            } else {
                for (a, b) in connected_pairs(c) {
                    // sharing a length of side is enough: decks cut a gate out of its poly and connect the two again
                    join(a, b, true, &mut parent);
                }
            }
        }
        // SCONNECT upper lower [BY contact]: a shape of the lower layer (a well) takes the net of the upper shapes that
        // reach it, through a contact where one is named. One way: two upper nets reaching one well stay two nets,
        // and the well is reported, since it would hide a break in a supply.
        let mut torn: BTreeSet<String> = BTreeSet::new();
        // the net a lower shape was given by an earlier statement: another net from a later one is a conflict too
        let mut given: HashMap<(&String, usize), usize> = HashMap::new();
        for (up, low, by) in &soft {
            let (Some(u), Some(l)) = (layers.get(up), layers.get(low)) else {
                self.soft_conflicts.push(format!("SCONNECT {up} {low}: angled shapes"));
                torn.insert(low.clone());
                continue;
            };
            let hit = |a: &Rect, m: &NetLayer| -> Vec<usize> {
                m.0.idx.overlaps(a).into_iter().map(|i| i as usize).filter(|&i| {
                    let t = m.0.tiles[i];
                    t.x0.max(a.x0) < t.x1.min(a.x1) && t.y0.max(a.y0) < t.y1.min(a.y1)
                }).collect()
            };
            for (j, ts) in l.1.iter().enumerate() {
                let mut seen: BTreeSet<usize> = BTreeSet::new();
                for t in ts {
                    match by.as_ref().map(|c| layers.get(c)) {
                        None => seen.extend(hit(t, u).iter().map(|&i| find(&mut parent, base[up] + u.3[i]))),
                        Some(Some(c)) => {
                            for k in hit(t, c) {
                                seen.extend(hit(&c.0.tiles[k], u).iter().map(|&i| find(&mut parent, base[up] + u.3[i])));
                            }
                        }
                        Some(None) => {}
                    }
                }
                let before = given.get(&(low, j)).copied().map(|n| find(&mut parent, n));
                if seen.len() == 1 && before.is_some_and(|n| !seen.contains(&n)) {
                    self.soft_conflicts.push(format!("{low}: one shape reached by a net of {up} and by another net"));
                    torn.insert(low.clone());
                } else if seen.len() > 1 {
                    self.soft_conflicts.push(format!("{low}: one shape reached by {} nets of {up}", seen.len()));
                    torn.insert(low.clone());
                } else if let Some(&n) = seen.iter().next() {
                    if before.is_none() {
                        let x = find(&mut parent, base[low] + j);
                        parent[x] = n;
                        given.insert((low, j), n);
                    }
                }
            }
        }
        // each stamped polygon takes the one net of the stamping-layer polygons it overlaps (over none: its own;
        // over two or more nets: not settled, not run)
        for (sname, b) in &stamps {
            // with angled shapes on either side, the pieces sharing area (exact)
            if angled.contains_key(sname) || angled.contains_key(b) {
                let (ps, pb) = (as_exact(sname), as_exact(b));
                let mut seen: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); ps.len()];
                for (i, j) in angled_overlaps(&ps, &pb, false)? {
                    seen[i].insert(find(&mut parent, base[b] + j));
                }
                for (i, nets) in seen.iter().enumerate() {
                    if nets.len() > 1 {
                        return Err(format!("form not run: STAMP {sname} with a polygon over two nets of {b}"));
                    }
                    if let Some(&n) = nets.iter().next() {
                        let x = find(&mut parent, base[sname] + i);
                        parent[x] = n;
                    }
                }
                continue;
            }
            let (ls, lb) = (&layers[sname], &layers[b]);
            for (j, ts) in ls.1.iter().enumerate() {
                let mut seen: BTreeSet<usize> = BTreeSet::new();
                for t in ts {
                    for i in lb.0.idx.overlaps(t) {
                        let u = lb.0.tiles[i as usize];
                        if t.x0.max(u.x0) < t.x1.min(u.x1) && t.y0.max(u.y0) < t.y1.min(u.y1) {
                            seen.insert(find(&mut parent, base[b] + comp_of[b][i as usize]));
                        }
                    }
                }
                if seen.len() > 1 {
                    return Err(format!("form not run: STAMP {sname} with a polygon over two nets of {b}"));
                }
                if let Some(&n) = seen.iter().next() {
                    let x = find(&mut parent, base[sname] + j);
                    parent[x] = n;
                }
            }
        }
        for (name, l) in layers.iter_mut() {
            l.2 = (0..l.1.len()).map(|j| find(&mut parent, base[name] + j)).collect();
        }
        for (name, l) in angled.iter_mut() {
            l.1 = (0..l.0.len()).map(|j| find(&mut parent, base[name] + j)).collect();
        }
        let r = Arc::new(Nets { layers, angled, torn });
        if let (true, Some(c)) = (whole, claim) {
            c.keep(Made::Nets(r.clone()));
        }
        Ok(r)
    }

    /// What the store has under `key`; the time spent waiting for it is not this layer's.
    fn stored(&mut self, key: &Key) -> Got<'a> {
        let t0 = std::time::Instant::now();
        let got = self.store.get(self.me, key);
        self.inner += t0.elapsed().as_secs_f64();
        got
    }

    fn deck_layer(&mut self, name: &str) -> Result<Value, String> {
        if let Some(v) = self.memo.get(name) {
            return v.clone();
        }
        let claim = match self.stored(&Key::Layer(name.to_string())) {
            Got::Made(Made::Layer(v, acc)) => {
                if let Some(a) = acc {
                    self.acc.insert(name.to_string(), a);
                }
                return v;
            }
            Got::Make(c) => Some(c),
            _ => None,
        };
        // a guard against a definition that reads itself
        self.memo.insert(name.to_string(), Err(format!("{name}{READS_ITSELF}")));
        let (t0, before) = (std::time::Instant::now(), std::mem::take(&mut self.inner));
        let mut acc = None;
        let v = if let Some(toks) = self.defs.get(name) {
            let its = items(toks, self.sy);
            self.last_acc = None;
            let v = self.expr(&its);
            if let Some(a) = self.last_acc.take() {
                acc = Some(a.clone());
                self.acc.insert(name.to_string(), a);
            }
            v
        } else if let Some(src) = self.map.get(name) {
            let mut polys: Vec<Vec<(i32, i32)>> = Vec::new();
            for (l, d) in src {
                for ((dl, dd), ps) in self.drawn {
                    if dl == l && d.is_none_or(|d| d == *dd) {
                        polys.extend(ps.iter().cloned());
                    }
                }
            }
            // A layer with an angled edge is kept as exact polygons; the forms that run on it say so.
            let angled = polys.iter().filter(|p| !is_manhattan(p)).count();
            if angled > 0 {
                ba::boolean_any(&polys, &[], Op::Or)
                    .map(|ps| Value::Angled(Arc::new(ps)))
                    .map_err(|r| format!("form not run: layer {name} has {angled} polygon(s) with an angled edge: {r}"))
            } else {
                Ok(Value::Poly(Arc::new(Merged::new(&polys))))
            }
        } else {
            Err(format!("layer {name} is neither drawn nor derived"))
        };
        let took = t0.elapsed().as_secs_f64();
        if took - self.inner >= 1.0 {
            self.slow.push((name.to_string(), took - self.inner));
        }
        self.inner = before + took;
        // a form refused while deriving a deck layer names the innermost such layer, once, so a rule reading it
        // through others can be traced to the expression (a definition reading itself keeps its own marker last)
        let v = v.map_err(|e| if e.contains(" [in layer ") || e.ends_with(READS_ITSELF) { e } else { format!("{e} [in layer {name}]") });
        match claim {
            // one that failed only because it was read on the way to itself is good for this way alone
            Some(c) if !matches!(&v, Err(why) if why.ends_with(READS_ITSELF)) => {
                self.memo.remove(name);
                c.keep(Made::Layer(v.clone(), acc));
            }
            _ => {
                self.memo.insert(name.to_string(), v.clone());
            }
        }
        v
    }

    /// How many drawn shapes the layout holds on `name`, when `name` is a drawn layer here (not a rule's local
    /// layer, not a derived one); `None` otherwise.
    fn drawn_shapes(&self, name: &str) -> Option<usize> {
        if self.locals.contains_key(name) || self.defs.contains_key(name) {
            return None;
        }
        let src = self.map.get(name)?;
        let mut n = 0;
        for (l, d) in src {
            for ((dl, dd), ps) in self.drawn {
                if dl == l && d.is_none_or(|d| d == *dd) {
                    n += ps.len();
                }
            }
        }
        Some(n)
    }

    /// An operand's value as it is (a layer or a parenthesised expression).
    /// A parenthesised expression, computed once. A form asks for the same operand more than once (for its angled
    /// shapes, its regions, its polygons); without this, each level of nesting multiplied the work, and a
    /// definition twenty levels deep did not finish.
    fn group(&mut self, g: &[Item]) -> Result<Value, String> {
        let key = (self.conn, format!("{g:?}"));
        if let Some(v) = self.group_memo.get(&key) {
            return v.clone();
        }
        let v = self.expr(g);
        // an ACCUMULATE output is also left beside the value: such a group is computed each time
        if self.last_acc.is_none() {
            self.group_memo.insert(key, v.clone());
        }
        v
    }

    fn value(&mut self, it: &Item) -> Result<Value, String> {
        match it {
            Item::Layer(n) => self.layer(n),
            Item::Group(g) => self.group(g),
            _ => Err(format!("not a layer operand: {}", signature(std::slice::from_ref(it)))),
        }
    }

    /// The regions of the first operand when it is a REGION output whose shape is not settled (an exact one is
    /// a plain polygon layer and takes the polygon path).
    fn open_regions(&mut self, it: &Item) -> Result<Option<Arc<Vec<Region>>>, String> {
        Ok(match self.value(it)? {
            Value::Regions(r) if !r.iter().all(Region::exact) => Some(r),
            _ => None,
        })
    }

    fn poly(&mut self, it: &Item) -> Result<Arc<Merged>, String> {
        let v = match it {
            Item::Layer(n) => self.layer(n)?,
            Item::Group(g) => self.group(g)?,
            _ => return Err(format!("not a layer operand: {}", signature(std::slice::from_ref(it)))),
        };
        as_poly(v)
    }

    /// The operands' values when any of them holds angled shapes (`None`: all rectilinear, take the
    /// rectilinear path). Each operand is evaluated once either way (a layer or a derived layer is kept).
    /// The form read again with words respelt as layers ([`respelt`]). Refused again: when what stopped it lies
    /// deeper, that is the reason to report; when it is refused at this level, the respelling did not help (a
    /// keyword whose name some layer also has, in other capitals, read as that layer) and the reason the form as
    /// written was refused is reported instead.
    fn respelt_again(&mut self, again: &[Item], first: String) -> Result<Value, String> {
        match self.expr(again) {
            Err(e) if e.starts_with(&format!("form not run: {}", level_form(again))) => Err(first),
            got => got,
        }
    }

    /// SPACE / NOTCH of a one-layer EXT: the measured pairs whose two edges bound different polygons of the layer
    /// (`same` false) or one polygon (`same` true). Each edge's polygon is the one holding the point a unit inside
    /// the edge's middle. A corner point-touch, or abutting or crossing shapes, has no settled polygon pair: refused.
    #[inline(never)]
    fn pairs_by_polygon(&mut self, form: &str, op: &Item, r: Vec<Marker>, same: bool) -> Result<Vec<Marker>, String> {
        let m = self.poly(op)?;
        let comps = components(&m);
        let mut of = vec![0usize; m.tiles.len()];
        for (k, c) in comps.iter().enumerate() {
            for &j in c {
                of[j] = k;
            }
        }
        let poly_at = |s: [i32; 4]| -> Result<usize, String> {
            if s[0] == s[2] && s[1] == s[3] {
                return Err(format!("form not run: {form} SPACE or NOTCH on a corner point-touch"));
            }
            let e = Edge { a: (s[0], s[1]), b: (s[2], s[3]) };
            let (ox, oy) = crate::drc::outward_edge(&e);
            let (mx, my) = ((s[0] + s[2]) / 2 - ox as i32, (s[1] + s[3]) / 2 - oy as i32);
            let q = Rect { x0: mx, y0: my, x1: mx + 1, y1: my + 1 };
            m.idx
                .overlaps(&q)
                .into_iter()
                .find(|&j| {
                    let t = m.tiles[j as usize];
                    t.x0 <= mx && mx < t.x1 && t.y0 <= my && my < t.y1
                })
                .map(|j| of[j as usize])
                .ok_or_else(|| format!("form not run: {form} with an edge not found on its layer"))
        };
        let mut kept = Vec::new();
        for mk in r {
            if let Marker::Edges { a, b, value } = mk {
                if value == 0 && a == b {
                    return Err(format!("form not run: {form} SPACE or NOTCH on abutting or crossing shapes"));
                }
                if (poly_at(a)? == poly_at(b)?) == same {
                    kept.push(mk);
                }
            } else {
                return Err(format!("form not run: {form} SPACE or NOTCH on a pair that is not two edges"));
            }
        }
        Ok(kept)
    }

    /// `PERIMETER L cmp n [cmp n]`, see its arm. Out of line: the arm's locals would enlarge the frame of every nested
    /// expression.
    #[inline(never)]
    fn perimeter_select(&mut self, form: &str, op: &Item, nums: &[f64]) -> Result<Value, String> {
        if self.angled_operands(&[op])?.is_some() {
            return Err(format!("form not run: angled shapes {ANGLED_FORM}"));
        }
        let cmps: Vec<&str> = form.split(' ').filter(|w| ["<", "<=", ">", ">=", "==", "!="].contains(w)).collect();
        let lims: Vec<i64> = nums.iter().map(|n| self.um(*n)).collect();
        let a = self.poly(op)?;
        Ok(Value::Poly(Arc::new(select(&a, |ts| {
            let per: i64 = Merged::from_tiles(ts).edges().iter().map(|e| e.len()).sum();
            cmps.iter().zip(&lims).all(|(c, l)| if *c == "!=" { per != *l } else { compare(per, c, *l) })
        }))))
    }

    /// `SIZE L BY n TRUNCATE t [UNDEROVER|OVERUNDER]`, see its arm in the form table. Out of line: the form match
    /// is on every level of a nested expression's stack.
    #[inline(never)]
    fn size_truncate(&mut self, form: &str, op: &Item, nums: &[f64]) -> Result<Value, String> {
        // a truncation of 0 is a value decks write (with a size of 0 too); on orthogonal shapes no value changes
        // the result. A negative one is another form (`TRUNCATE - n`), not run by name
        debug_assert!(nums[1] >= 0.0);
        if self.angled_operands(&[op])?.is_some() {
            return Err(format!("form not run: {form} on angled shapes (the truncation of an acute corner is not ported)"));
        }
        let d = self.um(nums[0]) as i32;
        let a = self.poly(op)?;
        let m = if form.ends_with("UNDEROVER") {
            grow(&shrink(&a, d), d)
        } else if form.ends_with("OVERUNDER") {
            shrink(&grow(&a, d), d)
        } else {
            grow(&a, d)
        };
        Ok(Value::Poly(Arc::new(m)))
    }

    fn angled_operands(&mut self, ops: &[&Item]) -> Result<Option<Vec<Arc<Vec<Polygon>>>>, String> {
        let vs: Vec<Value> = ops.iter().map(|o| self.value(o)).collect::<Result<_, _>>()?;
        if !vs.iter().any(|v| matches!(v, Value::Angled(_))) {
            return Ok(None);
        }
        vs.into_iter().map(as_polygons).collect::<Result<Vec<_>, _>>().map(Some)
    }

    /// An operand's edges: a polygon layer's boundary, or an edge layer as it is.
    fn edges(&mut self, it: &Item) -> Result<Arc<Vec<Edge>>, String> {
        let v = match it {
            Item::Layer(n) => self.layer(n)?,
            Item::Group(g) | Item::Bracket(g) => self.group(g)?,
            _ => return Err(format!("not a layer operand: {}", signature(std::slice::from_ref(it)))),
        };
        match v {
            Value::Poly(m) => Ok(Arc::new(m.edges())),
            Value::Edges(e) => Ok(e),
            // a check with no result: no pair, so no edge under any reading of a result used as an edge layer
            Value::Results(r) if r.is_empty() => Ok(Arc::new(Vec::new())),
            Value::Results(_) => Err("a check result used as a layer".into()),
            Value::Regions(r) => Ok(Arc::new(regions_poly(&r)?.edges())),
            v @ Value::Angled(_) => Ok(Arc::new(as_poly(v)?.edges())),
            Value::AngledEdges(e) => {
                if e.iter().all(|x| x.a.0 == x.b.0 || x.a.1 == x.b.1) {
                    Ok(e)
                } else {
                    let n = e.iter().filter(|x| x.a.0 != x.b.0 && x.a.1 != x.b.1).count();
                    Err(format!("form not run: an edge layer with {n} angled edge(s), {ANGLED_FORM}"))
                }
            }
        }
    }

    /// The operands' values when any of them holds angled shapes or angled edges (`None`: take the rectilinear
    /// path).
    fn angled_values(&mut self, ops: &[&Item]) -> Result<Option<Vec<Value>>, String> {
        let vs: Vec<Value> = ops.iter().map(|o| self.value(o)).collect::<Result<_, _>>()?;
        Ok(vs.iter().any(|v| matches!(v, Value::Angled(_) | Value::AngledEdges(_))).then_some(vs))
    }

    /// The polygon layer an operand is, when it is one on orthogonal shapes.
    fn cover(&mut self, it: &Item) -> Result<Option<Arc<Merged>>, String> {
        let v = match it {
            Item::Bracket(g) => self.expr(g)?,
            it => self.value(it)?,
        };
        Ok(match v {
            Value::Poly(m) => Some(m),
            _ => None,
        })
    }

    /// The polygon layer an operand's edges outline: the operand itself, or, for an edge layer, the polygon layer
    /// its definition picks them from (`E = ANGLE A == 90`, `E = A COINCIDENT EDGE B`: A, through as many such
    /// steps as it takes). None: another kind of edge layer, whose edges may come from several layers.
    fn outlined(&mut self, it: &Item) -> Result<Option<Arc<Merged>>, String> {
        let (locals, groups) = (self.locals.clone(), self.group_memo.clone());
        let found = self.outline_source(it);
        self.locals = locals;
        self.group_memo = groups;
        found
    }

    /// [`Self::outlined`], which puts the rule's local names back: past a deck-level definition they are not seen.
    fn outline_source(&mut self, it: &Item) -> Result<Option<Arc<Merged>>, String> {
        let mut it = it.clone();
        for _ in 0..16 {
            if let Some(m) = self.cover(&it)? {
                return Ok(Some(m));
            }
            let (its, deck_level) = match &it {
                Item::Bracket(g) | Item::Group(g) => (g.clone(), false),
                Item::Layer(n) => match (self.locals.get(n), self.defs.get(n)) {
                    (Some(t), _) => (items(t, self.sy), false),
                    (None, Some(t)) => (items(t, self.sy), true),
                    _ => return Ok(None),
                },
                _ => return Ok(None),
            };
            let Some(from) = picked_from(&its) else { return Ok(None) };
            if deck_level {
                self.locals.clear();
                self.group_memo.clear();
            }
            it = from.clone();
        }
        Ok(None)
    }

    /// A projection limit option, in units: `PROJ >= p` is p; `PROJ > p` is p and one unit more, the projection
    /// being a whole number of units (the reference flow's checker rounds it so). `PROJ > 0`: the edges project
    /// onto each other by a unit at least. None: not a projection option. A limit that keeps every pair or none
    /// (`>=` of 0 or less, a negative `>`) is not run.
    fn proj_limit(&self, o: &str) -> Option<Result<i64, String>> {
        let (v, more) = match (o.strip_prefix("PROJ >= "), o.strip_prefix("PROJ > ")) {
            (Some(v), _) => (v, 0),
            (None, Some(v)) => (v, 1),
            _ => return None,
        };
        Some(match v.parse::<f64>() {
            Ok(x) if (more == 0 && x > 0.0) || (more == 1 && x >= 0.0) => Ok(self.um(x) + more),
            _ => Err(format!("form not run: PROJ limit {o}")),
        })
    }

    /// `EXT|INT a [b] cmp n [cmp n] OPPOSITE [PROJ >= p]`, where an operand in brackets makes the output the
    /// measured parts of its edges (an edge layer) and no bracket makes it the measured pairs. OPPOSITE: only
    /// edges that project onto each other, measured square across.
    /// `EXT|INT ... == d REGION`, the Euclidean metric (no OPPOSITE). A parallel pair facing over a run is at d over
    /// that run alone (its ends, past the run, lie farther), so its region is the OPPOSITE one; a corner pair or a
    /// pair of edges not parallel at exactly d has no settled region. So: when no such pair lies near d (any-angle
    /// measurement, Euclidean, within a unit of d), this is the OPPOSITE form; otherwise it is not run.
    fn exact_euclidean_region(&mut self, its: &[Item]) -> Result<Value, String> {
        self.no_pair_off_the_run_at_the_limit(its, "REGION")?;
        let mut again = its.to_vec();
        again.push(Item::Words(vec!["OPPOSITE".into()]));
        self.opposite(&again)
    }

    /// For `== d` under the Euclidean metric: `Ok` when no corner or non-parallel pair lies within a unit of d (the
    /// any-angle measurement, Euclidean), so the pairs at d are parallel ones facing over a run, at d over that run
    /// alone, and the form is its OPPOSITE twin. A bracketed operand is measured by what it holds. `what` names the
    /// output in the refusal.
    fn no_pair_off_the_run_at_the_limit(&mut self, its: &[Item], what: &str) -> Result<(), String> {
        let (head, _) = check_head(its).ok_or("form not run: no comparison")?;
        let ops: Vec<&Item> = its.iter().filter(|i| matches!(i, Item::Layer(_) | Item::Group(_) | Item::Bracket(_))).collect();
        let k = its.iter().position(|i| matches!(i, Item::Cmp(_))).expect("check_head found a comparison");
        let d = its.get(k + 1).and_then(|x| self.num(x)).map(|n| self.um(n)).ok_or_else(|| format!("form not run: {head} {what} limit"))?;
        if d <= 0 || ops.is_empty() {
            return Err(format!("form not run: {head} {what}"));
        }
        let mut operands = Vec::new();
        for o in &ops {
            let v = match o {
                Item::Bracket(b) => self.expr(b)?,
                o => self.value(o)?,
            };
            operands.push(match v {
                Value::Edges(e) | Value::AngledEdges(e) => AnyOperand::Edges(e.iter().map(|x| (x.a, x.b)).collect()),
                v => AnyOperand::Polys(as_polygons(v)?),
            });
        }
        let kind = if head.starts_with("INT") { any_measure::Kind::Int } else { any_measure::Kind::Ext };
        let spec = any_measure::Spec { kind, d, incl: true, abut: None, singular: false, opposite: false, proj: 0 };
        let found = any_measure::measure_ops(&spec, operands[0].view(), operands.get(1).map(AnyOperand::view))?;
        if found.iter().any(|f| !f.touch && !f.parallel && f.value >= d - 1) {
            return Err(format!(
                "form not run: {head} {what} with a corner or non-parallel pair at the limit (its Euclidean output is not settled)"
            ));
        }
        Ok(())
    }

    fn opposite(&mut self, its: &[Item]) -> Result<Value, String> {
        let (head, opts) = check_head(its).ok_or("form not run: no comparison")?;
        let internal = head.starts_with("INT");
        let mut proj = 0;
        let mut opposite = false;
        // EXTENDED SYMMETRIC v (readings D2/D5, settled on the approved golden cells): both edges widened by v/2
        // at each end before the facing test. SYMMETRIC alone, on parallel facing edges, changes which parts are
        // reported, never whether a pair exists. ABUT < 90 adds edges meeting at an angle, which an OPPOSITE
        // pair never is. EXTENDED without SYMMETRIC has no reading and does not run.
        let extended = opts.iter().any(|o| o == "EXTENDED");
        let symmetric = opts.iter().any(|o| o == "SYMMETRIC");
        let mut ext_value: Option<f64> = None;
        if extended && !symmetric {
            return Err(format!("form not run: {head} with options {{{}}}", opts.join(", ")));
        }
        // MEASURE ALL: every qualifying pair, also one with a nearer edge or a shape between; this path already
        // measures every pair through anything, so it changes nothing here. Only the two words together run.
        if opts.iter().any(|o| o == "MEASURE") != opts.iter().any(|o| o == "ALL") {
            return Err(format!("form not run: {head} with options {{{}}}", opts.join(", ")));
        }
        // REGION: the area of each pair, the rectangle between its two parts over their shared run (an opposite
        // pair has no other reading)
        let mut region = false;
        for o in &opts {
            if o == "OPPOSITE" {
                opposite = true;
            } else if o == "REGION" && !extended {
                region = true;
            } else if o == "EXTENDED" || o == "SYMMETRIC" || o == "ABUT < 90" || o == "MEASURE" || o == "ALL" {
            } else if let (true, None, Ok(v)) = (extended, ext_value, o.parse::<f64>()) {
                ext_value = Some(v);
            } else if let Some(p) = self.proj_limit(o) {
                proj = p?;
            } else {
                return Err(format!("form not run: {head} with options {{{}}}", opts.join(", ")));
            }
        }
        if !opposite || (extended && ext_value.is_none()) {
            return Err(format!("form not run: {head} with options {{{}}}", opts.join(", ")));
        }
        let ext = ext_value.map_or(0, |v| self.um(v) / 2);
        let ops: Vec<&Item> = its.iter().filter(|i| matches!(i, Item::Layer(_) | Item::Group(_) | Item::Bracket(_))).collect();
        let k = its.iter().position(|i| matches!(i, Item::Cmp(_))).expect("check_head found a comparison");
        let mut range = Range::default();
        let mut i = k;
        while let (Some(Item::Cmp(c)), Some(n)) = (its.get(i), its.get(i + 1).and_then(|x| self.num(x))) {
            let v = self.um(n);
            match c.as_str() {
                "<" => range.hi = Some((v, false)),
                "<=" => range.hi = Some((v, true)),
                ">" => range.lo = Some((v, false)),
                ">=" => range.lo = Some((v, true)),
                // `== d`: `<= d` less `< d`; an opposite pair's distance is a whole number of units, so exactly d
                "==" => {
                    range.lo = Some((v, true));
                    range.hi = Some((v, true));
                }
                _ => return Err(format!("form not run: {head} comparison {c}")),
            }
            i += 2;
        }
        range.proj = proj;
        range.ext = ext;
        let bracketed = matches!(ops.first(), Some(Item::Bracket(_)));
        if ops.len() > 1 && matches!(ops[1], Item::Bracket(_)) {
            return Err(format!("form not run: {head} with the second operand in brackets"));
        }
        let Some(&first) = ops.first() else {
            return Err(format!("form not run: {head} with no layer operand"));
        };
        // angled shapes: the any-angle measurement, OPPOSITE, with PROJ decided on whole edges as the reference
        // flow's checker decides it ([`any_measure::projects_at_least`]). Only the plain forms: one limit `< d` or
        // `<= d`, EXT of one or two layers or INT of one, ABUT < 90 or not, no EXTENDED, MEASURE ALL, REGION or
        // bracket. Any other form falls through to the orthogonal path, which does not run it on angled shapes.
        let plain = !bracketed
            && !extended
            && !region
            && !opts.iter().any(|o| o == "MEASURE" || o == "SYMMETRIC")
            && range.lo.is_none()
            && !(internal && ops.len() > 1);
        let abut = opts.iter().any(|o| o == "ABUT < 90");
        if let (true, Some((d, incl))) = (plain, range.hi) {
            if let Some(vals) = self.angled_values(&ops)? {
                let operands: Vec<AnyOperand> = vals
                    .into_iter()
                    .map(|v| match v {
                        Value::Edges(e) | Value::AngledEdges(e) => Ok(AnyOperand::Edges(e.iter().map(|x| (x.a, x.b)).collect())),
                        v => as_polygons(v).map(AnyOperand::Polys),
                    })
                    .collect::<Result<_, _>>()?;
                let kind = if internal { any_measure::Kind::Int } else { any_measure::Kind::Ext };
                let spec = any_measure::Spec { kind, d, incl, abut: abut.then_some(90.0), singular: false, opposite: true, proj };
                return any_angle_check_between(&head, &spec, &operands, false, None, None, false);
            }
        }
        let mut ea = self.edges(first)?;
        let mut eb = if ops.len() > 1 { Some(self.edges(ops[1])?) } else { None };
        // EXT of two layers: an edge one layer has inside the other faces metal, not space (see [`open_parts`]).
        // Only a polygon layer can cover: an edge layer no longer says where its shape lies. MEASURE ALL is
        // left as it was, every edge measured.
        if let (false, false, Some(b)) = (internal, opts.iter().any(|o| o == "MEASURE"), eb.as_mut()) {
            let cover = [self.cover(first)?, self.cover(ops[1])?];
            if let Some(m) = &cover[1] {
                ea = Arc::new(uncovered(&ea, m, ext > 0));
            }
            if let Some(m) = &cover[0] {
                *b = Arc::new(uncovered(b, m, ext > 0));
            }
        }
        let mut pairs = opposite_pairs(&ea, eb.as_deref().map(|v| &v[..]), internal, &range);
        if internal && eb.is_none() {
            if let Some(m) = self.outlined(first)? {
                within_one_polygon(&mut pairs, &ea, &m);
            }
        }
        if bracketed && region {
            return Err(format!("form not run: {head} REGION with an operand in brackets"));
        }
        if region {
            let eb = eb.as_deref().unwrap_or(&ea);
            let rs = pairs
                .iter()
                .map(|p| region_of(seg_of(&ea[p.a], p.lo, p.hi), seg_of(&eb[p.b], p.lo, p.hi), p.dist, p.dist, true))
                .collect::<Result<Vec<Region>, String>>()?;
            return Ok(Value::Regions(Arc::new(rs)));
        }
        if bracketed {
            Ok(Value::Edges(Arc::new(measured_parts(&ea, &pairs, eb.is_none()))))
        } else {
            let r = pairs
                .iter()
                .map(|p| Marker::Edges { a: seg_of(&ea[p.a], p.lo, p.hi), b: seg_of(&eb.as_deref().unwrap_or(&ea)[p.b], p.lo, p.hi), value: p.dist })
                .collect();
            Ok(Value::Results(Arc::new(r)))
        }
    }

    /// The constraints of `CONVEX EDGE L ...`: per keyword (ANGLE1, LENGTH1, ANGLE2, LENGTH2, WITH LENGTH) the
    /// comparisons after it, lengths in database units. Runs only when end 1 and end 2 carry the same
    /// constraints and at least one angle is given.
    fn convex_spec(&self, its: &[Item]) -> Result<ConvexSpec, String> {
        let start = its.iter().position(|i| matches!(i, Item::Layer(_) | Item::Group(_))).ok_or("no layer")? + 1;
        let mut by: BTreeMap<String, Vec<(String, f64)>> = BTreeMap::new();
        let mut key: Option<String> = None;
        let mut i = start;
        while i < its.len() {
            match (&its[i], its.get(i + 1).and_then(|x| self.num(x))) {
                // `L CONVEX EDGE ...`: the operation's words after the layer
                (Item::Words(w), _) if i == start && w.join(" ") == "CONVEX EDGE" => i += 1,
                (Item::Words(w), _) => {
                    let k = w.join(" ");
                    if !["ANGLE1", "ANGLE2", "LENGTH1", "LENGTH2", "WITH LENGTH"].contains(&k.as_str()) {
                        return Err(format!("keyword {k}"));
                    }
                    key = Some(k);
                    i += 1;
                }
                (Item::Cmp(c), Some(v)) => {
                    // a comparison before any keyword: the number of convex ends (0, 1 or 2)
                    let k = key.clone().unwrap_or_else(|| "COUNT".into());
                    if !["<", "<=", ">", ">=", "=="].contains(&c.as_str()) {
                        return Err(format!("comparison {c}"));
                    }
                    by.entry(k).or_default().push((c.clone(), v));
                    i += 2;
                }
                (x, _) => return Err(format!("item {}", level_form(std::slice::from_ref(x)))),
            }
        }
        let get = |k: &str| by.get(k).cloned().unwrap_or_default();
        let count = get("COUNT");
        if !count.is_empty() && ["ANGLE1", "ANGLE2", "LENGTH1", "LENGTH2"].iter().any(|k| !get(k).is_empty()) {
            return Err("a count of convex ends with ANGLE or LENGTH constraints".into());
        }
        if get("ANGLE1").is_empty() && get("ANGLE2").is_empty() && count.is_empty() {
            return Err("no angle".into());
        }
        let len = |v: Vec<(String, f64)>| v.into_iter().map(|(c, x)| (c, self.um(x))).collect();
        Ok(ConvexSpec { angle: [get("ANGLE1"), get("ANGLE2")], neighbour: [len(get("LENGTH1")), len(get("LENGTH2"))], own: len(get("WITH LENGTH")), count })
    }

    /// One expression (one parenthesis level, its groups evaluated as operands).
    pub(crate) fn expr(&mut self, its: &[Item]) -> Result<Value, String> {
        // a measurement with a layer's bare name in parentheses gives that layer's edges which are NOT measured
        // (a limit written as a sum is folded first, below, and comes back here)
        if its.iter().any(bare_group) && measurement(its).is_some() && !its.iter().any(|i| matches!(i, Item::Sym(_))) {
            return self.edge_directed(its).or_else(|e| self.of_nothing(its).ok_or(e));
        }
        let got = match self.expr_forms(its) {
            Err(e) if e.starts_with("form not run: ") && measurement(its).is_some() && (its.iter().any(|i| matches!(i, Item::Bracket(_))) || e.contains("outer edge layer")) && !e.contains("angled") => {
                match self.check_options(its)? {
                    Some(v) => Ok(v),
                    // its own reason where the form was read and only the layout stops it
                    None => self.edge_directed(its).map_err(|e2| if e2.contains("corner or non-parallel pair at the limit") { e2 } else { e }),
                }
            }
            Err(e) if e.starts_with("form not run: ") && check_head(its).is_some() => match self.check_options(its)? {
                Some(v) => Ok(v),
                None => match respelt(its, &self.sy.layers) {
                    Some(again) => self.respelt_again(&again, e),
                    None => Err(e),
                },
            },
            Err(e) if e.starts_with("form not run: ") => match respelt(its, &self.sy.layers) {
                Some(again) => self.respelt_again(&again, e),
                None => Err(e),
            },
            got => got,
        };
        let got = match got {
            Err(e) if e.starts_with("form not run: ") => self.of_nothing(its).ok_or(e),
            got => got,
        };
        // a form with no any-angle reading names itself beside the angled shapes it met (once, innermost)
        got.map_err(|e| if e.ends_with(ANGLED_FORM) { format!("{e}: {}", level_form(its)) } else { e })
    }

    /// The net of each polygon of an operand, in the order of [`components`].
    fn nets_by_shape(&mut self, o: &Item, form: &str) -> Result<Vec<usize>, String> {
        let v = self.value(o)?;
        let nets = self.nets()?;
        let from = match o {
            Item::Layer(n) => Some(n.clone()),
            Item::Group(g) => net_origin(g),
            _ => None,
        };
        let x = from.and_then(|x| self.origin_in(&x, &nets)).ok_or_else(|| format!("form not run: {form} of shapes whose nets are not known"))?;
        match self.pieces_of(v, &x, &nets)? {
            Some(SelNet::Tiles((_, _, net, _))) => Ok(net),
            _ => Err(format!("form not run: {form} with a shape not on one net")),
        }
    }

    /// `EXT A B < n ...` of every polygon of A with every one of B on its own, with the CONNECTED option read here. Two
    /// shapes that share area are not settled, unless CONNECTED leaves them out.
    fn each_pair(&mut self, its: &[Item], ops: &[&Item], form: &str) -> Result<Value, String> {
        let (a, b) = (as_poly(self.value(ops[0])?)?, as_poly(self.value(ops[1])?)?);
        let at = its.iter().position(|i| matches!(i, Item::Cmp(_))).expect("a measurement has a comparison");
        let d = its.get(at + 1).and_then(|i| self.num(i)).map(|v| self.um(v)).ok_or_else(|| format!("form not run: {form}"))?;
        // the words after the limit, less [NOT] CONNECTED
        let mut same = None;
        let mut rest: Vec<Item> = its[at..].to_vec();
        for i in &mut rest {
            if let Item::Words(w) = i {
                if let Some(k) = w.iter().position(|x| x == "CONNECTED") {
                    let not = k > 0 && w[k - 1] == "NOT";
                    same = Some(!not);
                    w.drain(k - usize::from(not)..=k);
                }
            }
        }
        rest.retain(|i| !matches!(i, Item::Words(w) if w.is_empty()));
        let polygons = |m: &Merged| -> Vec<Vec<Rect>> { components(m).iter().map(|c| c.iter().map(|&i| m.tiles[i]).collect()).collect() };
        let (pa, pb) = (polygons(&a), polygons(&b));
        let (na, nb) = if same.is_some() { (self.nets_by_shape(ops[0], form)?, self.nets_by_shape(ops[1], form)?) } else { (Vec::new(), Vec::new()) };
        let tiles: Vec<Rect> = pb.iter().flatten().copied().collect();
        let owner: Vec<usize> = pb.iter().enumerate().flat_map(|(k, g)| g.iter().map(move |_| k)).collect();
        let idx = RegionIndex::build(&tiles);
        let names = ["\u{1}a".to_string(), "\u{1}b".to_string()];
        let mut out: Vec<Marker> = Vec::new();
        let mut regions: Vec<Rect> = Vec::new();
        for (i, p) in pa.iter().enumerate() {
            let near: BTreeSet<usize> = p.iter().flat_map(|t| idx.overlaps(&grown(t, d as i32 + 1))).map(|k| owner[k as usize]).collect();
            for j in near {
                if same.is_some_and(|s| (na[i] == nb[j]) != s) {
                    continue;
                }
                if p.iter().any(|t| pb[j].iter().any(|u| t.x0.max(u.x0) < t.x1.min(u.x1) && t.y0.max(u.y0) < t.y1.min(u.y1))) {
                    return Err(format!("form not run: {form} with two shapes that overlap"));
                }
                for (n, g) in names.iter().zip([p, &pb[j]]) {
                    self.locals.insert(n.clone(), Vec::new());
                    self.local_memo.insert(n.clone(), Ok(Value::Poly(Arc::new(Merged::from_tiles(g)))));
                }
                let mut v = vec![Item::Words(vec!["EXT".into()]), Item::Layer(names[0].clone()), Item::Layer(names[1].clone())];
                v.extend(rest.iter().cloned());
                match self.expr(&v) {
                    Ok(Value::Results(r)) => out.extend(r.iter().cloned()),
                    Ok(v) => regions.extend(as_poly(v)?.tiles.iter().copied()),
                    Err(e) => return Err(e),
                }
            }
        }
        if rest.iter().any(|i| matches!(i, Item::Words(w) if w.iter().any(|x| x == "REGION"))) {
            return Ok(Value::Poly(Arc::new(Merged::from_tiles(&regions))));
        }
        Ok(Value::Results(Arc::new(out)))
    }

    /// A AND B NOT CONNECTED: where a polygon of A lies over one of B on another net.
    fn and_of_two_nets(&mut self, ops: &[&Item], form: &str) -> Result<Value, String> {
        if ops.iter().any(|o| self.is_empty(o)) {
            return Ok(Value::Poly(Arc::new(Merged::from_tiles(&[]))));
        }
        let nets = self.nets()?;
        let mut sides: Vec<NetLayer> = Vec::new();
        for o in ops {
            let Item::Layer(n) = o else { return Err(format!("form not run: {form} of an expression")) };
            sides.push(match nets.layers.get(n) {
                Some(x) => x.clone(),
                None => match self.selected_net_layer(n, &nets)? {
                    Some(SelNet::Tiles(x)) => x,
                    _ => return Err(nets.absent(form, n)),
                },
            });
        }
        let [(a, _, anet, aof), (b, _, bnet, bof)] = &sides[..] else { return Err(format!("form not run: {form}")) };
        let mut out = Vec::new();
        for (t, &i) in a.tiles.iter().zip(aof) {
            for k in b.idx.overlaps(t) {
                let u = &b.tiles[k as usize];
                if anet[i] != bnet[bof[k as usize]] {
                    let q = Rect { x0: t.x0.max(u.x0), y0: t.y0.max(u.y0), x1: t.x1.min(u.x1), y1: t.y1.min(u.y1) };
                    if q.x0 < q.x1 && q.y0 < q.y1 {
                        out.push(q);
                    }
                }
            }
        }
        Ok(Value::Poly(Arc::new(Merged::from_tiles(&out))))
    }

    /// DENSITY A [B ...] [expression of their AREAs] cmp n with no window, the expression before the comparison or
    /// after it: the whole layout is one window, given where the limit is met. An expression that divides by zero is
    /// not kept, as in `density_by_polygon`.
    fn density_of_all(&mut self, its: &[Item], form: &str) -> Result<Value, String> {
        let no = || format!("form not run: {form}");
        let (names, e, cmp, lim) = match its {
            [_, ls @ .., Item::Bracket(e), Item::Cmp(c), lim] | [_, ls @ .., Item::Cmp(c), lim, Item::Bracket(e)] => (ls, e, c, self.num(lim).ok_or_else(no)?),
            _ => return Err(no()),
        };
        let mut areas: HashMap<&str, f64> = HashMap::new();
        for l in names {
            let Item::Layer(n) = l else { return Err(no()) };
            let m = self.poly(l)?;
            areas.insert(n, m.tiles.iter().map(area).sum::<i64>() as f64 / (self.per_um * self.per_um));
        }
        let get = |f: &str, l: &str| match areas.get(l) {
            Some(a) if f == "AREA" => Ok(*a),
            _ => Err(format!("reading {f}({l})")),
        };
        let v = match ratio_expr(e, &get) {
            Err(why) if why == ZERO_OVER_ZERO || why == OVER_ZERO => return Ok(Value::Poly(Arc::new(Merged::from_tiles(&[])))),
            r => r.map_err(|w| format!("form not run: {form} ({w})"))?,
        };
        if compare_f((v * 1e9).round() / 1e9, cmp, lim) {
            return self.expr(&[Item::Words(vec!["EXTENT".into()])]);
        }
        Ok(Value::Poly(Arc::new(Merged::from_tiles(&[]))))
    }

    /// DENSITY A [B ...] [\[expression\]] cmp n WINDOW w STEP s BACKUP INSIDE OF LAYER L BY POLYGON, the options in any order:
    /// each polygon of L has its own windows, from its lower left, the last ones moved back to end on it. The value of a
    /// window is the expression of the layers' areas in it (`AREA()` the window's own), or with no expression the share
    /// of the one layer. A window whose expression divides by zero is not kept, under either comparison: decks leave
    /// out windows that way (`/ !AREA(exempt)`). Without BY POLYGON the same, for an L of one polygon. Not run: a polygon
    /// of L that is no rectangle, or smaller than a window.
    fn density_by_polygon(&mut self, its: &[Item], form: &str) -> Result<Value, String> {
        let no = |why: &str| format!("form not run: {form}{why}");
        let cmp_at = its.iter().position(|i| matches!(i, Item::Cmp(_))).ok_or_else(|| no(""))?;
        let (Item::Cmp(cmp), Some(lim)) = (&its[cmp_at], its.get(cmp_at + 1).and_then(|i| self.num(i))) else {
            return Err(no(""));
        };
        let (names, expr) = match &its[1..cmp_at] {
            [ls @ .., Item::Bracket(e)] => (ls, Some(e)),
            ls => (ls, None),
        };
        let names: Vec<&String> = names.iter().filter_map(|i| if let Item::Layer(n) = i { Some(n) } else { None }).collect();
        // each item before the comparison is DENSITY, a layer or the expression
        if names.len() + usize::from(expr.is_some()) + 1 != cmp_at || (expr.is_none() && names.len() != 1) || !["<", "<=", ">", ">="].contains(&cmp.as_str()) {
            return Err(no(""));
        }
        let (mut window, mut step, mut backup, mut by_polygon, mut inside) = (None, None, false, false, None);
        let mut rest = its[cmp_at + 2..].iter();
        while let Some(it) = rest.next() {
            let Item::Words(w) = it else { return Err(no("")) };
            let mut w: Vec<&str> = w.iter().map(String::as_str).collect();
            while !w.is_empty() {
                let used = match w[..] {
                    ["BACKUP", ..] => {
                        backup = true;
                        1
                    }
                    ["BY", "POLYGON", ..] => {
                        by_polygon = true;
                        2
                    }
                    ["WINDOW"] => {
                        window = rest.next().and_then(|i| self.num(i));
                        1
                    }
                    ["STEP"] => {
                        step = rest.next().and_then(|i| self.num(i));
                        1
                    }
                    ["INSIDE", "OF", "LAYER"] => {
                        inside = rest.next();
                        3
                    }
                    _ => return Err(no("")),
                };
                w.drain(..used);
            }
        }
        let (Some(window), Some(step), true, Some(inside)) = (window, step, backup, inside) else { return Err(no(" (window, step, BACKUP or boundary not read)")) };
        let (w, st) = (self.um(window) as i32, self.um(step) as i32);
        if w <= 0 || st <= 0 {
            return Err(no(" with no window"));
        }
        let bound = self.poly(inside)?;
        let mut kept = Vec::new();
        let layers = names.iter().map(|n| self.poly(&Item::Layer(n.to_string()))).collect::<Result<Vec<_>, _>>()?;
        let polygons = components(&bound);
        if !by_polygon && polygons.len() > 1 {
            return Err(no(" with a boundary of several polygons"));
        }
        for c in polygons {
            let [t] = c[..] else { return Err(no(" with a boundary that is not a rectangle")) };
            let b = bound.tiles[t];
            if b.x1 - b.x0 < w || b.y1 - b.y0 < w {
                return Err(no(" with a window larger than the boundary"));
            }
            let starts = |lo: i32, hi: i32| -> Vec<i32> { (lo..hi - w).step_by(st as usize).chain([hi - w]).collect() };
            let (xs, ys) = (starts(b.x0, b.x1), starts(b.y0, b.y1));
            let sums: Vec<AreaGrid> = layers.iter().map(|m| AreaGrid::new(m, &b, &xs, &ys, w)).collect();
            for &x in &xs {
                for &y in &ys {
                    let win = Rect { x0: x, y0: y, x1: x + w, y1: y + w };
                    let um2 = |a: i64| a as f64 / (self.per_um * self.per_um);
                    let get = |f: &str, l: &str| match (f, names.iter().position(|n| *n == l)) {
                        ("AREA", Some(k)) => Ok(um2(sums[k].of(&win))),
                        ("AREA", None) if l.is_empty() => Ok(um2(area(&win))),
                        _ => Err(format!("reading {f}({l})")),
                    };
                    let v = match expr {
                        Some(e) => match ratio_expr(e, &get) {
                            Err(why) if why == ZERO_OVER_ZERO || why == OVER_ZERO => continue,
                            r => r.map_err(|why| no(&format!(" ({why})")))?,
                        },
                        None => sums[0].of(&win) as f64 / area(&win) as f64,
                    };
                    if compare_f((v * 1e9).round() / 1e9, cmp, lim) {
                        kept.push(win);
                    }
                }
            }
        }
        Ok(Value::Poly(Arc::new(Merged::from_tiles(&kept))))
    }

    /// A measurement between two layers one of which holds nothing: no pair of edges under any option, so nothing;
    /// for a bare name in parentheses (the edges not measured), all of that layer's edges.
    fn of_nothing(&mut self, its: &[Item]) -> Option<Value> {
        let (_, ops) = measurement(its)?;
        let [a, b] = ops[..] else { return None };
        // ENC ... OUTSIDE ALSO would give a shape with nothing around it
        if its.iter().any(|i| matches!(i, Item::Words(w) if w.iter().any(|x| x == "OUTSIDE" || x == "OUT"))) {
            return None;
        }
        let inner = |i: &Item| if let Item::Bracket(g) = i { Item::Group(g.clone()) } else { i.clone() };
        if !self.is_empty(&inner(a)) && !self.is_empty(&inner(b)) {
            return None;
        }
        match [a, b].into_iter().find(|i| bare_group(i)) {
            Some(x) => self.edges(x).ok().map(|e| Value::Edges(Arc::new(e.to_vec()))),
            None if [a, b].iter().any(|i| matches!(i, Item::Bracket(_))) => Some(Value::Edges(Arc::new(Vec::new()))),
            None => Some(Value::Results(Arc::new(Vec::new()))),
        }
    }

    /// Whether an operation is asked for INSIDE OF a LAYER that holds nothing.
    fn empty_boundary(&mut self, its: &[Item]) -> bool {
        let at = its.iter().position(|i| matches!(i, Item::Words(w) if w.ends_with(&["INSIDE".into(), "OF".into(), "LAYER".into()])));
        at.and_then(|k| its.get(k + 1)).is_some_and(|l| self.is_empty(l))
    }

    /// WITH TEXT: see the form's place in [`Self::expr_forms`]. Its own function, as [`Self::holes_of`] is.
    fn with_text(&mut self, its: &[Item], form: &str) -> Result<Value, String> {
        let poly = |m: Merged| Ok(Value::Poly(Arc::new(m)));
        // NOT WITH TEXT: the polygons WITH TEXT would not keep
        let neg = form.starts_with("NOT ") || form.starts_with("L NOT ");
        let infix = form.starts_with("L ");
        let t_at = its.iter().position(|x| matches!(x, Item::Words(w) if w.iter().any(|y| y.eq_ignore_ascii_case("TEXT")))).expect("form has TEXT");
        let tl = its.iter().rposition(|x| matches!(x, Item::Layer(_))).ok_or_else(|| format!("form not run: {form}"))?;
        let target = if infix { &its[0] } else { its.get(t_at + 1).ok_or_else(|| format!("form not run: {form}"))? };
        let pat_from = if infix { t_at + 1 } else { t_at + 2 };
        if tl < pat_from {
            // no text layer named: the texts of the deck's own choice. Where no label of the layout matches,
            // none is found whichever those are
            let [Item::Str(pat)] = &its[pat_from..] else {
                return Err(format!("form not run: {form} with no text layer"));
            };
            let up = pat.to_ascii_uppercase();
            if self.texts.values().flatten().any(|(_, _, t)| text_matches(&up, &t.to_ascii_uppercase())) {
                return Err(format!("form not run: {form} with no text layer, and a label that matches"));
            }
            return if neg { self.value(target) } else { poly(Merged::from_tiles(&[])) };
        }
        let mut pat = String::new();
        for x in &its[pat_from..tl] {
            match x {
                Item::Str(v) => pat.push_str(v),
                Item::Sym(v) => pat.push_str(v),
                Item::Words(w) => pat.push_str(&w.join(" ")),
                Item::Layer(v) | Item::Var(v) => pat.push_str(v),
                Item::Num(v) => pat.push_str(&fmt_num(*v)),
                _ => return Err(format!("form not run: {form} with a text pattern not read")),
            }
        }
        let Item::Layer(tname) = &its[tl] else { return Err(format!("form not run: {form}")) };
        let srcs = self.text_map.get(tname).ok_or_else(|| format!("form not run: {form} with {tname} not a text layer"))?;
        // angled shapes: the label's point inside a polygon (exact), on its boundary not run
        if let Some(v) = self.angled_operands(&[target])? {
            let labels: Vec<(i32, i32, bool, bool)> = srcs
                .iter()
                .flat_map(|(l, t)| self.texts.get(&(*l, *t)).into_iter().flatten())
                .map(|(x, y, st)| (*x, *y, text_matches(&pat, st), text_matches(&pat.to_ascii_uppercase(), &st.to_ascii_uppercase())))
                .filter(|l| l.2 || l.3)
                .collect();
            return keep_angled(&v[0], |p| {
                let mut hit = (false, false);
                for &(x, y, exact, folded) in &labels {
                    match point_in_polygon(p, (x, y)) {
                        None => return Err(format!("form not run: {form} with a label on a polygon's boundary")),
                        Some(true) => {
                            hit.0 |= exact;
                            hit.1 |= folded;
                        }
                        Some(false) => {}
                    }
                }
                if hit.0 != hit.1 {
                    return Err(format!("form not run: {form} with a label matching only when letter case is ignored"));
                }
                Ok(hit.0 != neg)
            });
        }
        let a = self.poly(target)?;
        let comps = components(&a);
        let mut keep: Vec<Rect> = Vec::new();
        let mut hit = vec![(false, false); comps.len()];
        for (l, t) in srcs {
            for (x, y, st) in self.texts.get(&(*l, *t)).into_iter().flatten() {
                let (exact, folded) = (text_matches(&pat, st), text_matches(&pat.to_ascii_uppercase(), &st.to_ascii_uppercase()));
                if !exact && !folded {
                    continue;
                }
                for (j, c) in comps.iter().enumerate() {
                    let closed = c.iter().any(|&i| {
                        let r = a.tiles[i];
                        r.x0 <= *x && *x <= r.x1 && r.y0 <= *y && *y <= r.y1
                    });
                    let open = c.iter().any(|&i| {
                        let r = a.tiles[i];
                        r.x0 < *x && *x < r.x1 && r.y0 < *y && *y < r.y1
                    });
                    if closed && !open {
                        // on the boundary, or on a seam between two tiles of one polygon
                        let seam = c.iter().filter(|&&i| {
                            let r = a.tiles[i];
                            r.x0 <= *x && *x <= r.x1 && r.y0 <= *y && *y <= r.y1
                        }).count() > 1
                            && grow_point_inside(&a, c, *x, *y);
                        if !seam {
                            return Err(format!("form not run: {form} with a label on a polygon's boundary"));
                        }
                    }
                    if closed {
                        hit[j].0 |= exact;
                        hit[j].1 |= folded;
                    }
                }
            }
        }
        for (j, c) in comps.iter().enumerate() {
            if hit[j].0 != hit[j].1 {
                return Err(format!("form not run: {form} with a label matching only when letter case is ignored"));
            }
            if hit[j].0 != neg {
                keep.extend(c.iter().map(|&i| a.tiles[i]));
            }
        }
        poly(Merged::from_tiles(&keep))
    }

    /// HOLES L, with INNER, EMPTY or an area: see the form's place in [`Self::expr_forms`]. Its own function: that
    /// one calls itself per level of nesting, and what is declared in it is paid for at every level.
    fn holes_of(&mut self, form: &str, ops: &[&Item], nums: &[f64]) -> Result<Value, String> {
        // EMPTY (holes holding no shape of L) agrees with every hole run here: a hole holding an island is
        // not run anyway
        let lim = nums.first().map_or(0, |n| (n * self.per_um * self.per_um).round() as i64);
        let lim2 = nums.first().map_or(0, |n| (2.0 * n * self.per_um * self.per_um).round() as i64);
        let cmp = if nums.is_empty() { ">=" } else { form.split(' ').nth(2).expect("the form has a comparison") };
        // angled shapes: each hole ring of the exact polygons, its area compared doubled (half units exact)
        // a hole holding an island of L: by the reading in force, `Some(less the island)` to keep it, `None` to
        // leave it out (EMPTY always does), an error when no reading is in force or an area is asked for
        let reading = self.holes;
        let (inner, empty) = (form.contains("INNER"), form.contains("EMPTY") || ops.len() > 1);
        let island = |nested: bool| -> Result<Option<bool>, String> {
            match reading {
                Some(h) if nums.is_empty() => Ok((!empty && !(inner && nested)).then_some(h.less_island)),
                _ => Err(format!("form not run: {form} (a hole holds an island of the layer)")),
            }
        };
        if let Some(v) = self.angled_operands(&ops[..1])? {
            let mut kept: Vec<Polygon> = Vec::new();
            let all: Vec<Polygon> = v[0]
                .iter()
                .flat_map(|p| &p.holes)
                .map(|h| Polygon { hull: h.iter().rev().copied().collect(), holes: Vec::new() })
                .collect();
            for hp in &all {
                let one = std::slice::from_ref(hp);
                if !ba::boolean_polygons(one, &v[0], Op::And).map_err(refused)?.is_empty() {
                    self.holes_met = true;
                    let mut nested = false;
                    for q in all.iter().filter(|q| area2(q) < area2(hp)) {
                        nested |= !ba::boolean_polygons(one, std::slice::from_ref(q), Op::And).map_err(refused)?.is_empty();
                    }
                    match island(nested)? {
                        None => {}
                        Some(false) => kept.push(hp.clone()),
                        Some(true) => kept.extend(ba::boolean_polygons(one, &v[0], Op::Not).map_err(refused)?),
                    }
                } else if compare(area2(hp), cmp, lim2) {
                    kept.push(hp.clone());
                }
            }
            return Ok(angled_value(kept));
        }
        let a = self.poly(ops[0])?;
        let mut kept: Vec<Vec<(i32, i32)>> = Vec::new();
        let mut all: Vec<(Vec<(i32, i32)>, i64)> = Vec::new();
        for ring in a.rings() {
            let pts: Vec<(i32, i32)> = ring.iter().map(|e| e.a).collect();
            let twice: i64 = (0..pts.len())
                .map(|k| {
                    let (p, q) = (pts[k], pts[(k + 1) % pts.len()]);
                    i64::from(p.0) * i64::from(q.1) - i64::from(q.0) * i64::from(p.1)
                })
                .sum();
            if twice < 0 {
                all.push((pts, -twice)); // an outer ring, the solid on its left, runs counter-clockwise: over 0
            }
        }
        for (pts, twice) in &all {
            let hole = Merged::new(std::slice::from_ref(pts));
            if !boolean::boolean(&hole.tiles, &a.tiles, Op::And).is_empty() {
                self.holes_met = true;
                let nested = all.iter().any(|(q, t)| {
                    t < twice && !boolean::boolean(&hole.tiles, &Merged::new(std::slice::from_ref(q)).tiles, Op::And).is_empty()
                });
                match island(nested)? {
                    None => {}
                    Some(false) => kept.push(pts.clone()),
                    Some(true) => kept.extend(
                        boolean::boolean(&hole.tiles, &a.tiles, Op::Not)
                            .iter()
                            .map(|t| vec![(t.x0, t.y0), (t.x1, t.y0), (t.x1, t.y1), (t.x0, t.y1)]),
                    ),
                }
            } else if compare(twice / 2, cmp, lim) {
                kept.push(pts.clone());
            }
        }
        Ok(Value::Poly(Arc::new(Merged::new(&kept))))
    }

    fn expr_forms(&mut self, its: &[Item]) -> Result<Value, String> {
        // `NOT INTERACT A B ...` / `INTERACT A B ...`: the operation written first, the same as `A NOT INTERACT B ...`
        if let [Item::Words(w), a @ (Item::Layer(_) | Item::Group(_)), b @ (Item::Layer(_) | Item::Group(_)), rest @ ..] = its {
            if w.len() <= 2 && w.last().is_some_and(|x| x == "INTERACT") && (w.len() == 1 || w[0] == "NOT") {
                let mut v = vec![a.clone(), Item::Words(w.clone()), b.clone()];
                v.extend(rest.iter().cloned());
                return self.expr_forms(&v);
            }
        }
        // `A NET name...` / `A NOT NET name...`: the layer written first, the same as `NET A name...`
        if let [a @ (Item::Layer(_) | Item::Group(_)), Item::Words(w), rest @ ..] = its {
            let at = usize::from(w[0] == "NOT");
            if w.get(at).is_some_and(|x| x == "NET") && w.get(at + 1).is_none_or(|x| x != "AREA") {
                let mut v = vec![Item::Words(w[..=at].to_vec()), a.clone()];
                v.extend((w.len() > at + 1).then(|| Item::Words(w[at + 1..].to_vec())));
                v.extend(rest.iter().cloned());
                return self.expr_forms(&v);
            }
        }
        // `INSIDE EDGE A B`, `OUTSIDE EDGE`, `COIN EDGE`, `TOUCH EDGE` (and NOT): the operation written first, the same as `A INSIDE EDGE B`
        if let [Item::Words(w), a @ (Item::Layer(_) | Item::Group(_)), b @ (Item::Layer(_) | Item::Group(_))] = its {
            let k = w.join(" ");
            if ["INSIDE EDGE", "OUTSIDE EDGE", "COIN EDGE", "TOUCH EDGE"].contains(&k.strip_prefix("NOT ").unwrap_or(&k)) {
                return self.expr_forms(&[a.clone(), Item::Words(w.clone()), b.clone()]);
            }
        }
        // a parenthesised constant (`BY ( 1.5 + 0.01 )`) is its value
        if its.iter().any(|i| matches!(i, Item::Group(g) if self.constant(g).is_some())) {
            let v: Vec<Item> = its
                .iter()
                .map(|i| match i {
                    Item::Group(g) => self.constant(g).map_or_else(|| i.clone(), Item::Num),
                    _ => i.clone(),
                })
                .collect();
            return self.expr(&v);
        }
        // deck arithmetic on constants (`< 3 - 0.001`): a number, an operator, a number fold to one number, left
        // to right, `*` and `/` before `+` and `-`. A sign after a keyword (`BY - 0.01`) has no number before it.
        if its.windows(3).any(|w| self.num(&w[0]).is_some() && matches!(&w[1], Item::Sym(o) if ["+", "-", "*", "/"].contains(&o.as_str())) && self.num(&w[2]).is_some()) {
            let mut v: Vec<Item> = its.to_vec();
            for ops in [["*", "/"], ["+", "-"]] {
                let mut i = 0;
                while i + 2 < v.len() {
                    if let (Some(a), Item::Sym(o), Some(b)) = (self.num(&v[i]), &v[i + 1], self.num(&v[i + 2])) {
                        if ops.contains(&o.as_str()) {
                            let r = match o.as_str() {
                                "*" => a * b,
                                "/" if b != 0.0 => a / b,
                                "/" => return Err("form not run: division by zero in deck arithmetic".into()),
                                "+" => a + b,
                                _ => a - b,
                            };
                            // to a part in 1e9: 3 - 0.001 is 2.999, not its binary neighbour
                            v.splice(i..i + 3, [Item::Num((r * 1e9).round() / 1e9)]);
                            continue;
                        }
                    }
                    i += 1;
                }
            }
            return self.expr(&v);
        }
        // `a INT b ...` is the infix spelling of `INT a b ...`
        if let [a @ (Item::Layer(_) | Item::Group(_)), Item::Words(w), b @ (Item::Layer(_) | Item::Group(_)), rest @ ..] = its {
            if w.len() == 1 && w[0] == "INT" {
                let mut v = vec![Item::Words(w.clone()), a.clone(), b.clone()];
                v.extend(rest.iter().cloned());
                return self.expr(&v);
            }
        }
        let form = level_form(its);
        let ops: Vec<&Item> = its.iter().filter(|i| matches!(i, Item::Layer(_) | Item::Group(_))).collect();
        let nums: Vec<f64> = its.iter().filter_map(|i| self.num(i)).collect();
        let poly = |m: Merged| Ok(Value::Poly(Arc::new(m)));
        match form.as_str() {
            "L" => match its.first() {
                Some(Item::Layer(n)) => self.layer(n),
                Some(Item::Group(g)) => self.group(g),
                _ => Err("empty expression".into()),
            },
            // `NOT a b` is the prefix spelling of `a NOT b` (as `OR a b` is of `a OR b`, `AND a b` of `a AND b`,
            // `XOR a b` of `a XOR b`). XOR: the area in exactly one of the two.
            "L AND L" | "L NOT L" | "L OR L" | "NOT L L" | "AND L L" | "XOR L L" | "L XOR L" => {
                let op = match form.as_str() {
                    "L AND L" | "AND L L" => Op::And,
                    "L NOT L" | "NOT L L" => Op::Not,
                    "XOR L L" | "L XOR L" => Op::Xor,
                    _ => Op::Or,
                };
                if let Some(v) = self.angled_operands(&ops[..2])? {
                    return ba::boolean_polygons(&v[0], &v[1], op).map(angled_value).map_err(refused);
                }
                let (a, b) = (self.poly(ops[0])?, self.poly(ops[1])?);
                poly(Merged::from_tiles(&boolean::boolean(&a.tiles, &b.tiles, op)))
            }
            // PUSH places the same shapes lower in the cell hierarchy (LOCATE: guided by another layer). The layout is
            // read flat here, so the shapes are all there is.
            "COPY L" | "PUSH L" | "PUSH L LOCATE L" => match self.value(ops[0])? {
                v @ Value::Angled(_) => Ok(v),
                v => Ok(Value::Poly(as_poly(v)?)),
            },
            // MERGE a BY -d: no public source says what the negative distance does. A deck that derives its
            // transistors this way gives a distance many times their size, so it does not remove what is narrower: that
            // would leave none. Read as the merged layer itself (an interpretation, held by a cell library whose
            // transistor counts are known, stepped gates included).
            "MERGE L BY - n" => Ok(Value::Poly(self.poly(ops[0])?)),
            // the option written before the layer, the same as after it
            "HOLES INNER L" => self.expr_forms(&[Item::Words(vec!["HOLES".into()]), ops[0].clone(), Item::Words(vec!["INNER".into()])]),
            // EXPAND TEXT "t" layer BY d [PRIMARY ONLY]: a box d to each side of each label t of the layer (the decks
            // mark a net so; an interpretation of d). t may hold `?`, any run of characters, or be a variable that
            // lists names. The labels read are the top cell's own, so PRIMARY ONLY changes nothing. A label that is t
            // but for its letter case is not run.
            f if f.starts_with("EXPAND TEXT ") => {
                let [_, t, Item::Layer(tname), Item::Words(by), d, rest @ ..] = its else { return Err(format!("form not run: {form}")) };
                let primary = |r: &[Item]| r.is_empty() || matches!(r, [Item::Words(w)] if w[..] == ["PRIMARY", "ONLY"]);
                let (true, true, Some(d)) = (by[..] == ["BY"], primary(rest), self.num(d)) else { return Err(format!("form not run: {form}")) };
                // None: a variable whose value is neither a number nor names, so any label could be it
                let names: Option<Vec<String>> = match t {
                    Item::Str(v) => Some(vec![v.trim().to_string()]),
                    Item::Num(_) => self.num(t).map(|v| vec![fmt_num(v)]),
                    Item::Var(v) => self.num(t).map(|x| vec![fmt_num(x)]).or_else(|| self.name_lists.get(v).cloned()),
                    _ => return Err(format!("form not run: {form}")),
                };
                // a layer with no TEXTTYPE map: the labels on its layer number, of any type
                let on = |k: &(i16, i16)| match (self.text_map.get(tname), self.map.get(tname)) {
                    (Some(v), _) => v.contains(k),
                    (None, Some(v)) => v.iter().any(|(l, _)| *l == k.0),
                    _ => true,
                };
                let d = (d * self.per_um).round() as i32;
                let mut boxes: Vec<Rect> = Vec::new();
                for (x, y, v) in self.texts.iter().filter(|(k, _)| on(k)).flat_map(|(_, v)| v) {
                    let Some(names) = &names else { return Err(format!("form not run: {form} with a variable not read, and a label in the layout")) };
                    let (v, up) = (v.trim(), v.trim().to_ascii_uppercase());
                    if names.iter().any(|n| text_matches(n, v)) {
                        boxes.push(Rect { x0: x - d, y0: y - d, x1: x + d, y1: y + d });
                    } else if names.iter().any(|n| text_matches(&n.to_ascii_uppercase(), &up)) {
                        return Err(format!("form not run: {form} with a label of other letter case"));
                    }
                }
                poly(Merged::from_tiles(&boxes))
            }
            // the polygons with that many corners
            f if f.strip_prefix("VERTEX L ").is_some_and(|t| t.split(' ').enumerate().all(|(i, w)| if i % 2 == 0 { w != "n" } else { w == "n" }))
                && !nums.is_empty() =>
            {
                let cmps: Vec<&str> = f.split(' ').skip(2).step_by(2).collect();
                if cmps.len() != nums.len() || cmps.iter().any(|c| !["<", "<=", ">", ">=", "=="].contains(c)) {
                    return Err(format!("form not run: {form}"));
                }
                let a = self.poly(ops[0])?;
                let corners = |ts: &[Rect]| -> Vec<usize> { crate::layout::contour::trace_contours(ts).iter().map(|r| ring_corners(r)).collect() };
                for g in components(&a) {
                    if corners(&g.iter().map(|&i| a.tiles[i]).collect::<Vec<_>>()).len() != 1 {
                        return Err(format!("form not run: {form} on a polygon with a hole"));
                    }
                }
                poly(select(&a, |ts| cmps.iter().zip(&nums).all(|(c, n)| compare(corners(ts)[0] as i64, c, n.round() as i64))))
            }
            // a square of side n at the centre of each polygon's bounding box
            "EXTENTS L CENTERS n" => {
                let side = (nums[0] * self.per_um).round() as i32;
                let m = self.poly(ops[0])?;
                let mut sq = Vec::new();
                for k in every_polygon(&m) {
                    let Marker::Shape { rect: b, .. } = k else { continue };
                    let (x, y) = (b.x0 + b.x1 - side, b.y0 + b.y1 - side);
                    if side <= 0 || x % 2 != 0 || y % 2 != 0 {
                        return Err(format!("form not run: {form} with a square off the grid"));
                    }
                    sq.push(Rect::new(x / 2, y / 2, x / 2 + side, y / 2 + side));
                }
                poly(Merged::from_tiles(&sq))
            }
            // the box around everything the layout holds, mapped to a layer or not
            "EXTENT" => {
                let b = self.drawn.values().flatten().flatten().fold(None, |b: Option<(i32, i32, i32, i32)>, &(x, y)| {
                    Some(b.map_or((x, y, x, y), |(x0, y0, x1, y1)| (x0.min(x), y0.min(y), x1.max(x), y1.max(y))))
                });
                let r: Vec<Rect> = b.map(|(x0, y0, x1, y1)| Rect::new(x0, y0, x1, y1)).into_iter().collect();
                poly(Merged::from_tiles(&r))
            }
            // DFM COPY a b ...: the shapes of every layer named, on one layer (an edge layer is refused)
            f if (f.starts_with("OR L L") && f.split(' ').skip(1).all(|t| t == "L"))
                || (f.starts_with("DFM COPY L") && f.split(' ').skip(2).all(|t| t == "L")) =>
            {
                if let Some(v) = self.angled_operands(&ops)? {
                    let all: Vec<Polygon> = v.iter().flat_map(|p| p.iter().cloned()).collect();
                    return ba::boolean_polygons(&all, &[], Op::Or).map(angled_value).map_err(refused);
                }
                let mut tiles: Vec<Rect> = Vec::new();
                for o in &ops {
                    tiles.extend(self.poly(o)?.tiles.iter().copied());
                }
                poly(Merged::from_tiles(&tiles))
            }
            "L INTERACT L" | "L INTERACT L SINGULAR ALSO" | "L NOT INTERACT L" | "L NOT INTERACT L SINGULAR ALSO" => {
                let singular = form.ends_with("SINGULAR ALSO");
                let keep = !form.starts_with("L NOT");
                if let Some(v) = self.angled_operands(&ops[..2])? {
                    return select_angled(&v[0], &v[1], |a, near| {
                        let (edge, point) = contact_angled(a, near);
                        let hit = edge || (singular && point) || !ba::boolean_polygons(std::slice::from_ref(a), near, Op::And).map_err(refused)?.is_empty();
                        Ok(hit == keep)
                    });
                }
                if let Some(rs) = self.open_regions(ops[0])? {
                    let b = self.poly(ops[1])?;
                    let touches = |ts: &[Rect]| ts.iter().any(|t| contact(t, &b, singular));
                    let r = select_regions(&rs, |lo, hi| match (lo.is_some_and(touches), touches(hi)) {
                        (true, _) => Some(keep),
                        (false, false) => Some(!keep),
                        _ => None,
                    })?;
                    return Ok(Value::Regions(Arc::new(r)));
                }
                let (a, b) = (self.poly(ops[0])?, self.poly(ops[1])?);
                poly(select(&a, |ts| ts.iter().any(|t| contact(t, &b, singular)) == keep))
            }
            // NET AREA RATIO a ... g cmp v [ACCUMULATE [prior]] [[ expr ]]: per net (CONNECT as this statement sees
            // it) holding g, the expression over the areas and perimeters of the listed layers' polygons on the
            // net (default AREA(a) / AREA(g) for two layers), plus, with ACCUMULATE prior, the value the prior
            // output gave the net's gates; the first layer's polygons of each net meeting the constraint are the
            // output. With ACCUMULATE the value is kept per gate polygon for a later ACCUMULATE to add.
            f if f.starts_with("NET AREA RATIO") && !f.starts_with("NET AREA RATIO PRINT") => self.net_area_ratio(its, &form),
            f if f.starts_with("NET L ") || f.starts_with("NOT NET L ") => self.on_named_nets(its, &form),
            f if ["PATHCHK POWER L POWERNAME", "PATHCHK POWER POWERNAME", "PATHCHK POWER PORTS ALSO L POWERNAME", "PATHCHK POWER PORTS ALSO POWERNAME"].iter().any(|h| f.starts_with(h)) => self.no_path_to(its, &form),
            f if f.ends_with(" n BY NET") && (f.starts_with("L INTERACT L ") || f.starts_with("L NOT INTERACT L ")) => self.interact_nets(its, &form),
            // NET AREA a cmp v: the polygons of a whose net holds an area of a meeting the constraint
            "NET AREA L > n" | "NET AREA L >= n" | "NET AREA L < n" | "NET AREA L <= n" | "NET AREA L == n" => {
                let name = match ops[0] {
                    Item::Layer(n) => n.clone(),
                    _ => return Err(format!("form not run: {form} on an expression")),
                };
                let nets = self.nets()?;
                let Some((m, ts, net, _)) = nets.layers.get(&name) else {
                    if nets.angled.contains_key(&name) {
                        return Err(nets.absent(&form, &name));
                    }
                    return Err(format!("form not run: {form} on {name}, not connected"));
                };
                let _ = m;
                let mut tot: HashMap<usize, i64> = HashMap::new();
                for (j, t) in ts.iter().enumerate() {
                    *tot.entry(net[j]).or_default() += t.iter().map(area).sum::<i64>();
                }
                let cmp = form.split(' ').nth(3).expect("the form has a comparison");
                let pu2 = self.per_um * self.per_um;
                let keep: Vec<Rect> = ts
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| compare_f(tot[&net[*j]] as f64 / pu2, cmp, nums[0]))
                    .flat_map(|(_, t)| t.iter().copied())
                    .collect();
                poly(Merged::from_tiles(&keep))
            }
            // EXTENT DRAWN ORIGINAL | layers [IGNORE layers]: the bounding box of the drawn shapes, of every layer
            // (ORIGINAL) or of the layers named, less those after IGNORE. Whether ORIGINAL takes in layers the deck
            // never declares is not settled: run when the box is the same either way.
            f if f.starts_with("EXTENT DRAWN") => {
                let (mut named, mut ignore, mut original, mut after) = (Vec::new(), Vec::new(), false, false);
                for it in its {
                    match it {
                        Item::Words(w) => {
                            for x in w {
                                match x.as_str() {
                                    "EXTENT" | "DRAWN" => {}
                                    "ORIGINAL" => original = true,
                                    "IGNORE" => after = true,
                                    n if after => ignore.push(n.to_string()),
                                    n => named.push(n.to_string()),
                                }
                            }
                        }
                        Item::Layer(n) if after => ignore.push(n.clone()),
                        Item::Layer(n) => named.push(n.clone()),
                        _ => return Err(format!("form not run: {form}")),
                    }
                }
                let srcs = |names: &[String]| -> Result<Vec<(i16, Option<i16>)>, String> {
                    names.iter().try_fold(Vec::new(), |mut v, n| {
                        v.extend(self.map.get(n).ok_or_else(|| format!("form not run: {form} naming {n}, not a drawn layer"))?);
                        Ok(v)
                    })
                };
                let ign = srcs(&ignore)?;
                let hit = |k: &(i16, i16), v: &[(i16, Option<i16>)]| v.iter().any(|(l, d)| *l == k.0 && d.is_none_or(|d| d == k.1));
                let declared: Vec<(i16, Option<i16>)> = self.map.values().flatten().copied().collect();
                let boxes = |pick: &dyn Fn(&(i16, i16)) -> bool| -> Option<Rect> {
                    let mut bb: Option<Rect> = None;
                    for (_, ps) in self.drawn.iter().filter(|(k, _)| pick(k) && !hit(k, &ign)) {
                        for p in ps {
                            for &(x, y) in p {
                                bb = Some(bb.map_or(Rect { x0: x, y0: y, x1: x, y1: y }, |b| Rect {
                                    x0: b.x0.min(x),
                                    y0: b.y0.min(y),
                                    x1: b.x1.max(x),
                                    y1: b.y1.max(y),
                                }));
                            }
                        }
                    }
                    bb
                };
                let bb = if original {
                    let (all, decl) = (boxes(&|_| true), boxes(&|k| hit(k, &declared)));
                    if all != decl {
                        return Err(format!("form not run: {form} with shapes on undeclared layers widening the extent"));
                    }
                    all
                } else {
                    let v = srcs(&named)?;
                    boxes(&|k| hit(k, &v))
                };
                poly(Merged::from_tiles(&bb.filter(|b| b.x1 > b.x0 && b.y1 > b.y0).into_iter().collect::<Vec<_>>()))
            }
            // EXPAND EDGE E [INSIDE BY i] [OUTSIDE BY o] [EXTEND BY x]: each edge made a rectangle reaching i into
            // the shape it bounds and o out of it, lengthened by x at both ends; the union is a polygon layer.
            // CORNER FILL: at each point where two perpendicular edges of the layer meet, the square in the quadrant
            // facing neither edge, as deep as the expansion on that side: o x o at a convex corner (outside both),
            // i x i at a concave one (inside both). This is the reference flow's checker joining the expanded edges at
            // their corners (KLayout `extended(..., joined)`: a box gains 4 o^2, an L 5 o^2 outside and 1 i^2 inside).
            "EXPAND EDGE L OUTSIDE BY n" | "EXPAND EDGE L INSIDE BY n" | "EXPAND EDGE L INSIDE BY n OUTSIDE BY n"
            | "EXPAND EDGE L OUTSIDE BY n EXTEND BY n" | "EXPAND EDGE L INSIDE BY n EXTEND BY n"
            | "EXPAND EDGE L INSIDE BY n OUTSIDE BY n EXTEND BY n"
            | "EXPAND EDGE L OUTSIDE BY n CORNER FILL" | "EXPAND EDGE L INSIDE BY n CORNER FILL"
            | "EXPAND EDGE L INSIDE BY n OUTSIDE BY n CORNER FILL" => {
                let e = self.edges(ops[0])?;
                let words: Vec<&str> = form.split(' ').collect();
                let mut k = 0;
                let (mut inside, mut outside, mut extend) = (0i64, 0i64, 0i64);
                for (i, w) in words.iter().enumerate() {
                    if words.get(i + 1) == Some(&"BY") {
                        let v = self.um(nums[k]);
                        k += 1;
                        match *w {
                            "INSIDE" => inside = v,
                            "OUTSIDE" => outside = v,
                            _ => extend = v,
                        }
                    }
                }
                let (i, o, x) = (inside as i32, outside as i32, extend as i32);
                let rects: Vec<Rect> = e
                    .iter()
                    .filter_map(|e| {
                        let (ox, oy) = crate::drc::outward_edge(e);
                        let r = if e.axis() == Axis::Horizontal {
                            let (x0, x1) = (e.a.0.min(e.b.0) - x, e.a.0.max(e.b.0) + x);
                            let y = e.a.1;
                            if oy > 0 { Rect { x0, y0: y - i, x1, y1: y + o } } else { Rect { x0, y0: y - o, x1, y1: y + i } }
                        } else {
                            let (y0, y1) = (e.a.1.min(e.b.1) - x, e.a.1.max(e.b.1) + x);
                            let xx = e.a.0;
                            if ox > 0 { Rect { x0: xx - i, y0, x1: xx + o, y1 } } else { Rect { x0: xx - o, y0, x1: xx + i, y1 } }
                        };
                        (r.x1 > r.x0 && r.y1 > r.y0).then_some(r)
                    })
                    .collect();
                let mut rects = rects;
                if form.ends_with("CORNER FILL") {
                    rects.extend(corner_fill(&e, i, o).map_err(|why| format!("form not run: {form} {why}"))?);
                }
                poly(Merged::from_tiles(&boolean::boolean(&rects, &[], Op::Or)))
            }
            // ENCLOSE RECTANGLE A w l: the polygons of A that hold a w x l rectangle. Held orthogonally (either way
            // round) is a yes under every reading; ORTHOGONAL ONLY admits only that. Otherwise a rotated rectangle
            // may or may not count: a polygon that cannot hold one at any angle (narrower than w across x or y,
            // or a bounding-box diagonal shorter than l) is a no; any other is not settled and is not run.
            "ENCLOSE RECTANGLE L n n" | "ENCLOSE RECTANGLE L n n ORTHOGONAL ONLY" | "NOT ENCLOSE RECTANGLE L n n"
            | "NOT ENCLOSE RECTANGLE L n n ORTHOGONAL ONLY" => {
                let (w, l) = (self.um(nums[0]), self.um(nums[1]));
                let orth = form.ends_with("ORTHOGONAL ONLY");
                let want = !form.starts_with("NOT");
                // angled polygons: a yes where an orthogonal w x l rectangle placed against the polygon's vertex
                // coordinates fits (exact containment), a no where none fits at any angle (box or area too
                // small); any other is not decided here and is not run
                if let Some(v) = self.angled_operands(&ops[..1])? {
                    return keep_angled(&v[0], |p| {
                        let fits = holds_rect_angled(p, w, l)? || holds_rect_angled(p, l, w)?;
                        if !fits {
                            let bb = hull_box(p);
                            let (bw, bh) = (i64::from(bb.x1 - bb.x0), i64::from(bb.y1 - bb.y0));
                            let (s, g) = (w.min(l), w.max(l));
                            let cannot = bw.min(bh) < s || bw * bw + bh * bh < g * g || area2(p) < 2 * w * l;
                            if !cannot {
                                return Err(format!("form not run: {form} with an angled polygon whose holding the rectangle is not decided"));
                            }
                        }
                        Ok(fits == want)
                    });
                }
                let a = self.poly(ops[0])?;
                let mut keep: Vec<Rect> = Vec::new();
                for c in components(&a) {
                    let ts: Vec<Rect> = c.iter().map(|&i| a.tiles[i]).collect();
                    let fits = holds_rect(&ts, w, l) || holds_rect(&ts, l, w);
                    if !fits && !orth {
                        let bb = bbox_of(&ts).expect("a polygon has a tile");
                        let (bw, bh) = (i64::from(bb.x1 - bb.x0), i64::from(bb.y1 - bb.y0));
                        let (s, g) = (w.min(l), w.max(l));
                        if bw.min(bh) >= s && bw * bw + bh * bh >= g * g {
                            return Err(format!(
                                "form not run: {form} with a polygon holding the rectangle only if rotated (not settled)"
                            ));
                        }
                    }
                    if fits == want {
                        keep.extend(ts);
                    }
                }
                poly(Merged::from_tiles(&keep))
            }
            // TOUCH: polygons of A sharing part of an edge with B from outside, `== n` counting the B polygons so
            // touched. Whether a polygon that also overlaps B touches, and whether a corner point is a touch, is not
            // settled; a layout holding such a polygon is not run.
            "L TOUCH L" | "L NOT TOUCH L" | "TOUCH L L" | "L TOUCH L == n" | "L TOUCH L > n" | "L TOUCH L < n"
            | "L TOUCH L >= n" | "L TOUCH L <= n" => {
                if let Some(v) = self.angled_operands(&ops[..2])? {
                    let want = !form.starts_with("L NOT");
                    let cmp = form.split(' ').rev().nth(1).filter(|c| ["==", ">", "<", ">=", "<="].contains(c));
                    return keep_angled(&v[0], |p| {
                        let (n, ov, pt) = touch_counts(p, &v[1])?;
                        if ov && n > 0 {
                            return Err(format!("form not run: {form} with a polygon both overlapping and touching the other layer"));
                        }
                        if n == 0 && pt {
                            return Err(format!("form not run: {form} with a polygon meeting the other layer at a point only"));
                        }
                        Ok(cmp.map_or(n > 0, |c| compare(n, c, nums[0].round() as i64)) == want)
                    });
                }
                let (a, b) = (self.poly(ops[0])?, self.poly(ops[1])?);
                let bc = components(&b);
                let mut comp_of = vec![0usize; b.tiles.len()];
                for (k, c) in bc.iter().enumerate() {
                    for &i in c {
                        comp_of[i] = k;
                    }
                }
                let mut keep_tiles: Vec<Rect> = Vec::new();
                let want = !form.starts_with("L NOT");
                let cmp = form.split(' ').rev().nth(1).filter(|c| ["==", ">", "<", ">=", "<="].contains(c));
                for c in components(&a) {
                    let ts: Vec<Rect> = c.iter().map(|&i| a.tiles[i]).collect();
                    let (mut ov, mut pt) = (false, false);
                    let mut touched: BTreeSet<usize> = BTreeSet::new();
                    for t in &ts {
                        for j in b.idx.within(t, 1, None) {
                            let u = b.tiles[j as usize];
                            let ox = i64::from(t.x1.min(u.x1)) - i64::from(t.x0.max(u.x0));
                            let oy = i64::from(t.y1.min(u.y1)) - i64::from(t.y0.max(u.y0));
                            match (ox, oy) {
                                (x, y) if x > 0 && y > 0 => ov = true,
                                (0, 0) => pt = true,
                                (x, y) if x >= 0 && y >= 0 => {
                                    touched.insert(comp_of[j as usize]);
                                }
                                _ => {}
                            }
                        }
                    }
                    if ov && !touched.is_empty() {
                        return Err(format!("form not run: {form} with a polygon both overlapping and touching the other layer"));
                    }
                    if touched.is_empty() && pt {
                        return Err(format!("form not run: {form} with a polygon meeting the other layer at a corner point only"));
                    }
                    let n = touched.len() as i64;
                    let sel = match cmp {
                        Some(c) => compare(n, c, nums[0].round() as i64),
                        None => n > 0,
                    };
                    if sel == want {
                        keep_tiles.extend(ts);
                    }
                }
                poly(Merged::from_tiles(&keep_tiles))
            }
            // INTERACT cmp n: the polygons of A meeting (overlap or a shared edge part, as INTERACT reads contact)
            // a number of B polygons satisfying the constraint.
            "L INTERACT L == n" | "L INTERACT L > n" | "L INTERACT L < n" | "L INTERACT L >= n" | "L INTERACT L <= n"
            | "L NOT INTERACT L == n" => {
                // angled shapes: the polygons of B sharing area or a boundary run of positive length (a point
                // contact is not counted, as on orthogonal shapes), exactly
                if let Some(v) = self.angled_operands(&ops[..2])? {
                    let want = !form.starts_with("L NOT");
                    let cmp = form.split(' ').rev().nth(1).expect("the form ends in a comparison and n");
                    return keep_angled(&v[0], |p| {
                        let pb = hull_box(p);
                        let mut n = 0i64;
                        for q in v[1].iter().filter(|q| boxes_meet(&pb, &hull_box(q))) {
                            let ov = !ba::boolean_polygons(std::slice::from_ref(p), std::slice::from_ref(q), Op::And).map_err(refused)?.is_empty();
                            if ov || contact_angled(p, std::slice::from_ref(q)).0 {
                                n += 1;
                            }
                        }
                        Ok(compare(n, cmp, nums[0].round() as i64) == want)
                    });
                }
                let (a, b) = (self.poly(ops[0])?, self.poly(ops[1])?);
                let want = !form.starts_with("L NOT");
                let cmp = form.split(' ').rev().nth(1).expect("the form ends in a comparison and n");
                let mut comp_of = vec![0usize; b.tiles.len()];
                for (k, c) in components(&b).iter().enumerate() {
                    for &i in c {
                        comp_of[i] = k;
                    }
                }
                let mut keep: Vec<Rect> = Vec::new();
                for c in components(&a) {
                    let ts: Vec<Rect> = c.iter().map(|&i| a.tiles[i]).collect();
                    let mut met: BTreeSet<usize> = BTreeSet::new();
                    for t in &ts {
                        for j in b.idx.within(t, 1, None) {
                            let u = b.tiles[j as usize];
                            let ox = i64::from(t.x1.min(u.x1)) - i64::from(t.x0.max(u.x0));
                            let oy = i64::from(t.y1.min(u.y1)) - i64::from(t.y0.max(u.y0));
                            if ox >= 0 && oy >= 0 && (ox > 0 || oy > 0) {
                                met.insert(comp_of[j as usize]);
                            }
                        }
                    }
                    if compare(met.len() as i64, cmp, nums[0].round() as i64) == want {
                        keep.extend(ts);
                    }
                }
                poly(Merged::from_tiles(&keep))
            }
            // Only a corner-point contact: some tile meets the other layer at a point, none by overlap or edge.
            "L INTERACT L SINGULAR ONLY" => {
                let (a, b) = (self.poly(ops[0])?, self.poly(ops[1])?);
                poly(select(&a, |ts| {
                    ts.iter().any(|t| contact(t, &b, true)) && !ts.iter().any(|t| contact(t, &b, false))
                }))
            }
            // Decided only where no cell can qualify under any reading: W drawn, and none of it in the layout.
            "L INSIDE CELL s WITH LAYER L" | "L NOT INSIDE CELL s WITH LAYER L" => {
                let w = match ops[1] {
                    Item::Layer(n) => n.as_str(),
                    _ => return Err(format!("form not run: {form} with a WITH LAYER expression")),
                };
                match self.drawn_shapes(w) {
                    None => Err(format!("form not run: {form} with {w} not a drawn layer")),
                    Some(0) => {
                        let x = self.poly(ops[0])?;
                        if form.starts_with("L NOT") {
                            Ok(Value::Poly(x))
                        } else {
                            poly(Merged::new(&[]))
                        }
                    }
                    Some(k) => Err(format!(
                        "form not run: {form} with {w} in the layout ({k} shape(s)): which cells qualify depends on the hierarchy"
                    )),
                }
            }
            // WITH EDGE: the polygons of A with an edge of E lying on their boundary over a run of positive length, the
            // edge of E longer or not (decks take the corner pieces of line ends out so); `cmp n` counts those edges of E; NOT WITH EDGE the rest of A.
            "L WITH EDGE L" | "L NOT WITH EDGE L" | "L WITH EDGE L == n" | "L WITH EDGE L > n" | "L WITH EDGE L < n"
            | "L WITH EDGE L >= n" | "L WITH EDGE L <= n" => {
                if let Some(v) = self.angled_values(&ops[..2])? {
                    let want = !form.starts_with("L NOT");
                    let cmp = form.split(' ').rev().nth(1).filter(|c| ["==", ">", "<", ">=", "<="].contains(c));
                    let mut v = v.into_iter();
                    let pa = as_polygons(v.next().expect("two operands"))?;
                    let e = angled_edges(v.next().expect("two operands"))?;
                    let near = Near::new(&e, edge_box);
                    return keep_angled(&pa, |p| {
                        let bb = grown(&hull_box(p), 1);
                        let bnd: Vec<Edge> = angled_edges(Value::Angled(Arc::new(vec![p.clone()])))?.to_vec();
                        let n = near
                            .at(&bb)
                            .into_iter()
                            .filter(|x| {
                                let q = Rect { x0: x.a.0.min(x.b.0), y0: x.a.1.min(x.b.1), x1: x.a.0.max(x.b.0), y1: x.a.1.max(x.b.1) };
                                q.x0 <= bb.x1 && q.x1 >= bb.x0 && q.y0 <= bb.y1 && q.y1 >= bb.y0 && !coin_parts(x, &bnd).is_empty()
                            })
                            .count() as i64;
                        Ok(cmp.map_or(n > 0, |c| compare(n, c, nums[0].round() as i64)) == want)
                    });
                }
                let (a, e) = (self.poly(ops[0])?, self.edges(ops[1])?);
                let want = !form.starts_with("L NOT");
                let cmp = form.split(' ').rev().nth(1).filter(|c| ["==", ">", "<", ">=", "<="].contains(c));
                let mut keep: Vec<Rect> = Vec::new();
                // only the edges near a polygon are looked at: there are as many of either as the layout has gates
                let near = Near::new(&e, edge_box);
                for c in components(&a) {
                    let ts: Vec<Rect> = c.iter().map(|&i| a.tiles[i]).collect();
                    let bb = grown(&bbox_of(&ts).expect("a polygon has a tile"), 1);
                    let bnd = Merged::from_tiles(&ts).edges();
                    let n = near
                        .at(&bb)
                        .into_iter()
                        .filter(|x| {
                            let q = bbox_edge(x);
                            q.x0 <= bb.x1 && q.x1 >= bb.x0 && q.y0 <= bb.y1 && q.y1 >= bb.y0
                                && !edges_and(std::slice::from_ref(*x), &bnd).is_empty()
                        })
                        .count() as i64;
                    let sel = match cmp {
                        Some(k) => compare(n, k, nums[0].round() as i64),
                        None => n > 0,
                    };
                    if sel == want {
                        keep.extend(ts);
                    }
                }
                poly(Merged::from_tiles(&keep))
            }
            // ENCLOSE: the polygons of A wholly covering a polygon of B (B INSIDE A, read as INSIDE is); `cmp n`
            // counts the B polygons so held; NOT ENCLOSE the rest of A.
            "L ENCLOSE L" | "L NOT ENCLOSE L" | "L ENCLOSE L == n" | "L ENCLOSE L > n" | "L ENCLOSE L < n" | "L ENCLOSE L >= n"
            | "L ENCLOSE L <= n" => {
                if let Some(v) = self.angled_operands(&ops[..2])? {
                    let want = !form.starts_with("L NOT");
                    let cmp = form.split(' ').rev().nth(1).filter(|c| ["==", ">", "<", ">=", "<="].contains(c));
                    let near = Near::new(&v[1], hull_box);
                    return keep_angled(&v[0], |p| {
                        let bb = hull_box(p);
                        let mut n = 0i64;
                        for q in near.at(&bb) {
                            let qb = hull_box(q);
                            if qb.x0 >= bb.x0 && qb.x1 <= bb.x1 && qb.y0 >= bb.y0 && qb.y1 <= bb.y1
                                && ba::boolean_polygons(std::slice::from_ref(q), std::slice::from_ref(p), Op::Not).map_err(refused)?.is_empty()
                            {
                                n += 1;
                            }
                        }
                        Ok(cmp.map_or(n > 0, |c| compare(n, c, nums[0].round() as i64)) == want)
                    });
                }
                let (a, b) = (self.poly(ops[0])?, self.poly(ops[1])?);
                let want = !form.starts_with("L NOT");
                let cmp = form.split(' ').rev().nth(1).filter(|c| ["==", ">", "<", ">=", "<="].contains(c));
                let bs: Vec<(Rect, Vec<Rect>, i64)> = components(&b)
                    .into_iter()
                    .map(|c| {
                        let ts: Vec<Rect> = c.iter().map(|&i| b.tiles[i]).collect();
                        (bbox_of(&ts).expect("a polygon has a tile"), ts.clone(), ts.iter().map(area).sum())
                    })
                    .collect();
                let mut keep: Vec<Rect> = Vec::new();
                // only those near a polygon are looked at: there may be as many of either as the layout has vias
                let near = Near::new(&bs, |q| q.0);
                for c in components(&a) {
                    let ts: Vec<Rect> = c.iter().map(|&i| a.tiles[i]).collect();
                    let bb = bbox_of(&ts).expect("a polygon has a tile");
                    let m = Merged::from_tiles(&ts);
                    let n = near
                        .at(&bb)
                        .into_iter()
                        .filter(|(q, bts, ar)| {
                            q.x0 >= bb.x0 && q.x1 <= bb.x1 && q.y0 >= bb.y0 && q.y1 <= bb.y1
                                && bts.iter().map(|t| shared(t, &m)).sum::<i64>() == *ar
                        })
                        .count() as i64;
                    let sel = match cmp {
                        Some(k) => compare(n, k, nums[0].round() as i64),
                        None => n > 0,
                    };
                    if sel == want {
                        keep.extend(ts);
                    }
                }
                poly(Merged::from_tiles(&keep))
            }
            "L INSIDE L" | "L NOT INSIDE L" | "L OUTSIDE L" | "L NOT OUTSIDE L" => {
                let inside = form.contains("INSIDE");
                let neg = form.starts_with("L NOT");
                if let Some(v) = self.angled_operands(&ops[..2])? {
                    return select_angled(&v[0], &v[1], |a, near| {
                        let op = if inside { Op::Not } else { Op::And };
                        let rest = ba::boolean_polygons(std::slice::from_ref(a), near, op).map_err(refused)?;
                        Ok(rest.is_empty() != neg)
                    });
                }
                if let Some(rs) = self.open_regions(ops[0])? {
                    let b = self.poly(ops[1])?;
                    // INSIDE: wholly covered; OUTSIDE: no area in common
                    let holds = |ts: &[Rect]| {
                        let sh: i64 = ts.iter().map(|t| shared(t, &b)).sum();
                        if inside { sh == ts.iter().map(area).sum::<i64>() } else { sh == 0 }
                    };
                    let r = select_regions(&rs, |lo, hi| match (holds(hi), lo.map(holds)) {
                        // inside: hi covered settles yes, lo not covered settles no; outside the same way round
                        (true, _) if inside => Some(!neg),
                        (_, Some(false)) if inside => Some(neg),
                        (false, _) if !inside => Some(neg),
                        (_, Some(true)) if !inside => Some(!neg),
                        _ => None,
                    })?;
                    return Ok(Value::Regions(Arc::new(r)));
                }
                let (a, b) = (self.poly(ops[0])?, self.poly(ops[1])?);
                poly(select(&a, |ts| {
                    let sh: i64 = ts.iter().map(|t| shared(t, &b)).sum();
                    let ar: i64 = ts.iter().map(area).sum();
                    let r = if inside { sh == ar } else { sh == 0 };
                    r != neg
                }))
            }
            _ if check_head(its).is_some_and(|(h, o)| {
                (h.starts_with("EXT ") || h.starts_with("INT ")) && h.ends_with(" == n") && o == ["REGION"]
            }) && measurement(its).is_some() =>
            {
                self.exact_euclidean_region(its)
            }
            _ if its.iter().any(|i| matches!(i, Item::Words(w) if w.iter().any(|x| x == "OPPOSITE")))
                // an operand not recognised as a layer (its name in other capitals) must not leave a check of one layer
                && measurement(its).is_some()
                && check_head(its).is_some_and(|(h, o)| {
                    (h.starts_with("EXT ") || h.starts_with("INT "))
                        && o.iter().all(|x| {
                            ["OPPOSITE", "EXTENDED", "SYMMETRIC", "ABUT < 90", "MEASURE", "ALL"].contains(&x.as_str())
                                // REGION with `== d`: no other path measures exactly d
                                || (x == "REGION" && h.ends_with("== n"))
                                || x.starts_with("PROJ >= ")
                                || x.starts_with("PROJ > ")
                                || x.parse::<f64>().is_ok()
                        })
                }) =>
            {
                self.opposite(its)
            }
            _ if check_head(its).is_some_and(|(h, _)| {
                ["EXT L < n", "EXT L L < n", "INT L < n", "INT L L < n", "L ENC L < n", "ENC L L < n"].contains(&h.as_str())
                    || ["EXT L <= n", "EXT L L <= n", "INT L <= n", "INT L L <= n", "L ENC L <= n", "ENC L L <= n"].contains(&h.as_str())
                    || ["EXT L > n < n", "EXT L L > n < n", "INT L > n < n", "INT L L > n < n", "ENC L L > n < n", "EXT L >= n < n", "EXT L L >= n < n", "INT L >= n < n", "INT L L >= n < n", "ENC L L >= n < n"]
                        .contains(&h.as_str())
            }) =>
            {
                let (head, mut opts) = check_head(its).expect("matched above");
                // `<= d`: the same measurement with a pair at exactly d taken in (an inclusive limit carried into
                // every distance comparison, rectilinear and any-angle)
                let incl = head.ends_with("<= n");
                // a range `> a < b` (or `>= a < b`): the pairs under b whose distance is over a (at least a).
                // ABUT > 0 < 90 on orthogonal shapes admits abutting edges at angle 0 only through... none: it
                // excludes angle 0, so it reads as ABUT < 90 less the distance-0 pairs, which a lower bound of 0 or
                // more drops anyway (a corner point-touch is distance 0 too, under either reading of SINGULAR).
                let range = head.contains(" > n < n") || head.contains(" >= n < n");
                let (lo, lo_incl) = if range { (nums[0], head.contains(">= n")) } else { (0.0, true) };
                // Shielding: EXT measures through a shape between the two (as the reference is read), ENC and INT here do not.
                // Under `> 0` a pair behind a shape has a nearer pair in range too, so zero/nonzero holds as for `< b`, unless
                // the nearer one touches (distance 0, dropped): that case is not run below. A lower bound over 0 is not run.
                if range && (lo_incl || lo != 0.0) {
                    return Err(format!("form not run: {head} with a lower bound over 0 (a pair the measurement shields may be in range)"));
                }
                let (head, nums): (String, Vec<f64>) = if range {
                    if let Some(p) = opts.iter().position(|o| o == "ABUT > 0 < 90") {
                        if lo_incl && lo == 0.0 {
                            return Err(format!("form not run: {head} with ABUT > 0 < 90 and a lower bound admitting 0"));
                        }
                        opts[p] = "ABUT < 90".into();
                    }
                    (head.replace(" >= n < n", " < n").replace(" > n < n", " < n"), nums[1..].to_vec())
                } else {
                    (head, nums.to_vec())
                };
                // ABUT < a with 0 < a <= 90: on orthogonal shapes two touching edges meet at 0 or 90 degrees only,
                // so every such limit keeps the pairs ABUT < 90 keeps (the decks write ABUT < 89 to waive the 89 to
                // 90 degree pairs of angled shapes)
                let mut abut_lim: Option<f64> = None;
                // ABUT > 0 < a (0 < a <= 90): touching pairs at an angle above 0 and under a. Edges of orthogonal
                // shapes touch at 0 or 90 degrees only, so none is kept: the check is the one without ABUT. At any
                // angle the pairs under a are kept less the collinear (angle 0) ones.
                let mut abut_over_zero = false;
                opts.retain(|o| {
                    let w: Vec<&str> = o.split(' ').collect();
                    let hit = w.len() == 5 && w[0] == "ABUT" && w[1] == ">" && w[3] == "<"
                        && w[2].parse::<f64>().is_ok_and(|v| v == 0.0)
                        && w[4].parse::<f64>().is_ok_and(|v| v > 0.0 && v <= 90.0);
                    if hit {
                        abut_over_zero = true;
                        abut_lim = w[4].parse::<f64>().ok();
                    }
                    !hit
                });
                for o in opts.iter_mut() {
                    if let Some(v) = o.strip_prefix("ABUT < ").and_then(|v| v.parse::<f64>().ok()).filter(|v| *v > 0.0 && *v <= 90.0) {
                        abut_lim = Some(v);
                        *o = "ABUT < 90".into();
                    }
                }
                let angled_opt = opts.iter().any(|o| o.starts_with("ANGLED"));
                let want = ["ABUT < 90", "SINGULAR"];
                // ABUT < 90 (every option set run here) takes in abutting edges, angle 0: two layers touching
                // along an edge (EXT); a shape on the boundary of the one around it (ENC) `within` reports
                // REGION: the output is the area of each measured pair, not the pair
                let region = opts.iter().any(|o| o == "REGION");
                // ANGLED < 1: pairs with no angled edge (read as a count of angled edges in the pair, or as a separate
                // constraint for angled pairs). Shapes here are orthogonal (a layer with an angled shape does not
                // run), so every pair qualifies under both readings and the option changes nothing.
                let mut have: Vec<String> = opts.into_iter().filter(|o| o != "REGION" && o != "ANGLED < 1").collect();
                // CONNECTED / NOT CONNECTED: only pairs whose two shapes are on one net / on different nets
                let mut conn_opt: Option<bool> = None;
                if let Some(p) = have.windows(2).position(|w| w[0] == "NOT" && w[1] == "CONNECTED") {
                    have.drain(p..p + 2);
                    conn_opt = Some(false);
                } else if let Some(p) = have.iter().position(|h| h == "CONNECTED") {
                    have.remove(p);
                    conn_opt = Some(true);
                }
                // SPACE / NOTCH (one-layer EXT, measured on the real tool): only pairs between two polygons / within one
                let poly_opt = take_space_notch(&mut have, &head, ops.len(), conn_opt.is_some())?;
                // PARA ONLY: only parallel pairs. With OPPOSITE every pair kept projects, so is parallel already.
                if have.iter().any(|h| h == "OPPOSITE") {
                    if let Some(p) = have.windows(2).position(|w| w[0] == "PARA" && w[1] == "ONLY") {
                        have.drain(p..p + 2);
                    }
                }
                // EXT and INT: SINGULAR and ABUT < 90 each add their own part (corner point-touches, abutting
                // edges), so either may be absent; ENC runs only with both, the set its measurement was proven with
                let enc = head.contains("ENC");
                // OPPOSITE: only pairs whose edges project onto each other, measured square across (a corner pair,
                // a corner point-touch among them, is not opposite)
                let opposite = have.iter().any(|h| h == "OPPOSITE");
                // PROJ >= p (EXT and INT): the pairs one of whose WHOLE edges projects onto the other over at least p,
                // the distance still measured as without it (Euclidean, or square across with OPPOSITE). This is the
                // reference flow's checker on the open-PDK decks (KLayout `projection_limits`, its default metric);
                // run by the any-angle measurement on every shape, orthogonal ones too
                let mut proj = 0;
                if let Some(k) = have.iter().position(|h| self.proj_limit(h).is_some()) {
                    match self.proj_limit(&have[k]) {
                        Some(Ok(p)) if !enc => proj = p,
                        _ => return Err(format!("form not run: {head} with options {{{}}}", have.join(", "))),
                    }
                    have.remove(k);
                }
                // SYMMETRIC without EXTENDED: it only says how an extension is shared between the two ends, so with no
                // extension it changes nothing, as the OPPOSITE path reads it (`opposite`)
                if !have.iter().any(|h| h == "EXTENDED") {
                    have.retain(|h| h != "SYMMETRIC");
                }
                // NOT PROJ: the pairs neither of whose whole edges projects onto the other by a unit (the complement
                // of PROJ > 0 over the same pairs: corner-to-corner pairs). Square across (OPPOSITE) keeps only
                // projecting pairs, so the two together keep none and are not run
                if let Some(p) = have.windows(2).position(|w| w[0] == "NOT" && w[1] == "PROJ") {
                    if enc || proj != 0 || opposite {
                        return Err(format!("form not run: {head} with options {{{}}}", have.join(", ")));
                    }
                    have.drain(p..p + 2);
                    proj = -1;
                }
                // CORNER TO CORNER: of those pairs, the ones nearest at an end of each edge (reading D4)
                if let Some(p) = have.windows(3).position(|w| w == ["CORNER", "TO", "CORNER"]) {
                    if enc || proj != 0 || opposite {
                        return Err(format!("form not run: {head} with options {{{}}}", have.join(", ")));
                    }
                    have.drain(p..p + 3);
                    proj = -2;
                }
                let mut u = have.clone();
                u.sort();
                u.dedup();
                let known = have.iter().all(|h| want.contains(&h.as_str()) || h == "OPPOSITE") && have.len() == u.len();
                // ENC takes in a shape on the boundary, as ABUT < 90 asks. Without ABUT the two differ only where the
                // shapes touch, so on orthogonal shapes it runs where nothing does (decided below on the pairs at
                // distance 0); without SINGULAR its corner point-touches are dropped below
                let no_abut = enc && known && !abut_over_zero && !have.iter().any(|h| h == "ABUT < 90");
                // EXT or INT with an option not read here, on an operand with no shapes: no pair exists to keep or
                // drop, so the result is empty under every reading of the option. ENC the same where its first
                // (inner) operand has no shapes: every enclosure pair needs an edge of it (an inner shape outside
                // the outer layer, OUTSIDE ALSO included, is still a shape of it).
                let enc_unread = enc && (!known || !have.iter().any(|h| h == "ABUT < 90"));
                if (!known && !enc) || enc_unread {
                    for o in if enc { &ops[..1] } else { &ops[..] } {
                        let empty = match self.value(o)? {
                            Value::Poly(m) => m.tiles.is_empty(),
                            Value::Angled(ps) => ps.is_empty(),
                            Value::Edges(e) | Value::AngledEdges(e) => e.is_empty(),
                            Value::Regions(r) => r.is_empty(),
                            Value::Results(_) => false,
                        };
                        if empty {
                            return Ok(if region { Value::Poly(Arc::new(Merged::from_tiles(&[]))) } else { Value::Results(Arc::new(Vec::new())) });
                        }
                    }
                }
                if !known || (enc && !no_abut && !have.iter().any(|h| h == "ABUT < 90")) {
                    return Err(format!("form not run: {head} with options {{{}}}", have.join(", ")));
                }
                let singular = have.iter().any(|h| h == "SINGULAR");
                let abut = have.iter().any(|h| h == "ABUT < 90");
                let form = head;
                // an edge-layer operand with no edges (diagonal edges selected from a Manhattan layout): every
                // measured pair needs one of its edges, so there are none, with or without REGION. An edge layer
                // holding edges is measured as the any-angle path measures one: each edge directed with the solid
                // of the shape it came from on its left, so its measured side is known (outside for EXT, inside for
                // INT), and nothing between a pair is tested against a shape the edge layer no longer has.
                let mut edge_layer = false;
                for o in &ops {
                    if let Ok(Value::Edges(e)) = self.value(o) {
                        if e.is_empty() {
                            return Ok(if region { Value::Regions(Arc::new(Vec::new())) } else { Value::Results(Arc::new(Vec::new())) });
                        }
                        edge_layer = true;
                    }
                }
                let d = self.um(nums[0]);
                // angled shapes or angled edges, or an edge layer: the any-angle measurement (exact), in the option
                // sets it has a reading for
                let angled_vals = self.angled_values(&ops)?;
                let any_angled = angled_vals.is_some();
                let vals = match angled_vals {
                    Some(v) => Some(v),
                    None if edge_layer || proj != 0 => Some(ops.iter().map(|o| self.value(o)).collect::<Result<Vec<Value>, String>>()?),
                    None => None,
                };
                if let Some(vals) = vals {
                    if no_abut {
                        return Err(format!("form not run: {form} without ABUT on angled shapes or an edge layer"));
                    }
                    let kind = if form.contains("ENC") {
                        any_measure::Kind::Enc
                    } else if form.starts_with("INT") {
                        any_measure::Kind::Int
                    } else {
                        any_measure::Kind::Ext
                    };
                    let on = if edge_layer { "on an edge layer" } else { "on angled shapes" };
                    let not_here = |what: &str| Err(format!("form not run: {form} {what} {on}"));
                    if range {
                        return not_here("with a range");
                    }
                    // ANGLED < 1 changes nothing where every edge is orthogonal (an edge layer of a Manhattan layout)
                    if angled_opt && any_angled {
                        return not_here("with ANGLED");
                    }
                    let operands: Vec<AnyOperand> = vals
                        .into_iter()
                        .map(|v| match v {
                            Value::Edges(e) | Value::AngledEdges(e) => Ok(AnyOperand::Edges(e.iter().map(|x| (x.a, x.b)).collect())),
                            v => as_polygons(v).map(AnyOperand::Polys),
                        })
                        .collect::<Result<_, _>>()?;
                    // ENC: an inner edge layer is measured (below, where it lies inside the outer layer); an outer
                    // edge layer is not (the enclosing side needs the outer shape)
                    if kind == any_measure::Kind::Enc && matches!(operands.get(1), Some(AnyOperand::Edges(_))) {
                        return not_here("with an outer edge layer");
                    }
                    if proj != 0 && (conn_opt.is_some() || (kind == any_measure::Kind::Int && operands.len() == 2)) {
                        return not_here("with PROJ and CONNECTED or two layers");
                    }
                    if poly_opt.is_some() {
                        return not_here("with SPACE or NOTCH");
                    }
                    let spec = any_measure::Spec { kind, d, abut: (abut || abut_over_zero).then_some(abut_lim.unwrap_or(90.0)), singular, opposite, incl, proj };
                    // CONNECTED / NOT CONNECTED: the net of each operand polygon, from the connectivity
                    let conn = match conn_opt {
                        Some(same) => {
                            let mut nets_of: Vec<Vec<usize>> = Vec::new();
                            for (o, op) in ops.iter().zip(&operands) {
                                let Item::Layer(name) = o else { return not_here("with CONNECTED on an expression") };
                                let AnyOperand::Polys(ps) = op else { return not_here("with CONNECTED on an edge layer") };
                                nets_of.push(self.polygon_nets(&form, name, ps)?);
                            }
                            Some((same, nets_of))
                        }
                        None => None,
                    };
                    // INT A B (as on orthogonal shapes): an edge of A and an edge of B across an overlap of the two; where
                    // A and B touch without overlapping it is not run
                    if kind == any_measure::Kind::Int && operands.len() == 2 {
                        let (Some(pa), Some(pb)) = (operands[0].polys(), operands[1].polys()) else { return not_here("on two layers with an edge layer") };
                        if conn.is_some() {
                            return not_here("with CONNECTED on two layers");
                        }
                        if touch_without_overlap(pa, pb)? {
                            return not_here("where the two layers touch without overlapping");
                        }
                        let o = ba::boolean_polygons(pa, pb, Op::And).map_err(refused)?;
                        return any_angle_check_between(&form, &spec, &operands, region, None, Some(&o), abut_over_zero);
                    }
                    return any_angle_check_between(&form, &spec, &operands, region, conn.as_ref(), None, abut_over_zero);
                }
                let a = self.poly(ops[0])?;
                // SINGULAR (in every option set run here) adds the corner point-touches, distance 0, which the
                // edge-pair measurement never reports. ENC's `within` already counts a corner point.
                let touches = |x: &Merged, y: &Merged| if singular { corner_touches(x, y) } else { Vec::new() };
                let r = if form.starts_with("INT") && ops.len() == 2 {
                    // INT A B: from an edge of A to an edge of B, insides facing, across an overlap of the two
                    // ([`internal_pairs`]). Touching without overlap (ABUT, SINGULAR) is not settled for two layers: not
                    // run where A and B touch outside each other.
                    let b = self.poly(ops[1])?;
                    // under a range `> 0` a touch (distance 0) is out of range under every reading
                    if !range && (!corner_touches(&a, &b).is_empty() || !abutting(&a.edges(), &b.edges()).is_empty()) {
                        return Err(format!("form not run: {form} where the two layers touch without overlapping"));
                    }
                    internal_pairs(&a, &b, d, incl)
                } else if form.starts_with("INT") {
                    let mut r = narrow_lim(&a, d, incl);
                    // Euclidean: the necks from corner to corner too
                    if !opposite {
                        r.extend(corner_widths(&a, d, incl));
                    }
                    r.extend(touches(&a, &a));
                    r
                } else if form.contains("ENC") {
                    // ENC A B: how far B extends past A, i.e. A within B by d
                    // `within` already reports a shape on the boundary of the one around it (zero enclosure)
                    // a shape nowhere near B is enclosed by nothing: no pair (OUTSIDE ALSO asks for those, and
                    // is not run here). A deck's `ENC BP ZG < d` would else fire on every layout without ZG
                    let b = self.poly(ops[1])?;
                    // a shape crossing B's edge is measured where it lies inside; the crossing is no pair of its own
                    // (a deck's `gate ENC diffusion < d` runs on gates that all cross the diffusion's edge)
                    let m = meeting(&a, &b);
                    let mut r = within_lim(&m, &b, d, incl);
                    r.retain(|x| !matches!(x, Marker::Edges { value: 0, .. } | Marker::Shape { value: 0, .. }));
                    let zero = |b: [i32; 4]| Marker::Edges { a: b, b, value: 0 };
                    let eb = b.edges();
                    // (distance 0, which only ABUT takes in)
                    for e in if abut { edges_and(&m.edges(), &eb) } else { Vec::new() } {
                        // on B's edge from inside: the solids on the same side
                        if eb.iter().any(|f| f.axis() == e.axis() && f.dir().0.signum() == e.dir().0.signum() && f.dir().1.signum() == e.dir().1.signum() && !edges_and(&[e], &[*f]).is_empty()) {
                            r.push(zero([e.a.0, e.a.1, e.b.0, e.b.1]));
                        }
                    }
                    if let (true, Some(x)) = (singular, bbox_of(&m.tiles)) {
                        let out = Merged::from_tiles(&boolean::boolean(&[grown(&x, 2)], &b.tiles, Op::Not));
                        r.extend(corner_touches(&m, &out));
                    }
                    r
                } else if ops.len() == 2 {
                    let b = self.poly(ops[1])?;
                    let mut r = ext_pairs_lim(&open_parts(&a, &b), &open_parts(&b, &a), d, incl, &a, &b, None, true);
                    r.extend(touches(&a, &b));
                    if abut {
                        r.extend(abutting(&a.edges(), &b.edges()));
                    }
                    r
                } else {
                    let e = a.edges();
                    let mut r = ext_pairs_lim(&e, &e, d, incl, &a, &a, None, true);
                    r.extend(touches(&a, &a));
                    r
                };
                let mut r = r;
                if enc && !singular {
                    r.retain(|m| !matches!(m, Marker::Edges { a, value: 0, .. } if a[0] == a[2] && a[1] == a[3]));
                }
                let zero = |m: &Marker| matches!(m, Marker::Edges { value: 0, .. } | Marker::Shape { value: 0, .. });
                // ENC under `> 0` with an inner edge on (or across) the outer edge: the touch is extension 0, out of
                // range. A pair behind it (to a farther edge of the outer layer, across its outside) is measured
                // or shielded depending on the reading (question 21): run where both readings give the same
                // verdict.
                if range && enc && r.iter().any(zero) {
                    let b = self.poly(ops[1])?;
                    let through = within_through(&meeting(&a, &b), &b, d, incl);
                    // shielded: a side-to-side pair whose strip leaves the outer layer is behind a nearer edge
                    let leaves = |m: &Marker| {
                        let Marker::Edges { a: sa, b: sb, .. } = m else { return false };
                        if !projecting(*sa, *sb) {
                            return false;
                        }
                        let (x0, x1) = (sa[0].min(sa[2]).max(sb[0].min(sb[2])), sa[0].max(sa[2]).min(sb[0].max(sb[2])));
                        let (y0, y1) = (sa[1].min(sa[3]).max(sb[1].min(sb[3])), sa[1].max(sa[3]).min(sb[1].max(sb[3])));
                        let strip = if sa[1] == sa[3] {
                            Rect { x0, y0: sa[1].min(sb[1]), x1, y1: sa[1].max(sb[1]) }
                        } else {
                            Rect { x0: sa[0].min(sb[0]), y0, x1: sa[0].max(sb[0]), y1 }
                        };
                        strip.x0 < strip.x1 && strip.y0 < strip.y1 && !boolean::boolean(&[strip], &b.tiles, Op::Not).is_empty()
                    };
                    r.retain(|m| !leaves(m));
                    if through.iter().any(|m| !zero(m)) != r.iter().any(|m| !zero(m)) {
                        return Err(format!("form not run: {form} with a range and a pair behind an inner edge on the outer edge (measured through it or not)"));
                    }
                } else if range && r.iter().any(zero) {
                    return Err(format!("form not run: {form} with a range and touching shapes (a pair behind them is not measured here)"));
                }
                if range {
                    let l = self.um(lo);
                    r.retain(|m| {
                        match m {
                            Marker::Edges { value, .. } | Marker::Shape { value, .. } => {
                                if lo_incl { *value >= l } else { *value > l }
                            }
                            _ => true,
                        }
                    });
                }
                if opposite {
                    r.retain(|m| match m {
                        // a stitch or abutting edges (value 0, one box) stay as they are
                        Marker::Edges { a, b, value } => (*value == 0 && a == b && (a[0] != a[2] || a[1] != a[3])) || projecting(*a, *b),
                        _ => true,
                    });
                }
                if let Some(same) = conn_opt {
                    let nets = self.nets()?;
                    // an expression's pieces take the net of the connected layer they came from
                    let names: Vec<String> = ops
                        .iter()
                        .map(|o| match o {
                            Item::Layer(n) => Ok(n.clone()),
                            _ => net_source(o, &|n| nets.layers.contains_key(n)).ok_or_else(|| format!("form not run: {form} CONNECTED on an expression, not a connected layer")),
                        })
                        .collect::<Result<_, _>>()?;
                    let (na, nb) = (names[0].clone(), names.last().expect("one operand or two").clone());
                    let mut kept = Vec::new();
                    for m in r {
                        if let Marker::Edges { a, b, value } = m {
                            if value == 0 && a == b {
                                return Err(format!("form not run: {form} CONNECTED on abutting or crossing shapes"));
                            }
                            if (nets.beside(&form, &na, a)? == nets.beside(&form, &nb, b)?) == same {
                                kept.push(m);
                            }
                        } else {
                            kept.push(m);
                        }
                    }
                    r = kept;
                }
                if let Some(same) = poly_opt {
                    r = self.pairs_by_polygon(&form, ops[0], r, same)?;
                }
                if region {
                    let rs = r
                        .iter()
                        .map(|m| match m {
                            Marker::Edges { a, b, value } => region_of(*a, *b, *value, d, opposite),
                            _ => Err("form not run: REGION of a result that is not an edge pair".to_string()),
                        })
                        .collect::<Result<Vec<Region>, String>>()?;
                    return Ok(Value::Regions(Arc::new(rs)));
                }
                Ok(Value::Results(Arc::new(r)))
            }
            // SIZE A BY d INSIDE OF B STEP s: grown s at a time, each step cut back to B, until d (the last step the
            // rest), so the growth follows B's inside. A shape of A reaching outside B (kept or cut at the first
            // step) is not settled and is not run.
            "SIZE L BY n INSIDE OF L STEP n" => {
                let (a, b) = (self.poly(ops[0])?, self.poly(ops[1])?);
                let (d, st) = (self.um(nums[0]), self.um(nums[1]));
                if st <= 0 || d < 0 {
                    return Err(format!("form not run: {form} with a step or size not over 0"));
                }
                if !boolean::boolean(&a.tiles, &b.tiles, Op::Not).is_empty() {
                    return Err(format!("form not run: {form} with a shape reaching outside the INSIDE OF layer"));
                }
                if d / st > 100_000 {
                    return Err(format!("form not run: {form} with more than 100000 steps"));
                }
                poly(grow_inside(&a, &b, d, st))
            }
            // GROW / SHRINK A LEFT BY a RIGHT BY b TOP BY c BOTTOM BY d (any of them, either operand order): the sides facing
            // that way moved out / in, so the shape swept over the box the distances span, or what is left of it. Angled
            // shapes have sides facing two ways, and are not run.
            f if side_moves(f).is_some() => {
                let sides = side_moves(f).expect("just matched");
                if self.angled_operands(&ops[..1])?.is_some() {
                    return Err(format!("form not run: angled shapes {ANGLED_FORM}"));
                }
                let mut by = [0i32; 4]; // left, bottom, right, top
                for (k, n) in sides.iter().zip(&nums) {
                    by[*k] = self.um(*n) as i32;
                }
                if by.iter().any(|d| *d < 0) {
                    return Err(format!("form not run: {form} by less than 0"));
                }
                let a = self.poly(ops[0])?;
                poly(if f.contains("GROW") { grow_sides(&a, by) } else { shrink_sides(&a, by) })
            }
            // `L SIZE BY n`: the layer written first, the same SIZE
            "SIZE L BY n" | "SIZE L BY - n" | "L SIZE BY n" | "L SIZE BY - n" => {
                let d = self.um(nums[0]) as i32;
                if let Some(v) = self.angled_operands(&ops[..1])? {
                    return Ok(angled_value(size_angled(&v[0], if form.ends_with("- n") { -d } else { d })?));
                }
                let a = self.poly(ops[0])?;
                poly(if form.ends_with("- n") { shrink(&a, d) } else { grow(&a, d) })
            }
            // TRUNCATE t (a reading, no reference text held): it limits how far an ACUTE corner is carried out by the
            // sizing, clipping it at t. Orthogonal shapes have no acute corner (each is 90 or 270 degrees, the same
            // after every orthogonal size step), so on them it is the SIZE without it. On angled shapes it would act,
            // and is not run.
            "SIZE L BY n TRUNCATE n" | "SIZE L BY n TRUNCATE n UNDEROVER" | "SIZE L BY n TRUNCATE n OVERUNDER" => {
                self.size_truncate(&form, ops[0], &nums)
            }
            // UNDEROVER: sized under by n, then over by n (a part narrower than 2n goes); OVERUNDER the other way
            // round (a gap narrower than 2n fills). Each step is the plain SIZE above.
            "SIZE L BY n UNDEROVER" | "SIZE L BY n OVERUNDER" => {
                let d = self.um(nums[0]) as i32;
                if let Some(v) = self.angled_operands(&ops[..1])? {
                    let s = if form.ends_with("UNDEROVER") { -d } else { d };
                    return Ok(angled_value(size_angled(&size_angled(&v[0], s)?, -s)?));
                }
                let a = self.poly(ops[0])?;
                poly(if form.ends_with("UNDEROVER") { grow(&shrink(&a, d), d) } else { shrink(&grow(&a, d), d) })
            }
            // LENGTH selects edges by their own length, and its result is an edge layer (so it can feed EXT, COIN
            // EDGE and the rest): on a polygon layer its boundary edges (maximal, a straight side is one edge), on an
            // edge layer each edge as that layer holds it. As a rule's output, one result per edge.
            // LENGTH with one comparison or a range (both bounds must hold)
            "LENGTH L < n" | "LENGTH L <= n" | "LENGTH L > n" | "LENGTH L >= n" | "LENGTH L == n" | "LENGTH L > n < n"
            | "LENGTH L >= n < n" | "LENGTH L > n <= n" | "LENGTH L >= n <= n" => {
                let a = self.edges(ops[0])?;
                let cmps: Vec<&str> = form.split(' ').filter(|w| ["<", "<=", ">", ">=", "=="].contains(w)).collect();
                let lims: Vec<i64> = nums.iter().map(|&n| self.um(n)).collect();
                let kept: Vec<Edge> =
                    a.iter().filter(|e| cmps.iter().zip(&lims).all(|(c, l)| compare(e.len(), c, *l))).cloned().collect();
                Ok(Value::Edges(Arc::new(kept)))
            }
            // AREA: the polygons whose area meets the constraint (one or two), compared in whole square database
            // units
            "AREA L < n" | "AREA L <= n" | "AREA L > n" | "AREA L >= n" | "AREA L == n" | "AREA L > n < n"
            | "AREA L >= n < n" | "AREA L > n <= n" | "AREA L >= n <= n" => {
                let cmps: Vec<&str> = form.split(' ').filter(|w| ["<", "<=", ">", ">=", "=="].contains(w)).collect();
                let lims: Vec<i64> = nums.iter().map(|n| (n * self.per_um * self.per_um).round() as i64).collect();
                if let Some(v) = self.angled_operands(&ops[..1])? {
                    // twice the area against twice the limit: an angled polygon's area can be a half unit
                    return select_angled(&v[0], &[], |a, _| Ok(cmps.iter().zip(&lims).all(|(c, l)| compare(area2(a), c, 2 * l))));
                }
                let a = self.poly(ops[0])?;
                poly(select(&a, |ts| {
                    let ar = ts.iter().map(area).sum::<i64>();
                    cmps.iter().zip(&lims).all(|(c, l)| compare(ar, c, *l))
                }))
            }
            // PERIMETER: the polygons whose perimeter (holes included) meets the constraint (one or two, `!=` too), in
            // whole database units. Angled shapes are not run: a perimeter of square roots has no exact comparison.
            f if perimeter_form(f) =>
            {
                self.perimeter_select(f, ops[0], &nums)
            }
            // Shapes are rectilinear here, so ORTHOGONAL ONLY (rectangles with orthogonal edges only) changes nothing.
            // RECTANGLE L ASPECT cmp r: the rectangles whose longer side over shorter side meets the comparison
            "RECTANGLE L ASPECT == n" | "RECTANGLE L ASPECT < n" | "RECTANGLE L ASPECT <= n" | "RECTANGLE L ASPECT > n"
            | "RECTANGLE L ASPECT >= n" | "NOT RECTANGLE L ASPECT == n" | "NOT RECTANGLE L ASPECT < n"
            | "NOT RECTANGLE L ASPECT <= n" | "NOT RECTANGLE L ASPECT > n" | "NOT RECTANGLE L ASPECT >= n" => {
                if self.angled_operands(&ops[..1])?.is_some() {
                    return Err(format!("form not run: angled shapes {ANGLED_FORM}"));
                }
                let a = self.poly(ops[0])?;
                let want = !form.starts_with("NOT");
                let cmp = form.split(' ').find(|w| ["<", "<=", ">", ">=", "=="].contains(w)).expect("the form has a comparison");
                poly(select(&a, |ts| {
                    let hit = is_rectangle(ts) && {
                        let bb = bbox_of(ts).expect("a polygon has a tile");
                        let (w, h) = (i64::from(bb.x1) - i64::from(bb.x0), i64::from(bb.y1) - i64::from(bb.y0));
                        compare_f(w.max(h) as f64 / w.min(h) as f64, cmp, nums[0])
                    };
                    hit == want
                }))
            }
            "RECTANGLE L" | "NOT RECTANGLE L" | "RECTANGLE L ORTHOGONAL ONLY" | "NOT RECTANGLE L ORTHOGONAL ONLY" => {
                if let Some(v) = self.angled_operands(&ops[..1])? {
                    let want = !form.starts_with("NOT");
                    let orth = form.ends_with("ORTHOGONAL ONLY");
                    return keep_angled(&v[0], |p| Ok(rect_sides(p, orth).is_some() == want));
                }
                let a = self.poly(ops[0])?;
                let want = !form.starts_with("NOT");
                poly(select(&a, |ts| is_rectangle(ts) == want))
            }
            // RECTANGLE L c1 a [BY c2 b]: a rectangle with one pair of sides meeting c1 and the other pair c2, whichever
            // way it lies. Settled by how rules use it: bars and clusters that lie both ways are sized by one RECTANGLE,
            // with the long side first in some rules and the short side first in others, so neither "across x, then
            // along y" nor "short, then long" is what they mean. Without BY one pair of sides meets c1: "the length is
            // a" on bars of another width; only == is run, whether other comparisons ask one pair or both is not settled.
            f if (f.starts_with("RECTANGLE L ") || f.starts_with("NOT RECTANGLE L ")) && sided(f).is_some() => {
                let (c1, c2) = sided(f).expect("just matched");
                let (l1, l2) = (self.um(nums[0]), c2.map(|_| self.um(nums[1])));
                let (want, orth) = (!f.starts_with("NOT"), f.ends_with("ORTHOGONAL ONLY"));
                // sides and limits squared: a tilted side need not be a whole length
                let meets = |x2: i64, y2: i64| {
                    compare(x2, c1, l1 * l1) && c2.zip(l2).is_none_or(|(c, l)| compare(y2, c, l * l))
                };
                let either = |x2: i64, y2: i64| meets(x2, y2) || meets(y2, x2);
                if let Some(v) = self.angled_operands(&ops[..1])? {
                    return keep_angled(&v[0], |p| Ok(rect_sides(p, orth).is_some_and(|(x2, y2, _)| either(x2, y2)) == want));
                }
                let a = self.poly(ops[0])?;
                poly(select(&a, |ts| {
                    let bb = bbox_of(ts).expect("a polygon has a tile");
                    let (w, h) = (i64::from(bb.x1) - i64::from(bb.x0), i64::from(bb.y1) - i64::from(bb.y0));
                    (is_rectangle(ts) && either(w * w, h * h)) == want
                }))
            }
            // WITH WIDTH (reading D3, mp-signoff-scope): `> w` is the wide PART of the union, an opening by a w
            // square (a strip exactly w wide is not wider); in whole DB units `>= w` is the opening by w - 1. The
            // narrow side is the rest of the union: `<= w` = union NOT (> w), `< w` = union NOT (>= w). Either
            // operand order. `==`: a rectangle is as wide as its short side, under every reading; a polygon that
            // holds no part w wide holds none; with any other polygon there is no settled reading and it does not run.
            "L WITH WIDTH == n" | "WITH WIDTH L == n" => {
                let w = self.um(nums[0]);
                let a = self.poly(ops[0])?;
                let wide = wide_part(&a, w - 1);
                if components(&a).iter().any(|g| {
                    let ts: Vec<Rect> = g.iter().map(|&i| a.tiles[i]).collect();
                    !is_rectangle(&ts) && !boolean::boolean(&ts, &wide.tiles, Op::And).is_empty()
                }) {
                    return Err(format!("form not run: {form} with a polygon that is not a rectangle and holds a part that wide"));
                }
                poly(select(&a, |ts| {
                    is_rectangle(ts) && bbox_of(ts).is_some_and(|b| i64::from((b.x1 - b.x0).min(b.y1 - b.y0)) == w)
                }))
            }
            "L WITH WIDTH > n" | "L WITH WIDTH >= n" | "L WITH WIDTH < n" | "L WITH WIDTH <= n" | "WITH WIDTH L > n"
            | "WITH WIDTH L >= n" | "WITH WIDTH L < n" | "WITH WIDTH L <= n" => {
                let w = self.um(nums[0]);
                let cmp = form.rsplit(' ').nth(1).expect("the form ends in a comparison and n");
                // angled shapes: how wide a part at an angle is (a square opening, an inscribed circle) is not
                // settled, so this runs only where every reading agrees: an angled polygon whose box is no wider
                // than w in one direction holds no part wider than w (none at least w when narrower than w)
                if let Some(v) = self.angled_operands(&ops[..1])? {
                    let strict = cmp == ">" || cmp == "<=";
                    let (mut rect, mut narrow) = (Vec::new(), Vec::new());
                    for p in v[0].iter() {
                        if ba::tiles_of(std::slice::from_ref(p)).is_some() {
                            rect.push(p.clone());
                            continue;
                        }
                        let b = hull_box(p);
                        let m = i64::from((b.x1 - b.x0).min(b.y1 - b.y0));
                        if (strict && m <= w) || (!strict && m < w) {
                            narrow.push(p.clone());
                        } else {
                            return Err(format!("form not run: {form} on an angled polygon {m} units across its box (width at an angle not settled)"));
                        }
                    }
                    let tiles = ba::tiles_of(&rect).expect("rectilinear polygons");
                    let a = Merged::from_tiles(&tiles);
                    let open = |w: i64| if w > 0 { wide_part(&a, w) } else { Merged::from_tiles(&a.tiles) };
                    let r = match cmp {
                        ">" => open(w),
                        ">=" => open(w - 1),
                        "<=" => Merged::from_tiles(&boolean::boolean(&a.tiles, &open(w).tiles, Op::Not)),
                        _ => Merged::from_tiles(&boolean::boolean(&a.tiles, &open(w - 1).tiles, Op::Not)),
                    };
                    let mut out = ba::polygons_of_rects(&r.tiles);
                    if cmp.starts_with('<') {
                        out.extend(narrow);
                    }
                    return Ok(angled_value(ba::boolean_polygons(&out, &[], Op::Or).map_err(refused)?));
                }
                let a = self.poly(ops[0])?;
                let open = |w: i64| if w > 0 { wide_part(&a, w) } else { Merged::from_tiles(&a.tiles) };
                poly(match cmp {
                    ">" => open(w),
                    ">=" => open(w - 1),
                    "<=" => Merged::from_tiles(&boolean::boolean(&a.tiles, &open(w).tiles, Op::Not)),
                    _ => Merged::from_tiles(&boolean::boolean(&a.tiles, &open(w - 1).tiles, Op::Not)),
                })
            }
            // DENSITY L cmp v [WINDOW w [STEP s] [BACKUP]] [INSIDE OF LAYER B] [PRINT file]: windows over a boundary,
            // each kept when the area of L inside it over the window's area meets the constraint; the kept windows
            // are the output. The boundary is the layout's extent (run only when shapes on undeclared layers do
            // not widen it), or with INSIDE OF LAYER the one rectangle of B (a B of other shapes is not run: per
            // shape or its extent is not settled). Without WINDOW the window is the boundary. Windows start at the
            // boundary's lower left, STEP apart (the window when absent); BACKUP moves a window running past the
            // boundary back to end on it. Not run: a window larger than the boundary, a window running past it
            // without BACKUP, GRADIENT and other options.
            // inside a layer with nothing in it (a block smaller than the window): no window to measure
            f if f.starts_with("DENSITY L ") && self.empty_boundary(its) => poly(Merged::from_tiles(&[])),
            f if f.starts_with("DENSITY L ") && (f.contains("BY POLYGON") || (f.contains(" [..] ") && f.contains("INSIDE OF LAYER"))) => self.density_by_polygon(its, &form),
            // no window: the whole layout is one
            f if f.strip_prefix("DENSITY ").is_some_and(|r| {
                let r = r.trim_start_matches("L ");
                ["<", "<=", ">", ">="].iter().any(|c| r == format!("[..] {c} n") || r == format!("{c} n [..]"))
            }) => self.density_of_all(its, &form),
            f if f.starts_with("DENSITY L ") => {
                let mut its2: Vec<Item> = Vec::new();
                let mut k = 0;
                while k < its.len() {
                    // PRINT file: a report the run writes, not part of the check
                    if let Item::Words(w) = &its[k] {
                        if let Some(i) = w.iter().position(|x| x.eq_ignore_ascii_case("PRINT")) {
                            let mut keep = w[..i].to_vec();
                            if i + 1 < w.len() {
                                keep.extend(w[i + 2..].iter().cloned());
                                k += 1;
                            } else {
                                k += 2;
                            }
                            if !keep.is_empty() {
                                its2.push(Item::Words(keep));
                            }
                            continue;
                        }
                    }
                    its2.push(its[k].clone());
                    k += 1;
                }
                let sig = signature(&its2);
                let cmp_at = sig.split(' ').nth(2).unwrap_or("").to_string();
                let num = |i: usize| -> Result<f64, String> {
                    its2.iter().filter_map(|x| self.num(x)).nth(i).ok_or_else(|| format!("form not run: {form}"))
                };
                let (window, step, backup, inside) = match sig.split_at(sig.find(" n").map_or(sig.len(), |i| i + 2)).1 {
                    "" => (None, None, false, None),
                    " WINDOW n STEP n BACKUP" => (Some(num(1)?), Some(num(2)?), true, None),
                    " WINDOW n STEP n" => (Some(num(1)?), Some(num(2)?), false, None),
                    " WINDOW n STEP n BACKUP INSIDE OF LAYER L" => (Some(num(1)?), Some(num(2)?), true, its2.iter().rev().find(|x| matches!(x, Item::Layer(_) | Item::Group(_)))),
                    _ => return Err(format!("form not run: {form}")),
                };
                if !["<", "<=", ">", ">="].contains(&cmp_at.as_str()) {
                    return Err(format!("form not run: {form}"));
                }
                let lim = num(0)?;
                // a layer with angled shapes: its area in a window from the exact AND with the window
                let angled_a = match self.value(ops[0])? {
                    Value::Angled(ps) => Some(ps),
                    _ => None,
                };
                let a = if angled_a.is_some() { Arc::new(Merged::from_tiles(&[])) } else { self.poly(ops[0])? };
                let bound = match inside {
                    Some(b) => {
                        let m = self.poly(b)?;
                        let cs = components(&m);
                        // an empty boundary layer: no area to window, no window under any reading
                        if cs.is_empty() {
                            return poly(Merged::from_tiles(&[]));
                        }
                        if cs.len() != 1 || cs[0].len() != 1 {
                            return Err(format!("form not run: {form} with INSIDE OF LAYER not one rectangle"));
                        }
                        m.tiles[cs[0][0]]
                    }
                    None => {
                        let declared: Vec<(i16, Option<i16>)> = self.map.values().flatten().copied().collect();
                        let hit = |k: &(i16, i16)| declared.iter().any(|(l, d)| *l == k.0 && d.is_none_or(|d| d == k.1));
                        let bb = |pick: &dyn Fn(&(i16, i16)) -> bool| -> Option<Rect> {
                            let pts = self.drawn.iter().filter(|(k, _)| pick(k)).flat_map(|(_, ps)| ps.iter().flatten());
                            pts.fold(None, |b: Option<Rect>, &(x, y)| {
                                Some(b.map_or(Rect { x0: x, y0: y, x1: x, y1: y }, |b| Rect { x0: b.x0.min(x), y0: b.y0.min(y), x1: b.x1.max(x), y1: b.y1.max(y) }))
                            })
                        };
                        let (all, decl) = (bb(&|_| true), bb(&hit));
                        if all != decl {
                            return Err(format!("form not run: {form} with shapes on undeclared layers widening the extent"));
                        }
                        match all {
                            Some(b) if b.x1 > b.x0 && b.y1 > b.y0 => b,
                            _ => return poly(Merged::from_tiles(&[])),
                        }
                    }
                };
                let (w, st) = match (window, step) {
                    (Some(w), Some(st)) => (self.um(w) as i32, self.um(st) as i32),
                    _ => (0, 0),
                };
                let starts = |lo: i32, hi: i32| -> Result<Vec<i32>, String> {
                    if w == 0 {
                        return Ok(vec![lo]);
                    }
                    if hi - lo < w || st <= 0 {
                        return Err(format!("form not run: {form} with a window larger than the boundary"));
                    }
                    let mut v = Vec::new();
                    let mut x = lo;
                    loop {
                        if x + w >= hi {
                            if x + w > hi {
                                if !backup {
                                    return Err(format!("form not run: {form} with a window past the boundary and no BACKUP"));
                                }
                                x = hi - w;
                            }
                            if v.last() != Some(&x) {
                                v.push(x);
                            }
                            break;
                        }
                        v.push(x);
                        x += st;
                    }
                    Ok(v)
                };
                let (xs, ys) = (starts(bound.x0, bound.x1)?, starts(bound.y0, bound.y1)?);
                let (ww, wh) = if w == 0 { (bound.x1 - bound.x0, bound.y1 - bound.y0) } else { (w, w) };
                let mut kept = Vec::new();
                for &x in &xs {
                    for &y in &ys {
                        let win = Rect { x0: x, y0: y, x1: x + ww, y1: y + wh };
                        if let Some(ps) = &angled_a {
                            let wp = [Polygon { hull: vec![(win.x0, win.y0), (win.x1, win.y0), (win.x1, win.y1), (win.x0, win.y1), (win.x0, win.y0)], holes: Vec::new() }];
                            let near: Vec<Polygon> = ps.iter().filter(|p| { let b = hull_box(p); b.x0 < win.x1 && win.x0 < b.x1 && b.y0 < win.y1 && win.y0 < b.y1 }).cloned().collect();
                            let a2: i64 = ba::boolean_polygons(&near, &wp, Op::And).map_err(refused)?.iter().map(area2).sum();
                            let d = a2 as f64 / (2.0 * ww as f64 * wh as f64);
                            if compare_f((d * 1e9).round() / 1e9, &cmp_at, lim) {
                                kept.push(win);
                            }
                            continue;
                        }
                        let inside: i64 = a
                            .idx
                            .overlaps(&win)
                            .into_iter()
                            .map(|i| {
                                let t = a.tiles[i as usize];
                                let (dx, dy) = ((t.x1.min(win.x1) - t.x0.max(win.x0)).max(0), (t.y1.min(win.y1) - t.y0.max(win.y0)).max(0));
                                dx as i64 * dy as i64
                            })
                            .sum();
                        let d = inside as f64 / (ww as f64 * wh as f64);
                        if compare_f((d * 1e9).round() / 1e9, &cmp_at, lim) {
                            kept.push(win);
                        }
                    }
                }
                poly(Merged::from_tiles(&kept))
            }
            // WITH TEXT: the polygons of L holding a label of the text layer whose string matches the pattern (`?`
            // any run of characters). A label on a polygon's boundary, or a match that depends on letter case (no
            // LAYOUT CASE setting read), is not run.
            f if f.starts_with("WITH TEXT L ") || f.starts_with("L WITH TEXT ") || f.starts_with("NOT WITH TEXT L ") || f.starts_with("L NOT WITH TEXT ") => {
                self.with_text(its, &form)
            }
            // STAMP A BY B: A's polygons, each with the net of the B polygons it overlaps (see `nets`)
            "STAMP L BY L" => match self.value(ops[0])? {
                v @ Value::Angled(_) => Ok(v),
                v => Ok(Value::Poly(as_poly(v)?)),
            },
            // DRAWN SKEW: the drawn edges that are neither orthogonal nor at 45 degrees. Run only where the layout
            // has none (an empty edge layer); a skew edge is not read here.
            "DRAWN SKEW" => {
                let skew = self.drawn.values().flatten().any(|p| {
                    (0..p.len()).any(|i| {
                        let (a, b) = (p[i], p[(i + 1) % p.len()]);
                        let (dx, dy) = ((b.0 - a.0).abs(), (b.1 - a.1).abs());
                        dx != 0 && dy != 0 && dx != dy
                    })
                });
                if skew {
                    return Err(format!("form not run: {form} on a layout with a skew edge"));
                }
                Ok(Value::Edges(Arc::new(Vec::new())))
            }
            // DFM COPY of an edge layer with EDGE: the same edges
            "DFM COPY L EDGE" => match self.value(ops[0])? {
                Value::Edges(e) => Ok(Value::Edges(e)),
                // a check or DFM result with nothing in it: no edge to copy
                Value::Results(r) if r.is_empty() => Ok(Value::Edges(Arc::new(Vec::new()))),
                _ => Err(format!("form not run: {form} of a layer other than an edge layer")),
            },
            // NOT ANGLE: the edges ANGLE would not keep
            f if f.starts_with("NOT ANGLE L ") => {
                let e = self.edges(ops[0])?;
                let mut v = its.to_vec();
                match v.first_mut() {
                    Some(Item::Words(w)) if w.len() > 1 && w[0] == "NOT" => {
                        w.remove(0);
                    }
                    Some(Item::Words(w)) if w.len() == 1 && w[0] == "NOT" => {
                        v.remove(0);
                    }
                    _ => return Err(format!("form not run: {form}")),
                }
                let Value::Edges(k) = self.expr(&v)? else { return Err(format!("form not run: {form}")) };
                Ok(Value::Edges(Arc::new(edges_left(&e, &k))))
            }
            // ANGLE: edges by their angle to the x axis (0..90). Shapes here are rectilinear (a layer with an angled
            // edge does not run), so an edge is 0 or 90.
            f if f.starts_with("ANGLE L ") => {
                let mut cons: Vec<(String, f64)> = Vec::new();
                let mut i = its.iter().position(|x| matches!(x, Item::Layer(_) | Item::Group(_))).expect("ANGLE L has an operand") + 1;
                while i < its.len() {
                    match (&its[i], its.get(i + 1).and_then(|x| self.num(x))) {
                        (Item::Cmp(c), Some(v)) if ["<", "<=", ">", ">=", "=="].contains(&c.as_str()) => cons.push((c.clone(), v)),
                        _ => return Err(format!("form not run: {form}")),
                    }
                    i += 2;
                }
                if let Some(v) = self.angled_values(&ops[..1])? {
                    let e = angled_edges(v.into_iter().next().expect("one operand"))?;
                    let mut keep = Vec::new();
                    for x in e.iter() {
                        let mut ok = true;
                        for (c, n) in &cons {
                            ok &= angle_holds(x, c, *n).ok_or_else(|| format!("form not run: {form} with {n} on an angled edge (exact at 0, 45 and 90 only)"))?;
                        }
                        if ok {
                            keep.push(*x);
                        }
                    }
                    return Ok(edges_value(keep));
                }
                let e = self.edges(ops[0])?;
                let angle = |e: &Edge| if e.axis() == Axis::Horizontal { 0.0 } else { 90.0 };
                let kept: Vec<Edge> = e.iter().filter(|x| cons.iter().all(|(c, v)| compare_f(angle(x), c, *v))).copied().collect();
                Ok(Value::Edges(Arc::new(kept)))
            }
            // HOLES L cmp area: each hole of L (an inner ring) as a filled polygon, kept by its area. A hole holding
            // an island of L has no settled output (filled or not), so that layer does not run.
            // No constraint: every hole. INNER: the innermost holes, read either as holes holding no island of L or as
            // holes holding no hole of L; the readings agree on a hole without an island, the only kind run.
            // DONUT L (NOT DONUT L): the polygons with at least one hole (with none)
            "DONUT L" | "NOT DONUT L" => {
                let want = form == "DONUT L";
                if let Some(v) = self.angled_operands(&ops[..1])? {
                    return keep_angled(&v[0], |p| Ok(!p.holes.is_empty() == want));
                }
                let a = self.poly(ops[0])?;
                poly(select(&a, |ts| {
                    let m = Merged::from_tiles(ts);
                    let holed = m.rings().iter().any(|ring| {
                        let pts: Vec<(i32, i32)> = ring.iter().map(|e| e.a).collect();
                        let twice: i64 = (0..pts.len())
                            .map(|k| {
                                let (p, q) = (pts[k], pts[(k + 1) % pts.len()]);
                                i64::from(p.0) * i64::from(q.1) - i64::from(q.0) * i64::from(p.1)
                            })
                            .sum();
                        twice < 0
                    });
                    holed == want
                }))
            }
            "HOLES L < n" | "HOLES L <= n" | "HOLES L > n" | "HOLES L >= n" | "HOLES L == n" | "HOLES L" | "HOLES L INNER" | "HOLES L INNER EMPTY" | "HOLES L INNER L" | "HOLES L L" | "HOLES L EMPTY"
                if !form.ends_with(" L L") || matches!(ops.get(1), Some(Item::Layer(w)) if w == "EMPTY") =>
            {
                self.holes_of(&form, &ops, &nums)
            }
            // the parts of A's edges with B on both sides (INSIDE EDGE) or on neither side (OUTSIDE EDGE); an edge part
            // on B's boundary has B on one side only, so it is neither. NOT keeps the rest of A's edges.
            "L INSIDE EDGE L" | "L NOT INSIDE EDGE L" | "L OUTSIDE EDGE L" | "L NOT OUTSIDE EDGE L" => {
                let inside = form.contains("INSIDE");
                let neg = form.starts_with("L NOT");
                if let Some(v) = self.angled_values(&ops[..2])? {
                    let mut v = v.into_iter();
                    let a = angled_edges(v.next().expect("two operands"))?;
                    let b = as_polygons(v.next().expect("two operands"))?;
                    let mut out = Vec::new();
                    let bounds = boundary_edges(&b)?;
                    let near = NearSides::new(&b, &bounds);
                    for e in a.iter() {
                        out.extend(angled_parts_by_sides(e, &near, inside, neg)?);
                    }
                    return Ok(edges_value(out));
                }
                let (a, b) = (self.edges(ops[0])?, self.poly(ops[1])?);
                Ok(Value::Edges(Arc::new(a.iter().flat_map(|e| edge_parts_by_sides(e, &b, inside, neg)).collect())))
            }
            // TOUCH EDGE: the whole edges of A coinciding with an edge of B over a run of positive length (COIN EDGE
            // gives only the coincident part); NOT TOUCH EDGE the other edges of A. As for COIN EDGE, a point
            // contact (an edge ending on B's side, a corner) is not a coincidence.
            "L TOUCH EDGE L" | "L NOT TOUCH EDGE L" => {
                let want = form == "L TOUCH EDGE L";
                if let Some(v) = self.angled_values(&ops[..2])? {
                    let mut v = v.into_iter();
                    let (a, b) = (angled_edges(v.next().expect("two operands"))?, angled_edges(v.next().expect("two operands"))?);
                    let near = Near::new(&b, edge_box);
                    let kept: Vec<Edge> = a.iter().filter(|e| coin_parts(e, near.to(e)).is_empty() != want).copied().collect();
                    return Ok(edges_value(kept));
                }
                let (a, be) = (self.edges(ops[0])?, self.edges(ops[1])?);
                // B's cover built once (per edge of A it was quadratic: hours on a block)
                let cov = EdgeCover::new(&be);
                let kept: Vec<Edge> = a.iter().filter(|e| cov.and(e).is_empty() != want).copied().collect();
                Ok(Value::Edges(Arc::new(kept)))
            }
            // OR EDGE: the edges of either layer; where both hold an edge, it is taken once (A's)
            "L OR EDGE L" => {
                let (a, b) = (self.edges(ops[0])?, self.edges(ops[1])?);
                let mut out: Vec<Edge> = a.as_ref().clone();
                out.extend(edges_not(&b, &a));
                Ok(Value::Edges(Arc::new(out)))
            }
            // COIN INSIDE EDGE: the parts of A's edges coinciding with an edge of B where B lies on A's inside (the
            // two shapes on the same side: both edges run the same way, the solid on the left); COIN OUTSIDE EDGE
            // where B lies on A's outside (the shapes abut: the edges run opposite ways). NOT keeps the rest.
            "L COIN INSIDE EDGE L" | "L COIN OUTSIDE EDGE L" | "L NOT COIN INSIDE EDGE L" | "L NOT COIN OUTSIDE EDGE L" => {
                let same = form.contains("INSIDE");
                let neg = form.starts_with("L NOT");
                let (a, b) = (self.edges(ops[0])?, self.edges(ops[1])?);
                // B's edges by direction, each direction's cover built once, not per edge of A
                let mut covers: std::collections::HashMap<(i32, i32), EdgeCover> = std::collections::HashMap::new();
                let mut out: Vec<Edge> = Vec::new();
                for e in a.iter() {
                    let (dx, dy) = e.dir();
                    let want = if same { (dx, dy) } else { (-dx, -dy) };
                    let cov = covers.entry(want).or_insert_with(|| {
                        let side: Vec<Edge> = b.iter().filter(|f| f.dir() == want).copied().collect();
                        EdgeCover::new(&side)
                    });
                    out.extend(if neg { cov.not(e) } else { cov.and(e) });
                }
                Ok(Value::Edges(Arc::new(out)))
            }
            "L COIN EDGE L" | "L NOT COIN EDGE L" => {
                if let Some(v) = self.angled_values(&ops[..2])? {
                    let mut v = v.into_iter();
                    let (a, b) = (angled_edges(v.next().expect("two operands"))?, angled_edges(v.next().expect("two operands"))?);
                    let coin = form == "L COIN EDGE L";
                    let near = Near::new(&b, edge_box);
                    let out: Vec<Edge> = a.iter().flat_map(|e| {
                        let on = coin_parts(e, near.to(e));
                        if coin { on.into_iter().map(|(p, q)| Edge { a: p, b: q }).collect::<Vec<_>>() } else { gaps(e, &on) }
                    }).collect();
                    return Ok(edges_value(out));
                }
                let (a, b) = (self.edges(ops[0])?, self.edges(ops[1])?);
                Ok(Value::Edges(Arc::new(if form == "L COIN EDGE L" { edges_and(&a, &b) } else { edges_not(&a, &b) })))
            }
            f if f.starts_with("CONVEX EDGE L ") || f.starts_with("L CONVEX EDGE ") => {
                let spec = self.convex_spec(its).map_err(|why| format!("form not run: {form} ({why})"))?;
                // of an edge layer, ANGLE1 >= 0 ANGLE2 > 0: an end that meets no other edge of the layer has angle 0, so
                // the edges that turn into another of the layer at one end or both
                if let Value::Edges(e) = self.value(ops[0])? {
                    return turning_edges(&e, &spec).ok_or_else(|| format!("form not run: {form} of an edge layer"));
                }
                let a = self.poly(ops[0])?;
                let Some(e) = convex_readings(&a, &spec) else {
                    return Err(format!("form not run: {form} (different constraints at the two ends, and an edge that meets them one way round only)"));
                };
                Ok(Value::Edges(Arc::new(e)))
            }
            "EXTENTS L" => {
                let a = self.poly(ops[0])?;
                let boxes: Vec<Rect> = components(&a)
                    .iter()
                    .map(|g| bbox_of(&g.iter().map(|&i| a.tiles[i]).collect::<Vec<_>>()).expect("a polygon has a tile"))
                    .collect();
                poly(Merged::from_tiles(&boxes))
            }
            // SIZE with an option not read here (BEVEL, ...) of a layer with no shapes: nothing to grow or shrink, so
            // nothing under every reading of the option
            f if (f.starts_with("SIZE L BY ") || f.starts_with("L SIZE BY ")) && !ops.is_empty() && self.value(ops[0]).is_ok_and(|v| match v {
                Value::Poly(m) => m.tiles.is_empty(),
                Value::Angled(ps) => ps.is_empty(),
                _ => false,
            }) =>
            {
                poly(Merged::from_tiles(&[]))
            }
            // DFM PROPERTY A B ... OVERLAP ABUT ALSO MULTI [name = expression]...: A's polygons, each carrying the
            // values; ALSO keeps one that meets nothing of B, and no limit selects among them, so as shapes it is A
            f if f.starts_with("DFM PROPERTY L L") && only_annotates(its) => self.value(ops[0]),
            // forms not read here whose every result is made from the shapes of their first layer (RECTANGLE ENC A B:
            // A's rectangles; DFM SPACE A BY INT and INT/EXT A [B] ... INTERSECTING ONLY: pairs with an edge of A;
            // DFM PROPERTY A B ...: A's polygons carrying the properties): with A empty there is nothing under every
            // reading of the form
            f if (f.starts_with("RECTANGLE ENC L L ")
                || f.starts_with("DFM SPACE L ")
                || f.starts_with("DFM PROPERTY L ")
                || ((f.starts_with("INT L ") || f.starts_with("EXT L ")) && f.ends_with("INTERSECTING ONLY")))
                && !ops.is_empty()
                && self.value(ops[0]).is_ok_and(|v| match v {
                    Value::Poly(m) => m.tiles.is_empty(),
                    Value::Angled(ps) => ps.is_empty(),
                    Value::Edges(e) | Value::AngledEdges(e) => e.is_empty(),
                    Value::Results(r) => r.is_empty(),
                    Value::Regions(r) => r.is_empty(),
                }) =>
            {
                Ok(Value::Results(Arc::new(Vec::new())))
            }
            // ENC/EXT/INT with an operand in brackets (the output: the measured parts of its edges), where that operand
            // has no edges: no part is measured under any reading
            f if (f.starts_with("ENC [..] ") || f.starts_with("EXT [..] ") || f.starts_with("INT [..] "))
                && its.iter().find(|i| matches!(i, Item::Bracket(_))).is_some_and(|b| self.edges(b).is_ok_and(|e| e.is_empty())) =>
            {
                Ok(Value::Edges(Arc::new(Vec::new())))
            }
            "L AND L NOT CONNECTED" => self.and_of_two_nets(&ops, &form),
            // the box around everything on L (read where that is one shape, or none)
            "EXTENT L" => {
                let m = self.poly(ops[0])?;
                if components(&m).len() > 1 {
                    return Err(format!("form not run: {form} of more than one shape"));
                }
                poly(Merged::from_tiles(&bbox_of(&m.tiles).into_iter().collect::<Vec<_>>()))
            }
            f if f.starts_with("DFM PROPERTY L L NODAL MULTI [..] ") => match self.net_property(its, &form)? {
                Some(v) => Ok(v),
                None => Err(format!("form not run: {form}")),
            },
            _ => self.composed(its, &form, &ops, &nums),
        }
    }

    /// INT A == n OPPOSITE REGION CENTERLINE w, with or without PROJ: see the form's place in [`Self::composed`].
    fn centre_strips(&mut self, its: &[Item], form: &str, ops: &[&Item], nums: &[f64]) -> Result<Value, String> {
        let refuse = |why: &str| Err(format!("form not run: {form} {why}").trim_end().to_string());
        let words = |w: &str| Item::Words(w.split(' ').map(str::to_string).collect());
        let centre = form.contains("CENTERLINE");
        let cmps: Vec<String> = its.iter().filter_map(|i| if let Item::Cmp(c) = i { Some(c.clone()) } else { None }).collect();
        let runs: Vec<(String, i64)> = cmps
            .iter()
            .cloned()
            .zip(std::iter::once(nums[0]).chain(nums[1 + usize::from(centre)..].iter().copied()))
            .skip(1)
            .map(|(c, n)| (c, self.um(n)))
            .collect();
        let Value::Results(r) = self.expr(&[words("INT"), ops[0].clone(), Item::Cmp(cmps[0].clone()), Item::Num(nums[0]), words("OPPOSITE")])? else {
            return refuse("");
        };
        let mut out = Vec::new();
        for m in r.iter() {
            let Marker::Edges { a, b, .. } = m else { return refuse("") };
            let flat = a[1] == a[3];
            let k = usize::from(!flat);
            let (lo, hi) = (a[k].min(a[k + 2]).max(b[k].min(b[k + 2])), a[k].max(a[k + 2]).min(b[k].max(b[k + 2])));
            let (p, q) = (a[1 - k].min(b[1 - k]), a[1 - k].max(b[1 - k]));
            // without CENTERLINE the whole of what lies between
            let w = if centre { self.um(nums[1]) as i32 } else { q - p };
            if (q - p - w) % 2 != 0 || hi <= lo {
                return refuse("(the strip lies off the grid, or the edges share no run)");
            }
            if !runs.iter().all(|(c, n)| compare(i64::from(hi - lo), c, *n)) {
                continue;
            }
            let (s, e) = ((p + q - w) / 2, (p + q + w) / 2);
            out.push(if flat { Rect { x0: lo, y0: s, x1: hi, y1: e } } else { Rect { x0: s, y0: lo, x1: e, y1: hi } });
        }
        Ok(Value::Poly(Arc::new(Merged::from_tiles(&out))))
    }

    /// `EXT|INT|ENC` of one or two layers, `OPPOSITE`, giving edges of one operand: in brackets, the parts measured;
    /// its bare name in parentheses, the parts not measured. The decks write an exact value as `x ENC y < n` with
    /// `(x) ENC y <= n`, and a maximum as `INT (x) <= n`: what is left over is too wide. An expression in
    /// parentheses is only an expression.
    fn edge_directed(&mut self, its: &[Item]) -> Result<Value, String> {
        let form = level_form(its);
        let refuse = |why: &str| Err(format!("form not run: {form} giving edges of one operand, {why}"));
        let (kind, ops) = measurement(its).expect("the caller checked");
        let (_, mut opts) = check_head(its).expect("a measurement has a comparison");
        // [NOT] CONNECTED: only pairs whose two shapes are on one net (NOT: on two)
        let mut conn = None;
        if let Some(k) = opts.iter().position(|o| o == "CONNECTED").filter(|_| kind == "EXT") {
            let not = k > 0 && opts[k - 1] == "NOT";
            opts.drain(k - usize::from(not)..=k);
            conn = Some(!not);
        }
        let mut abut = false;
        for o in &opts {
            match o.as_str() {
                "OPPOSITE" | "SYMMETRIC" | "MEASURE" | "ALL" | "ABUT > 0 < 90" => {}
                // edges of one direction meet at angle 0
                "ABUT < 90" | "ABUT == 0" => abut = true,
                _ => return refuse(&format!("with {o}")),
            }
        }
        // ENC under a limit, without OPPOSITE: each part of an edge by its distance to the nearest point of the other edge
        let under = its.iter().all(|i| !matches!(i, Item::Cmp(c) if c != "<" && c != "<="));
        let near = kind == "ENC" && under && opts.iter().all(|o| o == "ABUT < 90") && !opts.iter().any(|o| o == "OPPOSITE");
        if !near && !opts.iter().any(|o| o == "OPPOSITE") {
            // `== d` alone: at exactly d the Euclidean pairs are the OPPOSITE ones where no pair off a run is near d
            let exact = check_head(its).is_some_and(|(h, o)| h.ends_with("== n") && o.is_empty());
            if !exact {
                return refuse("without OPPOSITE");
            }
            self.no_pair_off_the_run_at_the_limit(its, "edges")?;
            let mut again = its.to_vec();
            again.push(Item::Words(vec!["OPPOSITE".into()]));
            return self.edge_directed(&again);
        }
        let marked: Vec<usize> = (0..ops.len()).filter(|&k| bare_group(ops[k]) || matches!(ops[k], Item::Bracket(_))).collect();
        // none marked: the pairs themselves (an ENC whose outer operand is an edge layer comes here)
        let (target, pairs_only) = match marked[..] {
            [] => (0, true),
            [t] => (t, false),
            _ => return refuse("with both operands marked"),
        };
        let rest = bare_group(ops[target]);
        let mut range = Range::default();
        let mut i = its.iter().position(|i| matches!(i, Item::Cmp(_))).expect("a measurement has a comparison");
        while let Some(Item::Cmp(c)) = its.get(i) {
            let Some(n) = its.get(i + 1).and_then(|x| self.num(x)) else { return refuse("with a limit not read") };
            let v = self.um(n);
            match c.as_str() {
                "<" => range.hi = Some((v, false)),
                "<=" => range.hi = Some((v, true)),
                ">" => range.lo = Some((v, false)),
                ">=" => range.lo = Some((v, true)),
                "==" => (range.lo, range.hi) = (Some((v, true)), Some((v, true))),
                _ => return refuse(&format!("comparison {c}")),
            }
            i += 2;
        }
        let whole = self.edges(ops[target])?;
        let ea = self.edges(ops[0])?;
        let eb = ops.get(1).map(|o| self.edges(o)).transpose()?;
        let covers = [self.cover(ops[0])?, ops.get(1).map(|o| self.cover(o)).transpose()?.flatten()];
        let (mut a, mut b) = (ea.to_vec(), eb.as_ref().map(|e| e.to_vec()));
        match (kind, b.as_mut()) {
            ("EXT", Some(b)) => {
                if let Some(m) = &covers[1] {
                    a = uncovered(&a, m, false);
                }
                if let Some(m) = &covers[0] {
                    *b = uncovered(b, m, false);
                }
            }
            // ENC: the outside of A facing the inside of B, so as EXT with B's edges turned round; A where it lies in B
            ("ENC", Some(b)) => {
                if let Some(m) = &covers[1] {
                    a = edges_not(&a, &uncovered(&a, m, false));
                }
                for e in b.iter_mut() {
                    *e = Edge { a: e.b, b: e.a };
                }
            }
            ("ENC", None) => return refuse("with one layer"),
            _ => {}
        }
        let mut pairs = match b.as_deref() {
            Some(b) if near && target == 0 => near_parts(&a, b, &range),
            Some(b) if near => near_parts(b, &a, &range).into_iter().map(|p| Pair { a: p.b, b: p.a, ..p }).collect(),
            b => opposite_pairs(&a, b, kind == "INT", &range),
        };
        if let ("INT", None) = (kind, &b) {
            if let Some(m) = self.outlined(ops[0])? {
                within_one_polygon(&mut pairs, &a, &m);
            }
        }
        if let Some(same) = conn {
            let nets = self.nets()?;
            let mut names = Vec::new();
            for o in &ops {
                let o = if let Item::Bracket(g) = o { Item::Group(g.clone()) } else { (*o).clone() };
                let Some(n) = net_source(&o, &|n| nets.layers.contains_key(n) || nets.angled.contains_key(n)) else { return refuse("CONNECTED on shapes whose nets are not known") };
                names.push(n);
            }
            let of = b.as_deref().unwrap_or(&a);
            let ends = |e: &Edge| [e.a.0, e.a.1, e.b.0, e.b.1];
            let mut kept = Vec::new();
            for p in pairs {
                let (na, nb) = (nets.beside(&form, &names[0], ends(&a[p.a]))?, nets.beside(&form, &names[names.len() - 1], ends(&of[p.b]))?);
                if (na == nb) == same {
                    kept.push(p);
                }
            }
            pairs = kept;
        }
        let mut parts = match &b {
            Some(b) if target == 1 => {
                for p in &mut pairs {
                    std::mem::swap(&mut p.a, &mut p.b);
                }
                measured_parts(b, &pairs, false)
            }
            b => measured_parts(&a, &pairs, b.is_none()),
        };
        // edges on one another, distance 0: taken in by ABUT < 90 where the limit holds it
        if let Some(eb) = &eb {
            let on = edges_and(&ea, eb);
            if !on.is_empty() && range.holds(0) {
                if kind == "INT" {
                    return refuse("where the two layers share an edge");
                }
                if abut {
                    let turned = |e: &Edge| Edge { a: e.b, b: e.a };
                    // the signs of a direction say its axis too
                    let way = |e: &Edge| (e.dir().0.signum(), e.dir().1.signum());
                    // EXT: the two solids on opposite sides; ENC: on the same side. One cover per direction, not per edge
                    let mut by_way: HashMap<_, Vec<Edge>> = HashMap::new();
                    for f in eb.iter() {
                        by_way.entry(way(&if kind == "ENC" { *f } else { turned(f) })).or_default().push(*f);
                    }
                    let covers: HashMap<_, EdgeCover> = by_way.iter().map(|(k, v)| (*k, EdgeCover::new(v))).collect();
                    for e in on {
                        if let Some(c) = covers.get(&way(&e)) {
                            let shared = c.and(&e);
                            if conn.is_some() && !shared.is_empty() {
                                return refuse("CONNECTED on abutting shapes");
                            }
                            parts.extend(shared);
                        }
                    }
                }
            }
        }
        if pairs_only {
            return Ok(Value::Results(Arc::new(parts.iter().map(|e| Marker::Shape { rect: bbox_edge(e), value: 0 }).collect())));
        }
        Ok(Value::Edges(Arc::new(if rest { edges_not(&whole, &parts) } else { edges_and(&whole, &parts) })))
    }

    /// Whether an operand evaluates to nothing.
    fn is_empty(&mut self, it: &Item) -> bool {
        self.value(it).is_ok_and(|v| match v {
            Value::Poly(m) => m.tiles.is_empty(),
            Value::Angled(ps) => ps.is_empty(),
            Value::Edges(e) | Value::AngledEdges(e) => e.is_empty(),
            Value::Results(r) => r.is_empty(),
            Value::Regions(r) => r.is_empty(),
        })
    }

    /// A measurement with an option the measuring code does not take: where the option changes nothing here, or only
    /// corners are asked for. `None`: not one of these.
    fn check_options(&mut self, its: &[Item]) -> Result<Option<Value>, String> {
        let has = |w: &str| its.iter().any(|i| matches!(i, Item::Words(v) if v.iter().any(|x| x == w)));
        let without = |drop: &[&str]| -> Vec<Item> {
            its.iter()
                .filter_map(|i| match i {
                    Item::Words(v) => {
                        let v: Vec<String> = v.iter().filter(|x| !drop.contains(&x.as_str())).cloned().collect();
                        (!v.is_empty()).then_some(Item::Words(v))
                    }
                    _ => Some(i.clone()),
                })
                .collect()
        };
        let form = level_form(its);
        let bracket = its.iter().any(|i| matches!(i, Item::Bracket(_)));
        // SYMMETRIC with OPPOSITE: which parts of a pair are given, never whether there is one
        if has("SYMMETRIC") && has("OPPOSITE") && !has("EXTENDED") && !has("REGION") && !bracket {
            return self.expr(&without(&["SYMMETRIC"])).map(Some);
        }
        let ops: Vec<&Item> = its.iter().filter(|i| matches!(i, Item::Layer(_) | Item::Group(_))).collect();
        // A ENC B ... INSIDE ALSO: what it adds is not public. A pair found without it stands under every reading; with
        // none found it is settled where each shape of A lies inside B or clear of it.
        if form.contains("ENC") && form.contains("INSIDE ALSO") && !bracket && !has("REGION") && ops.len() == 2 {
            let found = self.expr(&without(&["INSIDE", "ALSO"]))?;
            if matches!(&found, Value::Results(r) if r.is_empty()) {
                let (a, b) = (ops[0].clone(), ops[1].clone());
                let w = |t: &str| Item::Words(t.split(' ').map(str::to_string).collect());
                let met = vec![a.clone(), w("INTERACT"), b.clone(), w("SINGULAR ALSO")];
                let crossing = self.expr(&[Item::Group(met), w("NOT INSIDE"), b])?;
                if !as_polygons(crossing)?.is_empty() {
                    return Err(format!("form not run: {form} with a shape partly outside and no pair found (what INSIDE ALSO adds is not settled)"));
                }
            }
            return Ok(Some(found));
        }
        // EXT A B ... INSIDE ALSO: the same. It can add only where the two layers share an area, so without one the check is the
        // one without it; with one, a pair found stands (not its region: that would be a layer with parts left out).
        if form.starts_with("EXT L L ") && form.contains("INSIDE ALSO") && !bracket && ops.len() == 2 {
            let shared = self.expr(&[ops[0].clone(), Item::Words(vec!["AND".into()]), ops[1].clone()])?;
            let apart = as_polygons(shared)?.is_empty();
            let found = self.expr(&without(&["INSIDE", "ALSO"]))?;
            if !apart && (has("REGION") || !matches!(&found, Value::Results(r) if !r.is_empty())) {
                return Err(format!("form not run: {form} with the two layers overlapping (what INSIDE ALSO adds is not settled)"));
            }
            return Ok(Some(found));
        }
        if strips_form(&form) {
            let nums: Vec<f64> = its.iter().filter_map(|i| self.num(i)).collect();
            return self.centre_strips(its, &form, &ops, &nums).map(Some);
        }
        // EXT ... OPPOSITE MEASURE ALL with SINGULAR or ABUT > 0 < a: a corner point-touch is not opposite, and edges of
        // orthogonal shapes that touch at an angle meet at 90 degrees, so neither adds a pair
        if has("MEASURE") && has("ALL") && has("OPPOSITE") && !bracket && measurement(its).is_some_and(|m| m.0 == "EXT") {
            let mut v = without(&["SINGULAR"]);
            let over = v.windows(5).position(|w| {
                matches!(w, [Item::Words(x), Item::Cmp(g), lo, Item::Cmp(l), hi] if x.last().is_some_and(|x| x == "ABUT") && g == ">" && l == "<"
                    && self.num(lo) == Some(0.0) && self.num(hi).is_some_and(|h| h > 0.0 && h <= 90.0))
            });
            if let Some(k) = over {
                v.drain(k + 1..k + 5);
                if let Item::Words(x) = &mut v[k] {
                    x.pop();
                    if x.is_empty() {
                        v.remove(k);
                    }
                }
            }
            if over.is_some() || has("SINGULAR") {
                let mut orthogonal = true;
                for o in &ops {
                    orthogonal &= matches!(self.value(o)?, Value::Poly(_));
                }
                if orthogonal {
                    return self.expr(&v).map(Some);
                }
            }
        }
        // EXT A B ... MEASURE ALL without OPPOSITE: shape by shape, so nothing between two shapes is in the way
        if has("MEASURE") && has("ALL") && !has("OPPOSITE") && !has("EXTENDED") && !bracket && ops.len() == 2
            && measurement(its).is_some_and(|m| m.0 == "EXT") && (form.starts_with("EXT L L < n ") || form.starts_with("EXT L L <= n ")) {
            return self.each_pair(&without(&["MEASURE", "ALL"]), &ops, &form).map(Some);
        }
        // ABUT == 90 INTERSECTING ONLY: the corners themselves; for EXT those open to the outside (inner corners), for
        // INT the outer ones. In brackets, the two edge ends at each corner, as long as the limit; with REGION EXTENTS
        // the square between them. The limits used are a fraction of a grid step up to a few steps.
        let form = form.replace("INTERSECTING ONLY ABUT == n", "ABUT == n INTERSECTING ONLY");
        if form.ends_with("INTERSECTING ONLY") || form.contains("INTERSECTING ONLY REGION") || form.contains("REGION INTERSECTING ONLY") {
            let t: Vec<&str> = form.split(' ').filter(|x| !["REGION", "EXTENTS"].contains(x)).collect();
            let (["EXT", o, "<" | "<=", "n", "ABUT", "==", "n", "INTERSECTING", "ONLY"] | ["INT", o, "<" | "<=", "n", "ABUT", "==", "n", "INTERSECTING", "ONLY"]) = &t[..] else {
                return Ok(None);
            };
            let nums: Vec<f64> = its.iter().filter_map(|i| self.num(i)).collect();
            if nums[1] != 90.0 || !["L", "[..]"].contains(o) {
                return Ok(None);
            }
            let Some(m) = its.iter().find(|i| matches!(i, Item::Layer(_) | Item::Group(_) | Item::Bracket(_))).map(|i| self.cover(i)).transpose()?.flatten() else {
                return Ok(None);
            };
            let d = (self.um(nums[0]) as i32).max(1);
            let want = if form.starts_with("EXT") { 270.0 } else { 90.0 };
            let (mut ends, mut boxes, mut triangles) = (Vec::new(), Vec::new(), Vec::new());
            for ring in m.rings() {
                for (k, e) in ring.iter().enumerate() {
                    let f = &ring[(k + 1) % ring.len()];
                    if corner_angle(e, f) != want {
                        continue;
                    }
                    let c = e.b;
                    let along = |dir: (i32, i32), len: i64, s: i32| {
                        let l = (d as i64).min(len) as i32 * s;
                        (c.0 + dir.0.signum() * l, c.1 + dir.1.signum() * l)
                    };
                    let (p, q) = (along(e.dir(), e.len(), -1), along(f.dir(), f.len(), 1));
                    ends.push(Edge { a: p, b: c });
                    ends.push(Edge { a: c, b: q });
                    triangles.push(Polygon { hull: if want == 90.0 { vec![p, c, q, p] } else { vec![q, c, p, q] }, holes: Vec::new() });
                    boxes.push(Rect { x0: p.0.min(q.0), y0: p.1.min(q.1), x1: p.0.max(q.0), y1: p.1.max(q.1) });
                }
            }
            return match (bracket, has("REGION"), has("EXTENTS")) {
                (true, false, false) => Ok(Some(Value::Edges(Arc::new(ends)))),
                (false, true, true) => Ok(Some(Value::Poly(Arc::new(Merged::from_tiles(&boxes))))),
                (false, false, false) => Ok(Some(Value::Results(Arc::new(boxes.iter().map(|r| Marker::Shape { rect: *r, value: 0 }).collect())))),
                // REGION alone is the triangle between the two ends
                (false, true, false) if !triangles.is_empty() => ba::boolean_polygons(&triangles, &[], Op::Or).map(|v| Some(angled_value(v))).map_err(refused),
                _ if boxes.is_empty() => Ok(Some(Value::Poly(Arc::new(Merged::from_tiles(&[]))))),
                _ => Ok(None),
            };
        }
        Ok(None)
    }

    /// Forms that are other forms written differently or put together, and forms that run only where every reading
    /// gives the same. A function of its own: what is declared in [`Self::expr_forms`] costs stack at every level.
    fn composed(&mut self, its: &[Item], form: &str, ops: &[&Item], nums: &[f64]) -> Result<Value, String> {
        let refuse = |why: &str| Err(format!("form not run: {form}{}{why}", if why.is_empty() { "" } else { " " }));
        let words = |w: &str| Item::Words(w.split(' ').map(str::to_string).collect());
        let nothing = || Ok(Value::Poly(Arc::new(Merged::from_tiles(&[]))));
        // `IN`, `OUT` for INSIDE, OUTSIDE before EDGE or BY
        if its.iter().any(|i| matches!(i, Item::Words(w) if w.iter().any(|x| x == "IN" || x == "OUT"))) {
            let v: Vec<Item> = its
                .iter()
                .map(|i| match i {
                    Item::Words(w) => Item::Words(w.iter().map(|x| match x.as_str() { "IN" => "INSIDE".into(), "OUT" => "OUTSIDE".into(), _ => x.clone() }).collect()),
                    _ => i.clone(),
                })
                .collect();
            return self.expr(&v);
        }
        // the operation written first: `COIN OUTSIDE EDGE A B`, `ENCLOSE A B cmp n`, `CUT A B`, `WITH EDGE A B`, with NOT
        if let [Item::Words(w), a @ (Item::Layer(_) | Item::Group(_)), b @ (Item::Layer(_) | Item::Group(_)), rest @ ..] = its {
            let k = w.join(" ");
            if ["COIN OUTSIDE EDGE", "COIN INSIDE EDGE", "ENCLOSE", "CUT", "WITH EDGE", "INSIDE", "OUTSIDE", "TOUCH", "OR EDGE"].contains(&k.strip_prefix("NOT ").unwrap_or(&k)) {
                let mut v = vec![a.clone(), Item::Words(w.clone()), b.clone()];
                v.extend(rest.iter().cloned());
                return self.expr(&v);
            }
        }
        // the option before the second layer: `A INTERACT SINGULAR ALSO B`
        if let [a, Item::Words(w), b @ (Item::Layer(_) | Item::Group(_)), rest @ ..] = its {
            if let Some(k) = w.join(" ").strip_suffix("INTERACT SINGULAR ALSO") {
                let mut v = vec![a.clone(), words(&format!("{k}INTERACT")), b.clone()];
                v.extend(rest.iter().cloned());
                v.push(words("SINGULAR ALSO"));
                return self.expr(&v);
            }
        }
        // a count between two limits: both hold
        if let [a, op @ Item::Words(w), b @ (Item::Layer(_) | Item::Group(_)), c1 @ Item::Cmp(_), n1, c2 @ Item::Cmp(_), n2, rest @ ..] = its {
            if ["INTERACT", "ENCLOSE", "WITH EDGE", "TOUCH"].contains(&w.join(" ").as_str()) {
                let part = |c: &Item, n: &Item| {
                    let mut v = vec![a.clone(), op.clone(), b.clone(), c.clone(), n.clone()];
                    v.extend(rest.iter().cloned());
                    Item::Group(v)
                };
                return self.expr(&[part(c1, n1), words("AND"), part(c2, n2)]);
            }
        }
        // `A LENGTH cmp n`, `A ANGLE cmp n`, `A AREA cmp n` (with NOT): the layer written first
        if let [a @ (Item::Layer(_) | Item::Group(_)), Item::Words(w), rest @ ..] = its {
            let k = w.join(" ");
            if ["LENGTH", "ANGLE", "AREA"].contains(&k.strip_prefix("NOT ").unwrap_or(&k)) && matches!(rest.first(), Some(Item::Cmp(_))) {
                let mut v = vec![Item::Words(w.clone()), a.clone()];
                v.extend(rest.iter().cloned());
                return self.expr(&v);
            }
        }
        // NOT LENGTH: the other edges. NOT AREA: the other polygons (whole ones, so taking the area away is exact)
        if form.starts_with("NOT LENGTH L ") || form.starts_with("NOT AREA L ") {
            let mut v = its.to_vec();
            if let Some(Item::Words(w)) = v.first_mut() {
                w.remove(0);
            }
            if form.starts_with("NOT AREA") {
                return self.expr(&[ops[0].clone(), words("NOT"), Item::Group(v)]);
            }
            let all = self.edges(ops[0])?;
            let Value::Edges(k) = self.expr(&v)? else { return refuse("") };
            return Ok(Value::Edges(Arc::new(edges_left(&all, &k))));
        }
        // A op B with a count: `!= n` is the rest of `== n`, `NOT op cmp n` the rest of `op cmp n`. A polygon with
        // none of B is where readings part (is a count of 0 compared, or never selected?): then not run.
        for op in ["INTERACT", "ENCLOSE", "WITH EDGE", "TOUCH"] {
            let Some(t) = form.strip_prefix("L ").and_then(|f| f.strip_prefix("NOT ").or(Some(f))).and_then(|f| f.strip_prefix(op)) else { continue };
            let neg = form.starts_with("L NOT ");
            let t: Vec<&str> = t.split_whitespace().collect();
            let (["L", c, "n"], Some(num)) = (&t[..], its.last()) else { continue };
            if !["<", "<=", ">", ">=", "==", "!="].contains(c) || (!neg && *c != "!=") {
                continue;
            }
            let (c, flip) = if *c == "!=" { ("==", !neg) } else { (*c, neg) };
            if flip {
                let held = vec![ops[0].clone(), words(op), ops[1].clone(), Item::Cmp(c.into()), num.clone()];
                if compare(0, c, nums[0].round() as i64) || !neg {
                    let none = self.expr(&[ops[0].clone(), words(&format!("NOT {op}")), ops[1].clone()])?;
                    if !as_polygons(none)?.is_empty() {
                        return refuse("(a polygon with none of the other layer: whether 0 is compared is not settled)");
                    }
                }
                return self.expr(&[ops[0].clone(), words("NOT"), Item::Group(held)]);
            }
            return self.expr(&[ops[0].clone(), words(op), ops[1].clone(), Item::Cmp("==".into()), num.clone()]);
        }
        match form {
            // CUT: the polygons of A partly inside B: some area in common, not wholly covered
            "L CUT L" => {
                let common = vec![ops[0].clone(), words("NOT OUTSIDE"), ops[1].clone()];
                self.expr(&[Item::Group(common), words("NOT INSIDE"), ops[1].clone()])
            }
            "L NOT CUT L" => {
                let cut = vec![ops[0].clone(), words("CUT"), ops[1].clone()];
                self.expr(&[ops[0].clone(), words("NOT"), Item::Group(cut)])
            }
            "FLATTEN L" => self.value(ops[0]),
            // EXPAND EDGE A BY n [CORNER FILL]: n to both sides of each edge
            "EXPAND EDGE L BY n" | "EXPAND EDGE L BY n CORNER FILL" => {
                let n = Item::Num(nums[0]);
                let mut v = vec![words("EXPAND EDGE"), ops[0].clone(), words("INSIDE BY"), n.clone(), words("OUTSIDE BY"), n];
                if form.ends_with("FILL") {
                    v.push(words("CORNER FILL"));
                }
                self.expr(&v)
            }
            // INT A == n (or <) OPPOSITE REGION CENTERLINE w: in the middle between each pair of facing edges, a strip w
            // wide over their common run; without CENTERLINE all between them
            // (PROJ: with a run of that length)
            f if strips_form(f) => self.centre_strips(its, form, ops, nums),
            // ODD and EVEN: an option not read here, of a layer with nothing
            f if f.starts_with("L ENCLOSE L ") && self.is_empty(ops[0]) => nothing(),
            // a width range: the part at least (over) the one, less what is over (at least) the other
            "L WITH WIDTH > n < n" | "L WITH WIDTH >= n < n" | "L WITH WIDTH > n <= n" | "L WITH WIDTH >= n <= n"
            | "WITH WIDTH L > n < n" | "WITH WIDTH L >= n < n" | "WITH WIDTH L > n <= n" | "WITH WIDTH L >= n <= n" => {
                let c: Vec<&Item> = its.iter().filter(|i| matches!(i, Item::Cmp(_))).collect();
                let part = |k: usize| Item::Group(vec![ops[0].clone(), words("WITH WIDTH"), c[k].clone(), Item::Num(nums[k])]);
                self.expr(&[part(0), words("AND"), part(1)])
            }
            "L NOT WITH WIDTH > n" | "L NOT WITH WIDTH >= n" | "L NOT WITH WIDTH < n" | "L NOT WITH WIDTH <= n" | "L NOT WITH WIDTH == n" => {
                let mut v = its.to_vec();
                v[1] = words("WITH WIDTH");
                self.expr(&[ops[0].clone(), words("NOT"), Item::Group(v)])
            }
            "L INTERACT L == n SINGULAR ALSO" | "L INTERACT L > n SINGULAR ALSO" | "L INTERACT L >= n SINGULAR ALSO"
            | "L INTERACT L < n SINGULAR ALSO" | "L INTERACT L <= n SINGULAR ALSO" | "L NOT INTERACT L == n SINGULAR ALSO"
            | "L NOT INTERACT L > n SINGULAR ALSO" | "L NOT INTERACT L >= n SINGULAR ALSO" => {
                let (a, b) = (self.poly(ops[0])?, self.poly(ops[1])?);
                let cmp = form.split(' ').find(|c| ["==", ">", "<", ">=", "<="].contains(c)).expect("the form holds a comparison");
                let mut comp_of = vec![0usize; b.tiles.len()];
                for (k, c) in components(&b).iter().enumerate() {
                    for &i in c {
                        comp_of[i] = k;
                    }
                }
                let mut keep: Vec<Rect> = Vec::new();
                for c in components(&a) {
                    let met: BTreeSet<usize> = c.iter().flat_map(|&i| b.idx.within(&a.tiles[i], 1, None).into_iter().map(move |j| (i, j as usize)))
                        .filter(|&(i, j)| {
                            let (t, u) = (a.tiles[i], b.tiles[j]);
                            t.x1.min(u.x1) >= t.x0.max(u.x0) && t.y1.min(u.y1) >= t.y0.max(u.y0)
                        })
                        .map(|(_, j)| comp_of[j])
                        .collect();
                    if compare(met.len() as i64, cmp, nums[0].round() as i64) != form.starts_with("L NOT") {
                        keep.extend(c.iter().map(|&i| a.tiles[i]));
                    }
                }
                Ok(Value::Poly(Arc::new(Merged::from_tiles(&keep))))
            }
            // WITH NEIGHBOR A [B] cmp n SPACE < d CENTERS: the polygons of A with that many others (of B, or of A
            // itself) whose middle (of the box around it) lies within d of theirs
            f if f.starts_with("WITH NEIGHBOR L ") => {
                if self.is_empty(ops[0]) {
                    return nothing();
                }
                let t: Vec<&str> = f.split(' ').skip(3).collect();
                let t = if t.first() == Some(&"L") { &t[1..] } else { &t[..] };
                let (t, apart) = match t {
                    [t @ .., "NOT", "CONNECTED"] => (t, true),
                    t => (t, false),
                };
                let [c, "n", "SPACE", d, "n", "CENTERS"] = t else { return refuse("") };
                let mids = |m: &Merged| -> Vec<(i64, i64, Vec<Rect>)> {
                    components(m)
                        .into_iter()
                        .map(|g| {
                            let ts: Vec<Rect> = g.iter().map(|&i| m.tiles[i]).collect();
                            let q = bbox_of(&ts).expect("a polygon has a tile");
                            (i64::from(q.x0) + i64::from(q.x1), i64::from(q.y0) + i64::from(q.y1), ts)
                        })
                        .collect()
                };
                let a = self.poly(ops[0])?;
                let ma = mids(&a);
                let mb = if ops.len() > 1 { mids(&*self.poly(ops[1])?) } else { ma.clone() };
                // NOT CONNECTED: only neighbours on another net
                let (na, nb) = if apart {
                    let na = self.nets_by_shape(ops[0], form)?;
                    let nb = if ops.len() > 1 { self.nets_by_shape(ops[1], form)? } else { na.clone() };
                    (na, nb)
                } else {
                    (Vec::new(), Vec::new())
                };
                // twice the distance, as the middles are kept twice over; rounded to a thousandth of a unit
                let lim = (2.0 * nums[1] * self.per_um * 1000.0).round() / 1000.0;
                let nets = apart.then_some((&na[..], &nb[..]));
                let Some(counts) = neighbour_counts(&ma, &mb, lim, d, ops.len() > 1, nets) else {
                    return refuse("(polygons of the two layers with one middle: whether a polygon is its own neighbour is not settled)");
                };
                let mut keep = Vec::new();
                for ((_, _, ts), n) in ma.iter().zip(counts) {
                    if compare(n, c, nums[0].round() as i64) {
                        keep.extend(ts.iter().copied());
                    }
                }
                Ok(Value::Poly(Arc::new(Merged::from_tiles(&keep))))
            }
            // TOUCH EDGE with ENDPOINT: also (only) edges that meet an edge of B in a point. Settled for an end on an
            // end; an end on the middle of the other edge, or a coincidence beside a point, is not.
            "L TOUCH EDGE L ENDPOINT ONLY" | "L TOUCH EDGE L ENDPOINT ALSO" | "L NOT TOUCH EDGE L ENDPOINT ALSO" => {
                let (a, b) = (self.edges(ops[0])?, self.edges(ops[1])?);
                let only = form.ends_with("ONLY");
                let cov = EdgeCover::new(&b);
                let mut by_y: Vec<&Edge> = b.iter().collect();
                by_y.sort_by_key(|e| e.a.1.min(e.b.1));
                let tall = b.iter().map(|e| (e.a.1 - e.b.1).abs()).max().unwrap_or(0);
                let mut held = Vec::new();
                for e in a.iter() {
                    let r = bbox_edge(e);
                    let coin = !cov.and(e).is_empty();
                    let (mut ends, mut unsettled) = (false, false);
                    let from = by_y.partition_point(|f| f.a.1.min(f.b.1) < r.y0 - tall);
                    for f in by_y[from..].iter().take_while(|f| f.a.1.min(f.b.1) <= r.y1) {
                        let q = bbox_edge(f);
                        if q.x0 <= r.x1 && r.x0 <= q.x1 && q.y0 <= r.y1 && r.y0 <= q.y1 && edges_and(&[*e], &[**f]).is_empty() {
                            if [f.a, f.b].contains(&e.a) || [f.a, f.b].contains(&e.b) {
                                ends = true;
                            } else {
                                unsettled = true;
                            }
                        }
                    }
                    let yes = if only { ends && !coin } else { ends || coin };
                    if (only && coin && ends) || (unsettled && !(yes && !only)) {
                        return refuse("(an end on the middle of an edge, or beside a coincidence: not settled)");
                    }
                    if yes != form.starts_with("L NOT") {
                        held.push(*e);
                    }
                }
                Ok(Value::Edges(Arc::new(held)))
            }
            // OFFGRID A n: the corners of A off a grid of n units of the deck's own PRECISION
            "OFFGRID L n" => {
                let Some(p) = self.precision else { return refuse("(no PRECISION statement)") };
                let g = nums[0] / p * self.per_um;
                let on = |v: i32| {
                    let k = f64::from(v) / g;
                    (k - k.round()).abs() < 1e-6
                };
                let pts: Vec<(i32, i32)> = match self.angled_operands(&ops[..1])? {
                    Some(v) => v[0].iter().flat_map(|q| q.hull.iter().chain(q.holes.iter().flatten()).copied()).collect(),
                    None => self.poly(ops[0])?.rings().iter().flatten().map(|e| e.a).collect(),
                };
                let bad = pts.iter().filter(|q| !on(q.0) || !on(q.1));
                Ok(Value::Results(Arc::new(bad.map(|q| Marker::Shape { rect: Rect { x0: q.0, y0: q.1, x1: q.0, y1: q.1 }, value: 0 }).collect())))
            }
            // every result of these is a polygon (or part) of the first layer
            f if (f.starts_with("L INSIDE CELL ") || f.starts_with("L NOT INSIDE CELL ") || f.starts_with("RECTANGLE L ") || f.starts_with("NOT RECTANGLE L ")
                || f.starts_with("L NOT WITH ") || f.starts_with("L WITH ") || f.starts_with("PATH LENGTH L "))
                && self.is_empty(ops[0]) => nothing(),
            // a measurement pairs two edges: with no edge on one side there is none. ENC with OUTSIDE reports shapes
            // with nothing around them, so there only an empty first layer settles it
            f if (f.starts_with("INT L ") || f.starts_with("EXT L ") || f.starts_with("ENC L ") || f.starts_with("L ENC L ") || f.starts_with("L EXT L "))
                && (self.is_empty(ops[0]) || ops.len() > 1 && !f.contains("OUTSIDE") && self.is_empty(ops[1])) =>
            {
                Ok(Value::Results(Arc::new(Vec::new())))
            }
            _ => refuse(""),
        }
    }
}

/// `CONVEX EDGE` constraints, for end 1 and end 2: the corner angle in degrees and the neighbouring edge's length;
/// and the edge's own length in database units.
struct ConvexSpec {
    angle: [Vec<(String, f64)>; 2],
    neighbour: [Vec<(String, i64)>; 2],
    own: Vec<(String, i64)>,
    /// `CONVEX EDGE L cmp n`: the number of the edge's ends that are convex (the angle inside the solid under
    /// 180 degrees)
    count: Vec<(String, f64)>,
}

/// The angle inside the solid where edge `i` meets edge `j` (`i` then `j` along the ring, solid on the left):
/// 90 at a left turn (convex), 270 at a right turn (concave).
fn corner_angle(i: &Edge, j: &Edge) -> f64 {
    let (a, b) = (i.dir(), j.dir());
    if i64::from(a.0) * i64::from(b.1) - i64::from(a.1) * i64::from(b.0) > 0 { 90.0 } else { 270.0 }
}

/// The edges of `all` that are not in `taken`, in the order of `all`.
fn edges_left(all: &[Edge], taken: &[Edge]) -> Vec<Edge> {
    let taken: std::collections::HashSet<_> = taken.iter().map(|e| (e.a, e.b)).collect();
    all.iter().filter(|e| !taken.contains(&(e.a, e.b))).copied().collect()
}

/// CONVEX EDGE of an edge layer, ANGLE1 >= 0 ANGLE2 > 0 (no other condition read): the edges that meet another of the
/// layer at a corner, at one end or both. Two edges that go on in one direction are at angle 0, as a free end is.
fn turning_edges(e: &[Edge], spec: &ConvexSpec) -> Option<Value> {
    let is = |v: &[(String, f64)], c: &str| matches!(v, [(x, n)] if x == c && *n == 0.0);
    let rest = spec.neighbour.iter().all(Vec::is_empty) && spec.own.is_empty() && spec.count.is_empty();
    let [p, q] = &spec.angle;
    if !(rest && (is(p, ">=") && is(q, ">") || is(p, ">") && is(q, ">="))) {
        return None;
    }
    let mut at: HashMap<(i32, i32), Vec<Axis>> = HashMap::new();
    for x in e {
        at.entry(x.a).or_default().push(x.axis());
        at.entry(x.b).or_default().push(x.axis());
    }
    let turns = |x: &Edge| [x.a, x.b].iter().any(|p| at[p].iter().any(|o| *o != x.axis()));
    Some(Value::Edges(Arc::new(e.iter().filter(|x| turns(x)).copied().collect())))
}

/// Which end is end 1 is not settled by any public source: the edges under both readings, when they agree.
fn convex_readings(m: &Merged, spec: &ConvexSpec) -> Option<Vec<Edge>> {
    let (a, b) = (convex_edges(m, spec, false), convex_edges(m, spec, true));
    (a == b).then_some(a)
}

/// An operand written as a layer's bare name in parentheses (a name in another letter case than its definition is
/// still one word here, see [`respelt`]).
pub(crate) fn bare_group(it: &Item) -> bool {
    matches!(it, Item::Group(g) if match &g[..] {
        [Item::Layer(_)] => true,
        [Item::Words(w)] => w.len() == 1,
        _ => false,
    })
}

/// `EXT|INT|ENC A [B] cmp ...` or `A EXT|INT|ENC B cmp ...`: the kind and the operands.
pub(crate) fn measurement(its: &[Item]) -> Option<(&'static str, Vec<&Item>)> {
    let op = |i: &Item| matches!(i, Item::Layer(_) | Item::Group(_) | Item::Bracket(_));
    let kind = |w: &[String]| match w {
        [k] => ["EXT", "INT", "ENC"].into_iter().find(|x| x == k),
        _ => None,
    };
    match its {
        [Item::Words(w), a, Item::Cmp(_), ..] if op(a) => Some((kind(w)?, vec![a])),
        [Item::Words(w), a, b, Item::Cmp(_), ..] | [a, Item::Words(w), b, Item::Cmp(_), ..] if op(a) && op(b) => Some((kind(w)?, vec![a, b])),
        _ => None,
    }
}

/// The polygons of `a` that share a point or more with `b`.
fn meeting(a: &Merged, b: &Merged) -> Merged {
    let mut keep: Vec<Rect> = Vec::new();
    for c in components(a) {
        if c.iter().any(|&i| b.touches(&a.tiles[i])) {
            keep.extend(c.iter().map(|&i| a.tiles[i]));
        }
    }
    Merged::from_tiles(&keep)
}

/// The edges of `m` meeting a `CONVEX EDGE` spec: own length, and at each end the corner angle and the length
/// of the edge on the other side of that corner.
/// `swap`: end 1 is where the edge (solid on its left) ends, not where it starts.
fn convex_edges(m: &Merged, spec: &ConvexSpec, swap: bool) -> Vec<Edge> {
    let end_ok = |angle: f64, nb: &Edge, k: usize| {
        let k = if swap { 1 - k } else { k };
        spec.angle[k].iter().all(|(c, v)| compare_f(angle, c, *v)) && spec.neighbour[k].iter().all(|(c, v)| compare(nb.len(), c, *v))
    };
    let mut out = Vec::new();
    for ring in m.rings() {
        let n = ring.len();
        for (k, e) in ring.iter().enumerate() {
            let (prev, next) = (&ring[(k + n - 1) % n], &ring[(k + 1) % n]);
            if !spec.count.is_empty() {
                let n = f64::from(u8::from(corner_angle(prev, e) < 180.0) + u8::from(corner_angle(e, next) < 180.0));
                if spec.own.iter().all(|(c, v)| compare(e.len(), c, *v)) && spec.count.iter().all(|(c, v)| compare_f(n, c, *v)) {
                    out.push(*e);
                }
                continue;
            }
            if spec.own.iter().all(|(c, v)| compare(e.len(), c, *v)) && end_ok(corner_angle(prev, e), prev, 0) && end_ok(corner_angle(e, next), next, 1) {
                out.push(*e);
            }
        }
    }
    out
}

/// SIZE BY d on rectilinear shapes: every edge moved out by `d`, corners square. The union of the pieces each
/// grown by `d` is exactly that (the Minkowski sum with a square of side 2d), and merges shapes closer than 2d.
fn grow(a: &Merged, d: i32) -> Merged {
    let t: Vec<Rect> = a.tiles.iter().map(|t| grown(t, d)).collect();
    Merged::from_tiles(&t)
}

/// `a` grown by `d` in steps of `st`, cut back to `b` after each. The growth crosses a gap of `b` only when it is
/// smaller than a step, so parts of `b` further apart than that are done one by one, each until nothing changes:
/// on a block a wire is full after a few of the steps, and only the long ones need them all.
fn grow_inside(a: &Merged, b: &Merged, d: i64, st: i64) -> Merged {
    // half a step on each side: parts a whole step or more apart stay apart (wires closer than two steps are common)
    let near = grow(b, ((st.min(d).max(0) + 1) / 2) as i32);
    let idx = RegionIndex::build(&near.tiles);
    let mut part = vec![0usize; near.tiles.len()];
    let groups = components(&near);
    for (g, c) in groups.iter().enumerate() {
        for &i in c {
            part[i] = g;
        }
    }
    // a tile lies in one part as a whole: the parts are `b` grown
    let split = |tiles: &[Rect]| {
        let mut out = vec![Vec::new(); groups.len()];
        for t in tiles {
            let at = idx.overlaps(t).into_iter().next().expect("a shape within b lies in b grown");
            out[part[at as usize]].push(*t);
        }
        out
    };
    let mut done: Vec<Rect> = Vec::new();
    for (sa, sb) in split(&a.tiles).into_iter().zip(split(&b.tiles)).filter(|(sa, _)| !sa.is_empty()) {
        let mut cur = Merged::from_tiles(&sa);
        let mut left = d;
        while left > 0 {
            let k = st.min(left);
            let next = Merged::from_tiles(&boolean::boolean(&grow(&cur, k as i32).tiles, &sb, Op::And));
            left -= k;
            if next.tiles == cur.tiles {
                break;
            }
            cur = next;
        }
        done.extend(cur.tiles);
    }
    Merged::from_tiles(&done)
}

/// The sides a `GROW L LEFT BY n ...` or `L SHRINK TOP BY n ...` names, in order (0 left, 1 bottom, 2 right, 3 top), each
/// once; None for any other form.
fn side_moves(form: &str) -> Option<Vec<usize>> {
    let w: Vec<&str> = form.split(' ').collect();
    let (["GROW" | "SHRINK", "L", rest @ ..] | ["L", "GROW" | "SHRINK", rest @ ..]) = &w[..] else { return None };
    let mut sides = Vec::new();
    for c in rest.chunks(3) {
        let [side, "BY", "n"] = c else { return None };
        let k = ["LEFT", "BOTTOM", "RIGHT", "TOP"].iter().position(|s| s == side)?;
        if sides.contains(&k) {
            return None;
        }
        sides.push(k);
    }
    (!sides.is_empty()).then_some(sides)
}

/// Every edge facing left, down, right, up moved out by its own distance (`by` in that order).
fn grow_sides(a: &Merged, by: [i32; 4]) -> Merged {
    let t: Vec<Rect> = a.tiles.iter().map(|t| Rect { x0: t.x0 - by[0], y0: t.y0 - by[1], x1: t.x1 + by[2], y1: t.y1 + by[3] }).collect();
    Merged::from_tiles(&t)
}

/// Every edge facing left, down, right, up moved in by its own distance: the complement of the complement grown, which
/// grows to the right where a left edge moves in.
fn shrink_sides(a: &Merged, by: [i32; 4]) -> Merged {
    let Some(ext) = bbox_of(&a.tiles) else { return Merged::from_tiles(&[]) };
    let frame = grown(&ext, by.iter().max().copied().unwrap_or(0).saturating_add(1));
    let outside = Merged::from_tiles(&boolean::boolean(&[frame], &a.tiles, Op::Not));
    let cut = grow_sides(&outside, [by[2], by[3], by[0], by[1]]);
    Merged::from_tiles(&boolean::boolean(&a.tiles, &cut.tiles, Op::Not))
}

/// SIZE BY -d: every edge moved in by `d`; parts narrower than 2d vanish. The complement of the complement grown.
fn shrink(a: &Merged, d: i32) -> Merged {
    let Some(ext) = bbox_of(&a.tiles) else { return Merged::from_tiles(&[]) };
    let frame = grown(&ext, d.saturating_add(1));
    let outside = boolean::boolean(&[frame], &a.tiles, Op::Not);
    let out_grown: Vec<Rect> = outside.iter().map(|t| grown(t, d)).collect();
    Merged::from_tiles(&boolean::boolean(&a.tiles, &out_grown, Op::Not))
}

/// A check's head (operation, operands in order, its first comparison) and its options as an order-free set:
/// the deck language lets options come in any order, operands not. Each option word is one element, a
/// comparison joins the word before it (`ABUT < 90`); a multi-word option (`INSIDE ALSO`) is its words.
fn fmt_num(v: f64) -> String {
    if v.fract() == 0.0 && v.abs() < 1e15 { format!("{}", v as i64) } else { format!("{v}") }
}

pub fn check_head(its: &[Item]) -> Option<(String, Vec<String>)> {
    let k = its.iter().position(|i| matches!(i, Item::Cmp(_)))?;
    let mut end = k + 2; // the comparison and its value
    if its.get(k + 2).is_some_and(|i| matches!(i, Item::Cmp(_))) {
        end = k + 4; // a range: >= a <= b
    }
    let head = level_form(&its[..end.min(its.len())]);
    // each word is its own option; a comparison belongs to the word before it
    let mut opts: Vec<String> = Vec::new();
    let mut i = end;
    while i < its.len() {
        match &its[i] {
            Item::Words(w) => opts.extend(w.iter().cloned()),
            Item::Num(v) => opts.push(fmt_num(*v)),
            Item::Cmp(c) => {
                let v = match its.get(i + 1) {
                    Some(Item::Num(v)) => fmt_num(*v),
                    Some(x) => level_form(std::slice::from_ref(x)),
                    None => String::new(),
                };
                match opts.last_mut() {
                    Some(o) => *o = format!("{o} {c} {v}"),
                    None => opts.push(format!("{c} {v}")),
                }
                i += 1;
            }
            x => opts.push(level_form(std::slice::from_ref(x))),
        }
        i += 1;
    }
    Some((head, opts))
}

/// The form of one level: layers and groups as `L`, values as `n`; a prefix `OR` of three or more keeps
/// its operands (`OR L L L`).
pub fn level_form(its: &[Item]) -> String {
    let v: Vec<String> = its
        .iter()
        .map(|i| match i {
            Item::Layer(_) | Item::Group(_) => "L".to_string(),
            Item::Num(_) | Item::Var(_) => "n".to_string(),
            Item::Str(_) => "s".to_string(),
            Item::Words(w) => w.join(" "),
            Item::Cmp(c) | Item::Sym(c) => c.clone(),
            Item::Bracket(_) => "[..]".to_string(),
        })
        .collect();
    v.join(" ")
}

/// SPACE or NOTCH among a one-layer EXT's options, taken out: `Some(true)` NOTCH (pairs within one polygon),
/// `Some(false)` SPACE (pairs between two). On any other measurement, or with CONNECTED, the form is not run.
#[inline(never)]
fn take_space_notch(have: &mut Vec<String>, head: &str, nops: usize, conn: bool) -> Result<Option<bool>, String> {
    let Some(p) = have.iter().position(|h| h == "SPACE" || h == "NOTCH") else { return Ok(None) };
    if !(head.starts_with("EXT L ") && nops == 1) || conn {
        return Err(format!("form not run: {head} with options {{{}}}", have.join(", ")));
    }
    let notch = have[p] == "NOTCH";
    have.remove(p);
    Ok(Some(notch))
}

/// `PERIMETER L` and one or more `cmp n` (`!=` among them).
#[inline(never)]
fn perimeter_form(f: &str) -> bool {
    let Some(rest) = f.strip_prefix("PERIMETER L ") else { return false };
    let w: Vec<&str> = rest.split(' ').collect();
    w.chunks(2).all(|c| c.len() == 2 && ["<", "<=", ">", ">=", "==", "!="].contains(&c[0]) && c[1] == "n")
}

/// The edges ending at one point: each with its direction away from the point.
type EndsAt<'a> = HashMap<(i32, i32), Vec<(i32, i32, &'a Edge)>>;

/// The corner squares of `EXPAND EDGE ... CORNER FILL` (see its arm): at each point where exactly two edges meet at a
/// right angle, the square in the quadrant facing neither edge, `o` deep where that quadrant is outside both edges,
/// `i` where inside both. Collinear meetings add nothing. Three or more ends at a point, overlapping edges, or a
/// quadrant outside one edge and inside the other (two shapes touching at a corner) have no settled fill: `Err`.
fn corner_fill(e: &[Edge], i: i32, o: i32) -> Result<Vec<Rect>, String> {
    let mut at: EndsAt = HashMap::new();
    for x in e {
        let d = ((x.b.0 - x.a.0).signum(), (x.b.1 - x.a.1).signum());
        at.entry(x.a).or_default().push((d.0, d.1, x));
        at.entry(x.b).or_default().push((-d.0, -d.1, x));
    }
    let mut out = Vec::new();
    for (p, v) in at {
        match v.as_slice() {
            [_] => {}
            [(ax, ay, ea), (bx, by, eb)] => {
                if (*ax, *ay) == (-*bx, -*by) {
                    continue;
                }
                if (*ax, *ay) == (*bx, *by) {
                    return Err("with overlapping edges (no settled corner fill)".into());
                }
                // the quadrant facing neither edge
                let q = (-(ax + bx), -(ay + by));
                // inside or outside of each edge: its outward normal against the quadrant's side of it
                let side = |ed: &Edge| {
                    let (ox, oy) = crate::drc::outward_edge(ed);
                    if ed.axis() == Axis::Horizontal { oy.signum() == i64::from(q.1) } else { ox.signum() == i64::from(q.0) }
                };
                let (sa, sb) = (side(ea), side(eb));
                if sa != sb {
                    return Err("with a corner outside one edge and inside the other (no settled corner fill)".into());
                }
                let s = if sa { o } else { i };
                if s > 0 {
                    let (x0, x1) = if q.0 > 0 { (p.0, p.0 + s) } else { (p.0 - s, p.0) };
                    let (y0, y1) = if q.1 > 0 { (p.1, p.1 + s) } else { (p.1 - s, p.1) };
                    out.push(Rect { x0, y0, x1, y1 });
                }
            }
            _ => return Err("with three or more edge ends at one point (no settled corner fill)".into()),
        }
    }
    Ok(out)
}

/// A distance range (each end inclusive or not) and the least shared projection.
#[derive(Default)]
struct Range {
    lo: Option<(i64, bool)>,
    hi: Option<(i64, bool)>,
    proj: i64,
    /// EXTENDED: how far each edge is widened at each end for the facing test.
    ext: i64,
}

impl Range {
    fn holds(&self, d: i64) -> bool {
        let lo = self.lo.is_none_or(|(v, inc)| if inc { d >= v } else { d > v });
        let hi = self.hi.is_none_or(|(v, inc)| if inc { d <= v } else { d < v });
        lo && hi
    }
}

/// One measured pair: edge `a` of the first set, edge `b` of the second (or the same) set, their shared run
/// `lo..hi` along the axis, and the distance square across.
struct Pair {
    a: usize,
    b: usize,
    lo: i32,
    hi: i32,
    dist: i64,
}

/// Parallel, opposite edges that project onto each other by at least `proj`, `d` apart with `d` in range
/// (never 0). External: each edge's outside faces the other. Internal: each edge's inside faces the other
/// (`eb` None: pairs within `ea`). Measured whatever lies between (the reference measures through a
/// shielding shape unless told to exclude it).
fn opposite_pairs(ea: &[Edge], eb: Option<&[Edge]>, internal: bool, r: &Range) -> Vec<Pair> {
    let same = eb.is_none();
    let eb = eb.unwrap_or(ea);
    let mut out = Vec::new();
    // the edges of eb that can be in range of a: an upper limit bounds both how far apart the two lines are and,
    // with the widening, how far past each other their ends may lie. No limit: all of them.
    let idx = r.hi.map(|(hi, _)| {
        let boxes: Vec<Rect> = eb.iter().map(bbox_edge).collect();
        (RegionIndex::build(&boxes), i32::try_from(hi.max(2 * r.ext) + 1).unwrap_or(i32::MAX / 4))
    });
    for (i, a) in ea.iter().enumerate() {
        let near: Vec<usize> = match &idx {
            Some((x, reach)) => {
                let mut v: Vec<usize> = x.overlaps(&grown(&bbox_edge(a), *reach)).into_iter().map(|j| j as usize).collect();
                v.sort_unstable();
                v
            }
            None => (0..eb.len()).collect(),
        };
        for j in near {
            let b = &eb[j];
            if (same && j <= i) || a.axis() != b.axis() || a.dir() == b.dir() {
                continue;
            }
            let h = a.axis() == Axis::Horizontal;
            let span = |e: &Edge| if h { (e.a.0.min(e.b.0), e.a.0.max(e.b.0)) } else { (e.a.1.min(e.b.1), e.a.1.max(e.b.1)) };
            let ((a0, a1), (b0, b1)) = (span(a), span(b));
            let x = i32::try_from(r.ext).unwrap_or(i32::MAX / 4);
            let (lo, hi) = ((a0 - x).max(b0 - x), (a1 + x).min(b1 + x));
            if i64::from(hi) - i64::from(lo) < r.proj.max(1) {
                continue;
            }
            // signed offset from a's line to b's line, and a's outward normal along it
            let off = if h { i64::from(b.a.1) - i64::from(a.a.1) } else { i64::from(b.a.0) - i64::from(a.a.0) };
            let oa = { let o = crate::drc::outward_edge(a); if h { o.1 } else { o.0 } };
            let ob = { let o = crate::drc::outward_edge(b); if h { o.1 } else { o.0 } };
            let facing = if internal { oa * off < 0 && ob * -off < 0 } else { oa * off > 0 && ob * -off > 0 };
            let d = off.abs();
            if d == 0 || !facing || !r.holds(d) {
                continue;
            }
            out.push(Pair { a: i, b: j, lo, hi, dist: d });
        }
    }
    out
}

/// The operand an edge selection picks its edges from: L of `[NOT] ANGLE|LENGTH L ...`, `L [NOT] ANGLE|LENGTH ...`
/// and `L [NOT] COINCIDENT|TOUCH|INSIDE|OUTSIDE [...] EDGE ...`, or of L alone. Each keeps edges of L or parts of them.
fn picked_from(its: &[Item]) -> Option<&Item> {
    let operand = |x: &Item| matches!(x, Item::Layer(_) | Item::Group(_));
    let bare = |w: &[String]| w.iter().map(String::as_str).filter(|x| *x != "NOT").map(str::to_string).collect::<Vec<_>>();
    let by_value = |w: &[String]| matches!(bare(w).iter().map(String::as_str).collect::<Vec<_>>()[..], ["ANGLE" | "LENGTH"]);
    let by_place = |w: &[String]| {
        let w = bare(w);
        w.last().is_some_and(|x| x == "EDGE") && matches!(w[0].as_str(), "COIN" | "TOUCH" | "INSIDE" | "OUTSIDE")
    };
    match its {
        [l] if operand(l) => Some(l),
        [Item::Words(w), l, ..] if by_value(w) && operand(l) => Some(l),
        [l, Item::Words(w), ..] if (by_value(w) || by_place(w)) && operand(l) => Some(l),
        _ => None,
    }
}

/// INT of one polygon layer measures a width: of the pairs over its edges `e`, those whose two edges bound one polygon.
/// The far sides of two polygons face each other from inside too, across both shapes and the space between.
fn within_one_polygon(pairs: &mut Vec<Pair>, e: &[Edge], m: &Merged) {
    if pairs.is_empty() {
        return;
    }
    let mut of_tile = vec![0usize; m.tiles.len()];
    for (k, c) in components(m).iter().enumerate() {
        for &t in c {
            of_tile[t] = k;
        }
    }
    // the unit square inside the edge at its lower end
    let polygon = |e: &Edge| {
        let (ox, oy) = crate::drc::outward_edge(e);
        let (x, y) = (e.a.0.min(e.b.0) - i32::from(ox > 0), e.a.1.min(e.b.1) - i32::from(oy > 0));
        m.idx.overlaps(&Rect { x0: x, y0: y, x1: x + 1, y1: y + 1 }).first().map(|&t| of_tile[t as usize])
    };
    pairs.retain(|p| polygon(&e[p.a]) == polygon(&e[p.b]));
}

/// The part `lo..hi` (along its axis) of edge `e`, as `(x1, y1, x2, y2)` in the edge's direction.
fn seg_of(e: &Edge, lo: i32, hi: i32) -> [i32; 4] {
    let p = part(e, lo, hi);
    [p.a.0, p.a.1, p.b.0, p.b.1]
}

/// The parts of `edges` that `m` leaves open on their outer side. `whole`: an edge open anywhere stays as it is
/// (an edge to be widened at its ends is widened from its own ends, not from where a cover stops).
fn uncovered(edges: &[Edge], m: &Merged, whole: bool) -> Vec<Edge> {
    let open = edges.iter().map(|e| (e, open_runs(e, m))).filter(|(_, v)| !v.is_empty());
    if whole {
        open.map(|(e, _)| *e).collect()
    } else {
        open.flat_map(|(e, v)| v.into_iter().map(move |(lo, hi)| part(e, lo, hi))).collect()
    }
}

/// Clipped to the edge itself: a run found with EXTENDED edges can reach past the edge's ends.
fn part(e: &Edge, lo: i32, hi: i32) -> Edge {
    let h = e.axis() == Axis::Horizontal;
    let (e0, e1) = if h { (e.a.0.min(e.b.0), e.a.0.max(e.b.0)) } else { (e.a.1.min(e.b.1), e.a.1.max(e.b.1)) };
    let (lo, hi) = (lo.clamp(e0, e1), hi.clamp(e0, e1));
    let fwd = if h { e.b.0 > e.a.0 } else { e.b.1 > e.a.1 };
    let (s, t) = if fwd { (lo, hi) } else { (hi, lo) };
    if h { Edge { a: (s, e.a.1), b: (t, e.a.1) } } else { Edge { a: (e.a.0, s), b: (e.a.0, t) } }
}

/// The measured parts of the edges of `ea`: per edge, the union of its measured runs (each pair's `a` side,
/// and its `b` side too when both come from `ea`).
/// The parts of the edges of `ea` nearer to a facing edge of `eb` than the upper limit, by the nearest point of that edge:
/// the run the two share and, past the other's end, as far as the corner there is in range. A pair with no shared run counts too.
/// Nothing between shields. `lo..hi` are on the edge of `ea`.
fn near_parts(ea: &[Edge], eb: &[Edge], r: &Range) -> Vec<Pair> {
    let Some((lim, _)) = r.hi else { return Vec::new() };
    let boxes: Vec<Rect> = eb.iter().map(bbox_edge).collect();
    let idx = RegionIndex::build(&boxes);
    let reach = i32::try_from(lim + 1).unwrap_or(i32::MAX / 4);
    let mut out = Vec::new();
    for (i, a) in ea.iter().enumerate() {
        let mut near: Vec<usize> = idx.overlaps(&grown(&bbox_edge(a), reach)).into_iter().map(|j| j as usize).collect();
        near.sort_unstable();
        for j in near {
            let b = &eb[j];
            if a.axis() != b.axis() || a.dir() == b.dir() {
                continue;
            }
            let h = a.axis() == Axis::Horizontal;
            let span = |e: &Edge| if h { (e.a.0.min(e.b.0), e.a.0.max(e.b.0)) } else { (e.a.1.min(e.b.1), e.a.1.max(e.b.1)) };
            let ((a0, a1), (b0, b1)) = (span(a), span(b));
            let off = if h { i64::from(b.a.1) - i64::from(a.a.1) } else { i64::from(b.a.0) - i64::from(a.a.0) };
            let o = crate::drc::outward_edge(a);
            let d = off.abs();
            if (if h { o.1 } else { o.0 }) * off <= 0 || !r.holds(d) {
                continue;
            }
            // how far past an end of b that end stays in range: where the distance is the limit, at the nearest grid point
            let room = (lim * lim - d * d).max(0);
            let root = room.isqrt();
            let past = i32::try_from(root + i64::from(room - root * root > root)).unwrap_or(i32::MAX / 4);
            let (lo, hi) = (a0.max(b0.saturating_sub(past)), a1.min(b1.saturating_add(past)));
            if lo < hi {
                out.push(Pair { a: i, b: j, lo, hi, dist: d });
            }
        }
    }
    out
}

fn measured_parts(ea: &[Edge], pairs: &[Pair], both: bool) -> Vec<Edge> {
    let mut runs: BTreeMap<usize, Vec<(i32, i32)>> = BTreeMap::new();
    for p in pairs {
        runs.entry(p.a).or_default().push((p.lo, p.hi));
        if both {
            runs.entry(p.b).or_default().push((p.lo, p.hi));
        }
    }
    let mut out = Vec::new();
    for (i, mut v) in runs {
        v.sort_unstable();
        let mut cur = v[0];
        for &(lo, hi) in &v[1..] {
            if lo <= cur.1 {
                cur.1 = cur.1.max(hi);
            } else {
                out.push(part(&ea[i], cur.0, cur.1));
                cur = (lo, hi);
            }
        }
        out.push(part(&ea[i], cur.0, cur.1));
    }
    out
}

/// An edge layer's value: rectilinear when no edge is angled.
fn edges_value(e: Vec<Edge>) -> Value {
    if e.iter().all(|x| x.a.0 == x.b.0 || x.a.1 == x.b.1) {
        Value::Edges(Arc::new(e))
    } else {
        Value::AngledEdges(Arc::new(e))
    }
}

/// A value's edges at any angle: a polygon layer's boundary (the solid on the left of each edge), or an edge
/// layer as it is.
fn angled_edges(v: Value) -> Result<Arc<Vec<Edge>>, String> {
    match v {
        Value::Edges(e) | Value::AngledEdges(e) => Ok(e),
        Value::Angled(ps) => Ok(Arc::new(
            ps.iter().flat_map(|p| std::iter::once(&p.hull).chain(&p.holes)).flat_map(|r| r.windows(2).map(|w| Edge { a: w[0], b: w[1] })).collect(),
        )),
        v => Ok(Arc::new(as_poly(v)?.edges())),
    }
}

/// Position along edge `e` (a dot product with its direction): orders points on it.
fn along(e: &Edge, p: (i32, i32)) -> i128 {
    crate::layout::seg::dot(e.a, e.b, p)
}

/// A run along an edge: its two end points.
type Run = ((i32, i32), (i32, i32));

/// Edges or polygons found by place. Only one whose box meets an edge's box can meet the edge, so a whole layer
/// asked about each edge of another is not walked through every time.
struct Near<'b, T> {
    all: &'b [T],
    index: RegionIndex,
}

impl<'b, T> Near<'b, T> {
    fn new(all: &'b [T], box_of: impl Fn(&T) -> Rect) -> Self {
        let boxes: Vec<Rect> = all.iter().map(box_of).collect();
        Near { all, index: RegionIndex::build(&boxes) }
    }

    /// Those whose box meets the box of `e`, touching included, in the order given.
    fn to(&self, e: &Edge) -> Vec<&'b T> {
        self.at(&edge_box(e))
    }

    /// Those whose box meets `r`, touching included, in the order given.
    fn at(&self, r: &Rect) -> Vec<&'b T> {
        // one unit larger: the index finds a positive overlap only
        self.index.overlaps(&grown(r, 1)).into_iter().map(|k| &self.all[k as usize]).collect()
    }
}

fn edge_box(e: &Edge) -> Rect {
    Rect { x0: e.a.0.min(e.b.0), y0: e.a.1.min(e.b.1), x1: e.a.0.max(e.b.0), y1: e.a.1.max(e.b.1) }
}

/// A polygon layer and its boundary edges, found by place.
struct NearSides<'b> {
    polys: Near<'b, Polygon>,
    bounds: Near<'b, Edge>,
}

impl<'b> NearSides<'b> {
    fn new(b: &'b [Polygon], bounds: &'b [Edge]) -> Self {
        NearSides { polys: Near::new(b, hull_box), bounds: Near::new(bounds, edge_box) }
    }
}

/// The parts of `e` lying on an edge of `b` (either direction), merged, in `e`'s direction.
fn coin_parts<'f>(e: &Edge, b: impl IntoIterator<Item = &'f Edge>) -> Vec<Run> {
    use crate::layout::seg::{intersection, Crossing};
    let mut runs: Vec<Run> = b
        .into_iter()
        .filter_map(|f| match intersection((e.a, e.b), (f.a, f.b)) {
            Crossing::Overlap(p, q) => Some(if along(e, p) <= along(e, q) { (p, q) } else { (q, p) }),
            _ => None,
        })
        .collect();
    runs.sort_by_key(|r| along(e, r.0));
    let mut out: Vec<Run> = Vec::new();
    for r in runs {
        match out.last_mut() {
            Some(l) if along(e, r.0) <= along(e, l.1) => {
                if along(e, r.1) > along(e, l.1) {
                    l.1 = r.1;
                }
            }
            _ => out.push(r),
        }
    }
    out
}

/// The parts of `e` outside the sorted, merged runs `on`.
fn gaps(e: &Edge, on: &[Run]) -> Vec<Edge> {
    let mut out = Vec::new();
    let mut cur = e.a;
    for &(p, q) in on {
        if along(e, p) > along(e, cur) {
            out.push(Edge { a: cur, b: p });
        }
        cur = q;
    }
    if along(e, e.b) > along(e, cur) {
        out.push(Edge { a: cur, b: e.b });
    }
    out
}

/// The edges of polygons, holes included.
fn boundary_edges(b: &[Polygon]) -> Result<Vec<Edge>, String> {
    Ok(angled_edges(Value::Angled(Arc::new(b.to_vec())))?.to_vec())
}

/// The parts of edge `e` with the polygons `b` on both sides (`inside`) or on neither side (not `inside`); `neg`
/// the rest of `e` instead. `e` is cut where it meets `b`'s boundary; a part on that boundary has `b` on one
/// side only, so it is neither; any other part is decided at its midpoint. A crossing between grid points is
/// not run.
fn angled_parts_by_sides(e: &Edge, b: &NearSides, inside: bool, neg: bool) -> Result<Vec<Edge>, String> {
    use crate::layout::seg::{intersection, Crossing};
    // a polygon away from the edge's box holds no point of the edge
    let (polys, bounds) = (b.polys.to(e), b.bounds.to(e));
    let mut cuts = vec![e.a, e.b];
    for f in &bounds {
        match intersection((e.a, e.b), (f.a, f.b)) {
            Crossing::Point(p) => cuts.push(p.on_grid().ok_or_else(|| refused(ba::Refusal::OffGrid { x: p.x, y: p.y, den: p.den }))?),
            Crossing::Overlap(p, q) => cuts.extend([p, q]),
            Crossing::None => {}
        }
    }
    cuts.sort_by_key(|p| along(e, *p));
    cuts.dedup();
    let on = coin_parts(e, bounds.iter().copied());
    let mut out: Vec<Edge> = Vec::new();
    for w in cuts.windows(2) {
        let (p, q) = (w[0], w[1]);
        let mid = (i64::from(p.0) + i64::from(q.0), i64::from(p.1) + i64::from(q.1));
        let on_b = on.iter().any(|r| along(e, r.0) <= along(e, p) && along(e, q) <= along(e, r.1));
        let class = if on_b { None } else { Some(inside_doubled(mid, &polys)) };
        let hit = class == Some(inside);
        if hit != neg {
            match out.last_mut() {
                Some(l) if l.b == p => l.b = q,
                _ => out.push(Edge { a: p, b: q }),
            }
        }
    }
    Ok(out)
}

/// Is the point `(x2 / 2, y2 / 2)` inside the polygons (it lies on none of their edges)?
fn inside_doubled(m: (i64, i64), ps: &[&Polygon]) -> bool {
    let mut w = 0i64;
    for r in ps.iter().flat_map(|p| std::iter::once(&p.hull).chain(&p.holes)) {
        for s in r.windows(2) {
            let (a, b) = ((2 * i64::from(s[0].0), 2 * i64::from(s[0].1)), (2 * i64::from(s[1].0), 2 * i64::from(s[1].1)));
            let c = i128::from(b.0 - a.0) * i128::from(m.1 - a.1) - i128::from(b.1 - a.1) * i128::from(m.0 - a.0);
            if a.1 <= m.1 && b.1 > m.1 && c > 0 {
                w += 1;
            } else if a.1 > m.1 && b.1 <= m.1 && c < 0 {
                w -= 1;
            }
        }
    }
    w > 0
}

/// `angle(e) cmp n` for an edge's angle to the x axis (0 to 90 degrees), decided exactly where `n` is 0, 45 or
/// 90; `None` for any other `n` on an angled edge (its angle is irrational in general).
fn angle_holds(e: &Edge, cmp: &str, n: f64) -> Option<bool> {
    let (dx, dy) = ((i64::from(e.b.0) - i64::from(e.a.0)).abs(), (i64::from(e.b.1) - i64::from(e.a.1)).abs());
    // the edge's angle against n: Less, Equal or Greater
    let ord = if dx == 0 || dy == 0 {
        let a = if dy == 0 { 0.0 } else { 90.0 };
        a.partial_cmp(&n)?
    } else if n == 0.0 {
        std::cmp::Ordering::Greater
    } else if n == 90.0 {
        std::cmp::Ordering::Less
    } else if n == 45.0 {
        dy.cmp(&dx)
    } else {
        return None;
    };
    use std::cmp::Ordering::*;
    Some(match cmp {
        "<" => ord == Less,
        "<=" => ord != Greater,
        ">" => ord == Greater,
        ">=" => ord != Less,
        "==" => ord == Equal,
        _ => return None,
    })
}

/// The end of the reason a form with no any-angle reading gives (the form is added after it).
const ANGLED_FORM: &str = "in a form not run on angled shapes";

/// An operand of the any-angle measurement as the evaluator holds it.
enum AnyOperand {
    Polys(Arc<Vec<Polygon>>),
    Edges(Vec<((i32, i32), (i32, i32))>),
}

impl AnyOperand {
    fn view(&self) -> any_measure::Operand<'_> {
        match self {
            AnyOperand::Polys(p) => any_measure::Operand::Polys(p),
            AnyOperand::Edges(e) => any_measure::Operand::Edges(e),
        }
    }
    fn polys(&self) -> Option<&[Polygon]> {
        match self {
            AnyOperand::Polys(p) => Some(p),
            AnyOperand::Edges(_) => None,
        }
    }
}

/// EXT / INT / ENC on operands holding angled shapes or angled edges ([`any_measure`]): the measured pairs, or
/// with REGION the union of their exact regions. ENC runs only on polygon layers where every shape of the inner
/// layer lies inside the outer one (a shape crossing the enclosing layer has no settled reading here, as with
/// REGION on orthogonal shapes). A REGION pair whose region holds material of the measured polygon layers (EXT: a
/// shape between the two edges; INT: a gap; ENC: anything but the band between the two layers) is left out, as
/// the orthogonal measurement leaves such a pair out; an edge layer carries no material to check.
/// Whether polygons of `a` and `b` touch without sharing area there: a pair of polygons in contact with no area
/// in common, or an edge of `a` lying on an edge of `b` with the two on opposite sides.
fn touch_without_overlap(a: &[Polygon], b: &[Polygon]) -> Result<bool, String> {
    use crate::layout::seg::{intersection, Crossing};
    for p in a {
        let pb = hull_box(p);
        for q in b.iter().filter(|q| boxes_meet(&pb, &hull_box(q))) {
            let (edge, point) = contact_angled(p, std::slice::from_ref(q));
            if (edge || point) && ba::boolean_polygons(std::slice::from_ref(p), std::slice::from_ref(q), Op::And).map_err(refused)?.is_empty() {
                return Ok(true);
            }
            for r in std::iter::once(&p.hull).chain(&p.holes) {
                for s in r.windows(2) {
                    for t in std::iter::once(&q.hull).chain(&q.holes).flat_map(|r| r.windows(2)) {
                        if let Crossing::Overlap(..) = intersection((s[0], s[1]), (t[0], t[1])) {
                            let (u, v) = ((s[1].0 - s[0].0, s[1].1 - s[0].1), (t[1].0 - t[0].0, t[1].1 - t[0].1));
                            // opposite directions: the solids (on the left of each) lie on opposite sides
                            if i64::from(u.0) * i64::from(v.0) + i64::from(u.1) * i64::from(v.1) < 0 {
                                return Ok(true);
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(false)
}

/// EXT / INT / ENC at any angle. `between` (INT A B): only the pairs with one edge on A's boundary and the other
/// on B's. `abut_over_zero` (ABUT > 0 < a): the collinear touching pairs (angle 0) are left out.
fn any_angle_check_between(
    form: &str,
    spec: &any_measure::Spec,
    ops: &[AnyOperand],
    region: bool,
    conn: Option<&(bool, Vec<Vec<usize>>)>,
    overlap: Option<&[Polygon]>,
    abut_over_zero: bool,
) -> Result<Value, String> {
    let (a, b) = (&ops[0], ops.get(1));
    if spec.kind == any_measure::Kind::Enc && b.and_then(AnyOperand::polys).is_none() {
        return Err(format!("form not run: {form} on angled shapes needs two polygon layers"));
    }
    // ENC of an inner edge layer: measured where every inner edge lies inside or on the outer layer; a part outside
    // it (which the polygon reading reports as a meeting at distance 0) has no settled reading for a bare edge
    if spec.kind == any_measure::Kind::Enc {
        if let (AnyOperand::Edges(es), Some(pb)) = (a, b.and_then(AnyOperand::polys)) {
            let bounds = boundary_edges(pb)?;
            let near = NearSides::new(pb, &bounds);
            for &(p, q) in es.iter() {
                if !angled_parts_by_sides(&Edge { a: p, b: q }, &near, false, false)?.is_empty() {
                    return Err(format!("form not run: {form} with an inner edge outside the outer layer"));
                }
            }
        }
    }
    let mut found = any_measure::measure_ops(spec, a.view(), b.map(AnyOperand::view))?;
    if abut_over_zero {
        found.retain(|f| !(f.touch && f.parallel));
    }
    // INT of two layers: the pairs with some of their overlap between the two edges (a touching pair is at a crossing: in it)
    if let Some(o) = overlap {
        let bb = |e: ((i32, i32), (i32, i32))| Rect { x0: e.0 .0.min(e.1 .0), y0: e.0 .1.min(e.1 .1), x1: e.0 .0.max(e.1 .0), y1: e.0 .1.max(e.1 .1) };
        let mut kept = Vec::new();
        for f in found {
            let r = crate::mask_rules::between_edges(&bb(f.e1), &bb(f.e2));
            let q = [Polygon { hull: vec![(r.x0, r.y0), (r.x1, r.y0), (r.x1, r.y1), (r.x0, r.y1), (r.x0, r.y0)], holes: Vec::new() }];
            let near: Vec<Polygon> = o.iter().filter(|p| boxes_meet(&hull_box(p), &r)).cloned().collect();
            if f.touch || (!near.is_empty() && !ba::boolean_polygons(&q, &near, Op::And).map_err(refused)?.is_empty()) {
                kept.push(f);
            }
        }
        found = kept;
    }
    // CONNECTED: pairs whose two polygons are on one net; NOT CONNECTED: on two. As on orthogonal shapes, a pair of
    // one edge with itself (abutting shapes, a point touch) is not run.
    if let Some((same, nets)) = conn {
        let net = |(l, k): (u8, usize)| nets.get(usize::from(l)).or(nets.first()).and_then(|n| n.get(k)).copied();
        let mut kept = Vec::new();
        for f in found {
            let (n1, n2) = (net(f.p1), net(f.p2));
            if f.value == 0 && (f.e1 == f.e2 || f.e1 == (f.e2.1, f.e2.0) || n1.is_none() || n2.is_none()) {
                return Err(format!("form not run: {form} CONNECTED on abutting or point-touching shapes"));
            }
            let (Some(n1), Some(n2)) = (n1, n2) else { return Err(format!("form not run: {form} CONNECTED on a pair without its polygons")) };
            if (n1 == n2) == *same {
                kept.push(f);
            }
        }
        found = kept;
    }
    if !region {
        return Ok(Value::Results(Arc::new(
            found
                .iter()
                .map(|f| Marker::Edges { a: [f.e1.0 .0, f.e1.0 .1, f.e1.1 .0, f.e1.1 .1], b: [f.e2.0 .0, f.e2.0 .1, f.e2.1 .0, f.e2.1 .1], value: f.value })
                .collect(),
        )));
    }
    // the material a region may not hold (EXT), or must lie in (INT, the outer layer of ENC)
    let pa = a.polys().unwrap_or(&[]);
    let pb = b.and_then(AnyOperand::polys).unwrap_or(&[]);
    let all: Vec<Polygon> = ba::boolean_polygons(pa, pb, Op::Or).map_err(refused)?;
    let mut quads: Vec<Vec<(i32, i32)>> = Vec::new();
    for f in &found {
        let q = any_measure::region_quad(f, spec.opposite)?;
        let qp = [Polygon { hull: q.clone(), holes: Vec::new() }];
        let held = match spec.kind {
            any_measure::Kind::Ext => ba::boolean_polygons(&qp, &all, Op::And),
            any_measure::Kind::Int if a.polys().is_some() => ba::boolean_polygons(&qp, &all, Op::Not),
            any_measure::Kind::Int => Ok(Vec::new()),
            // the band between the inner shape's outside and the outer shape's inside
            any_measure::Kind::Enc => match ba::boolean_polygons(&qp, pb, Op::Not) {
                Ok(o) if o.is_empty() => ba::boolean_polygons(&qp, pa, Op::And),
                r => r,
            },
        }
        .map_err(refused)?;
        if held.is_empty() {
            quads.push(q);
        }
    }
    let merged = ba::boolean_any(&quads, &[], Op::Or).map_err(refused)?;
    Ok(angled_value(merged))
}

/// A value as a rectilinear polygon layer; an angled layer whose shapes are all rectilinear is one, any other
/// is NOT RUN here (the form has no any-angle reading yet).
fn as_poly(v: Value) -> Result<Arc<Merged>, String> {
    match v {
        Value::Poly(m) => Ok(m),
        // a check with no result: no area under any reading of a result used as a layer
        Value::Results(r) if r.is_empty() => Ok(Arc::new(Merged::from_tiles(&[]))),
        Value::Results(_) => Err("a check result used as a layer".into()),
        Value::Edges(_) | Value::AngledEdges(_) => Err("form not run: an edge layer used as a polygon layer".into()),
        Value::Regions(r) => regions_poly(&r),
        Value::Angled(ps) => match ba::tiles_of(&ps) {
            Some(t) => Ok(Arc::new(Merged::from_tiles(&t))),
            None => {
                let n = ps.iter().filter(|p| ba::tiles_of(std::slice::from_ref(*p)).is_none()).count();
                Err(format!("form not run: a layer with {n} angled polygon(s), {ANGLED_FORM}"))
            }
        },
    }
}

/// A value as exact polygons (any angle).
fn as_polygons(v: Value) -> Result<Arc<Vec<Polygon>>, String> {
    match v {
        Value::Angled(ps) => Ok(ps),
        v => Ok(Arc::new(ba::polygons_of_rects(&as_poly(v)?.tiles))),
    }
}

/// A boolean's polygons as a value: rectilinear again when no angled edge is left.
fn angled_value(ps: Vec<Polygon>) -> Value {
    match ba::tiles_of(&ps) {
        Some(t) => Value::Poly(Arc::new(Merged::from_tiles(&t))),
        None => Value::Angled(Arc::new(ps)),
    }
}

/// A refusal of the any-angle kernel as a NOT RUN reason.
fn refused(r: ba::Refusal) -> String {
    format!("form not run: {r}")
}

/// Twice a polygon's area (its holes taken out): a whole number.
fn area2(p: &Polygon) -> i64 {
    let ring = |r: &[(i32, i32)]| -> i64 { r.windows(2).map(|w| i64::from(w[0].0) * i64::from(w[1].1) - i64::from(w[1].0) * i64::from(w[0].1)).sum() };
    ring(&p.hull) + p.holes.iter().map(|h| ring(h)).sum::<i64>()
}

fn hull_box(p: &Polygon) -> Rect {
    crate::layout::geom::bbox(&p.hull).expect("a polygon has points")
}

/// The closed boxes meet (a point in common is enough).
fn boxes_meet(a: &Rect, b: &Rect) -> bool {
    a.x0 <= b.x1 && b.x0 <= a.x1 && a.y0 <= b.y1 && b.y0 <= a.y1
}

/// SIZE BY `d` (negative: inward) on polygons holding angled edges, as the reference flow's checker sizes them
/// (KLayout `sized`, its default corner mode; KLayout runs the open-PDK decks). Rule, in its steps:
/// 1. every edge moves square across by `d`, the shift rounded so a moved edge stays on the grid where it can:
///    an orthogonal edge by `d` rounded, a 45-degree edge by `round(d / sqrt 2)` units on each axis, any other
///    edge exactly;
/// 2. at a corner that turns away from the moving side (convex for growing, reflex for shrinking) the two moved
///    edges are met; a meeting point more than the shift beyond either moved edge (a bend over 90 degrees) is cut
///    off there, two points; moved edges that cannot meet forward (a reflecting corner) are joined directly;
/// 3. at a corner that turns toward the moving side the moved edges are joined through the old vertex (a loop
///    the merge takes away), and collinear edges just move;
/// 4. every new point is rounded to the grid (half away from zero), and the moved rings are merged, keeping
///    what they wind round at least once.
///
/// The moved ring may cross itself, which the boolean here does not take, so the same region is built from
/// simple pieces: per edge the quadrilateral between it and its moved copy (ending at the points step 2 or 3
/// gave its two corners), per cut-off or directly joined corner the fan between the old vertex and its new
/// points. Growing: the polygon with its pieces; shrinking: the polygon less them. A piece that turns over (two
/// corners of one short edge past each other) is not run. Each polygon is sized on its own, then all merged.
fn size_angled(ps: &[Polygon], d: i32) -> Result<Vec<Polygon>, String> {
    if d == 0 {
        return Ok(ps.to_vec());
    }
    let grow = d > 0;
    let mag = f64::from(d.unsigned_abs());
    let round_pt = |x: f64, y: f64| -> Result<(i32, i32), String> {
        let c = |v: f64| i32::try_from(v.round() as i64).map_err(|_| "form not run: SIZE out of range".to_string());
        Ok((c(x)?, c(y)?))
    };
    let mut out: Vec<Polygon> = Vec::new();
    for p in ps {
        let mut pieces: Vec<Polygon> = Vec::new();
        for r in std::iter::once(&p.hull).chain(&p.holes) {
            let pts = &r[..r.len() - 1];
            let n = pts.len();
            if n < 3 {
                continue;
            }
            // per edge i (pts[i] -> pts[i + 1]): unit direction and shift (the solid is on the left of every ring
            // edge, so growing moves to the right, shrinking to the left)
            let mut dir: Vec<(f64, f64)> = Vec::with_capacity(n);
            let mut shift: Vec<(f64, f64)> = Vec::with_capacity(n);
            for i in 0..n {
                let (a, b) = (pts[i], pts[(i + 1) % n]);
                let (dx, dy) = (f64::from(b.0) - f64::from(a.0), f64::from(b.1) - f64::from(a.1));
                let len = dx.hypot(dy);
                let e = (dx / len, dy / len);
                let nrm = if grow { (e.1, -e.0) } else { (-e.1, e.0) };
                let m = if dx == 0.0 || dy == 0.0 {
                    mag.round()
                } else if dx.abs() == dy.abs() {
                    std::f64::consts::SQRT_2 * (mag * std::f64::consts::FRAC_1_SQRT_2).round()
                } else {
                    mag
                };
                dir.push(e);
                shift.push((nrm.0 * m, nrm.1 * m));
            }
            let cross = |a: (f64, f64), b: (f64, f64)| a.0 * b.1 - a.1 * b.0;
            // the points each vertex j gives (between edge j - 1 and edge j), and whether they close a fan
            let mut at: Vec<(Vec<(i32, i32)>, bool)> = Vec::with_capacity(n);
            for j in 0..n {
                let k = (j + n - 1) % n;
                let (ed, nd, eed, nnd) = (dir[k], shift[k], dir[j], shift[j]);
                let v = (f64::from(pts[j].0), f64::from(pts[j].1));
                let next_len = {
                    let b = pts[(j + 1) % n];
                    (f64::from(b.0) - v.0).hypot(f64::from(b.1) - v.1)
                };
                // the turn, with the reference's slack: under one unit of sideways move over the next edge (at least
                // 100 units long) is no turn
                let t = cross(ed, eed) * if grow { 1.0 } else { -1.0 } * next_len.max(100.0);
                let away = if t <= -1.0 - 1e-10 { -1 } else if t < 1.0 + 1e-10 { 0 } else { 1 };
                let s = (nd.0 * nnd.0 + nd.1 * nnd.1) * next_len.max(100.0);
                let p1 = (v.0 + nd.0, v.1 + nd.1);
                let p2 = (v.0 + nnd.0, v.1 + nnd.1);
                if away <= 0 {
                    if away == 0 && s >= 1.0 + 1e-10 {
                        at.push((vec![round_pt(p1.0, p1.1)?], false));
                    } else {
                        at.push((vec![round_pt(p1.0, p1.1)?, pts[j], round_pt(p2.0, p2.1)?], false));
                    }
                    continue;
                }
                let (l1max, l2max) = (nd.0.hypot(nd.1), nnd.0.hypot(nnd.1));
                let dv = cross(ed, eed);
                let l1 = cross((nnd.0 - nd.0, nnd.1 - nd.1), eed) / dv;
                let l2 = cross((nd.0 - nnd.0, nd.1 - nnd.1), ed) / dv;
                if (l1 < -1e-10) != (l2 < -1e-10) {
                    at.push((vec![round_pt(p1.0, p1.1)?, round_pt(p2.0, p2.1)?], true));
                } else if l1 < l1max + 1e-10 && l2 < l2max + 1e-10 {
                    at.push((vec![round_pt(p1.0 + ed.0 * l1, p1.1 + ed.1 * l1)?], false));
                } else {
                    let (u1, u2) = (l1.min(l1max), l2.min(l2max));
                    at.push((vec![round_pt(p1.0 + ed.0 * u1, p1.1 + ed.1 * u1)?, round_pt(p2.0 - eed.0 * u2, p2.1 - eed.1 * u2)?], true));
                }
            }
            let mut add = |ring: Vec<(i32, i32)>| {
                let mut ring = ring;
                ring.dedup();
                while ring.len() > 1 && ring.first() == ring.last() {
                    ring.pop();
                }
                if ring.len() < 3 {
                    return;
                }
                ring.push(ring[0]);
                let a2: i64 = ring.windows(2).map(|w| i64::from(w[0].0) * i64::from(w[1].1) - i64::from(w[1].0) * i64::from(w[0].1)).sum();
                if a2 == 0 {
                    return;
                }
                if a2 < 0 {
                    ring.reverse();
                }
                pieces.push(Polygon { hull: ring, holes: Vec::new() });
            };
            for i in 0..n {
                let j = (i + 1) % n;
                let last = *at[i].0.last().expect("a vertex gives a point");
                let first = at[j].0[0];
                add(vec![pts[i], pts[j], first, last]);
                if at[i].1 {
                    let mut fan = vec![pts[i]];
                    fan.extend(&at[i].0);
                    add(fan);
                }
            }
        }
        let turned = |e: crate::layout::boolean_any::Refusal| match e {
            crate::layout::boolean_any::Refusal::SelfOverlap { .. } => "form not run: SIZE moves two corners of a short edge past each other".to_string(),
            e => refused(e),
        };
        if let Some((q, (a, b))) = snapped_by_the_reference(&pieces, p) {
            return Err(format!(
                "form not run: SIZE: the edge ({}, {})-({}, {}) passes within half a unit of ({}, {}), where the reference's merge cuts it (snap rounding not ported)",
                a.0, a.1, b.0, b.1, q.0, q.1
            ));
        }
        let swept = ba::boolean_polygons(&pieces, &[], Op::Or).map_err(turned)?;
        let me = std::slice::from_ref(p);
        out.extend(if grow { ba::boolean_polygons(me, &swept, Op::Or) } else { ba::boolean_polygons(me, &swept, Op::Not) }.map_err(refused)?);
    }
    ba::boolean_polygons(&out, &[], Op::Or).map_err(refused)
}

/// An edge, end to end.
type SnapEdge = ((i32, i32), (i32, i32));

/// The reference's merge (KLayout's edge processor) is a snap rounding: every grid point that is a vertex or a
/// crossing of its input is a cut point of each edge passing "fuzzily" through it, which moves that edge onto it.
/// The fuzzy test, for an edge that is not orthogonal: the point lies in the edge's closed bounding box, is not an
/// end point, and is nearer the edge's line than half the reach of a unit pixel's diagonal across it (exactly
/// half counts on a falling edge, on one side). The boolean here is exact, so wherever an angled edge passes
/// fuzzily but not exactly through such a point the two results differ: returns that point and edge, from the
/// pieces of one sized polygon and the polygon itself.
fn snapped_by_the_reference(pieces: &[Polygon], p: &Polygon) -> Option<((i32, i32), SnapEdge)> {
    let mut edges: Vec<((i32, i32), (i32, i32))> = Vec::new();
    for q in pieces.iter().chain(std::iter::once(p)) {
        for r in std::iter::once(&q.hull).chain(&q.holes) {
            edges.extend(r.windows(2).filter(|w| w[0] != w[1]).map(|w| (w[0], w[1])));
        }
    }
    let angled = |e: &((i32, i32), (i32, i32))| e.0 .0 != e.1 .0 && e.0 .1 != e.1 .1;
    if !edges.iter().any(angled) {
        return None;
    }
    let bb = |e: &((i32, i32), (i32, i32))| (e.0 .0.min(e.1 .0), e.0 .1.min(e.1 .1), e.0 .0.max(e.1 .0), e.0 .1.max(e.1 .1));
    // edges bucketed on a grid of cells over their boxes
    let (mut x0, mut y0, mut x1, mut y1) = (i32::MAX, i32::MAX, i32::MIN, i32::MIN);
    for e in &edges {
        let b = bb(e);
        (x0, y0, x1, y1) = (x0.min(b.0), y0.min(b.1), x1.max(b.2), y1.max(b.3));
    }
    let span = i64::from(x1) - i64::from(x0) + i64::from(y1) - i64::from(y0) + 2;
    let cell = (span / (edges.len() as f64).sqrt().ceil() as i64).max(4);
    let key = |x: i32, y: i32| ((i64::from(x) - i64::from(x0)) / cell, (i64::from(y) - i64::from(y0)) / cell);
    let mut grid: HashMap<(i64, i64), Vec<usize>> = HashMap::new();
    for (i, e) in edges.iter().enumerate() {
        let b = bb(e);
        let (k0, k1) = (key(b.0, b.1), key(b.2, b.3));
        for cx in k0.0..=k1.0 {
            for cy in k0.1..=k1.1 {
                grid.entry((cx, cy)).or_default().push(i);
            }
        }
    }
    // the hot points: vertices, and crossings of two edges that fall on the grid
    let mut hot: BTreeSet<(i32, i32)> = edges.iter().flat_map(|e| [e.0, e.1]).collect();
    for ids in grid.values() {
        for (n, &i) in ids.iter().enumerate() {
            for &j in &ids[n + 1..] {
                let ((p, p2), (q, q2)) = (edges[i], edges[j]);
                let (r, sv) = ((i128::from(p2.0) - i128::from(p.0), i128::from(p2.1) - i128::from(p.1)), (i128::from(q2.0) - i128::from(q.0), i128::from(q2.1) - i128::from(q.1)));
                let den = r.0 * sv.1 - r.1 * sv.0;
                if den == 0 {
                    continue;
                }
                let w = (i128::from(q.0) - i128::from(p.0), i128::from(q.1) - i128::from(p.1));
                let (tn, un) = (w.0 * sv.1 - w.1 * sv.0, w.0 * r.1 - w.1 * r.0);
                let inside = |n: i128| if den > 0 { 0 <= n && n <= den } else { den <= n && n <= 0 };
                if !inside(tn) || !inside(un) {
                    continue;
                }
                let (xn, yn) = (i128::from(p.0) * den + r.0 * tn, i128::from(p.1) * den + r.1 * tn);
                if xn % den == 0 && yn % den == 0 {
                    if let (Ok(x), Ok(y)) = (i32::try_from(xn / den), i32::try_from(yn / den)) {
                        hot.insert((x, y));
                    }
                }
            }
        }
    }
    for &q in &hot {
        let Some(ids) = grid.get(&key(q.0, q.1)) else { continue };
        for &i in ids {
            let e = edges[i];
            if !angled(&e) || q == e.0 || q == e.1 {
                continue;
            }
            let b = bb(&e);
            if q.0 < b.0 || q.0 > b.2 || q.1 < b.1 || q.1 > b.3 {
                continue;
            }
            let d = (i64::from(e.1 .0) - i64::from(e.0 .0), i64::from(e.1 .1) - i64::from(e.0 .1));
            let falling = (d.0 < 0) != (d.1 < 0);
            let o = if falling { (1i64, 1i64) } else { (-1, 1) };
            let a1 = 2 * ((i64::from(q.0) - i64::from(e.0 .0)) * d.1 - (i64::from(q.1) - i64::from(e.0 .1)) * d.0);
            let a2 = o.0 * d.1 - o.1 * d.0;
            if a1 == 0 {
                continue;
            }
            let with_equal = falling && ((a1 < 0) != (a2 < 0));
            if a1.abs() < a2.abs() || (a1.abs() == a2.abs() && with_equal) {
                return Some((q, e));
            }
        }
    }
    None
}

/// Where an integer point lies against a polygon (holes taken out), exactly: inside `Some(true)`, outside
/// `Some(false)`, on the boundary `None`.
fn point_in_polygon(p: &Polygon, (x, y): (i32, i32)) -> Option<bool> {
    let (x, y) = (i64::from(x), i64::from(y));
    let mut w = 0i32;
    for r in std::iter::once(&p.hull).chain(&p.holes) {
        for s in r.windows(2) {
            let (ax, ay, bx, by) = (i64::from(s[0].0), i64::from(s[0].1), i64::from(s[1].0), i64::from(s[1].1));
            let c = (bx - ax) * (y - ay) - (by - ay) * (x - ax);
            if c == 0 && ax.min(bx) <= x && x <= ax.max(bx) && ay.min(by) <= y && y <= ay.max(by) {
                return None;
            }
            if ay <= y && by > y && c > 0 {
                w += 1;
            } else if ay > y && by <= y && c < 0 {
                w -= 1;
            }
        }
    }
    Some(w != 0)
}

/// A polygon that is a rectangle (four corners of 90 degrees, no hole): its squared side lengths, the side from
/// its first vertex first (for an orthogonal one, across x then across y), and whether it is tilted. With `orth`
/// a tilted rectangle is no rectangle.
fn rect_sides(p: &Polygon, orth: bool) -> Option<(i64, i64, bool)> {
    let r = &p.hull[..p.hull.len() - 1];
    if !p.holes.is_empty() || r.len() != 4 {
        return None;
    }
    let v = |i: usize| (i64::from(r[(i + 1) % 4].0 - r[i].0), i64::from(r[(i + 1) % 4].1 - r[i].1));
    if (0..4).any(|i| {
        let (a, b) = (v(i), v((i + 1) % 4));
        a.0 * b.0 + a.1 * b.1 != 0
    }) {
        return None;
    }
    let (a, b) = (v(0), v(1));
    let tilted = a.0 != 0 && a.1 != 0;
    if tilted && orth {
        return None;
    }
    let (l0, l1) = (a.0 * a.0 + a.1 * a.1, b.0 * b.0 + b.1 * b.1);
    Some(if tilted || a.1 == 0 { (l0, l1, tilted) } else { (l1, l0, false) })
}

/// Whether an orthogonal `w` (across x) by `h` rectangle fits inside the polygon with its left or right side
/// on a vertex's x and its bottom or top side on a vertex's y (exact containment). A yes is settled; a no only
/// says no such placement fits.
fn holds_rect_angled(p: &Polygon, w: i64, h: i64) -> Result<bool, String> {
    let (Ok(w), Ok(h)) = (i32::try_from(w), i32::try_from(h)) else { return Ok(false) };
    let pts = std::iter::once(&p.hull).chain(&p.holes).flatten();
    let mut xs: Vec<i32> = pts.clone().flat_map(|q| [q.0, q.0 - w]).collect();
    let mut ys: Vec<i32> = pts.flat_map(|q| [q.1, q.1 - h]).collect();
    xs.sort_unstable();
    xs.dedup();
    ys.sort_unstable();
    ys.dedup();
    let bb = hull_box(p);
    for &x in xs.iter().filter(|&&x| x >= bb.x0 && x + w <= bb.x1) {
        for &y in ys.iter().filter(|&&y| y >= bb.y0 && y + h <= bb.y1) {
            let r = Polygon { hull: vec![(x, y), (x + w, y), (x + w, y + h), (x, y + h), (x, y)], holes: Vec::new() };
            if ba::boolean_polygons(&[r], std::slice::from_ref(p), Op::Not).map_err(refused)?.is_empty() {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The polygons of `a` that `keep` accepts.
fn keep_angled(a: &[Polygon], mut keep: impl FnMut(&Polygon) -> Result<bool, String>) -> Result<Value, String> {
    let mut out = Vec::new();
    for p in a {
        if keep(p)? {
            out.push(p.clone());
        }
    }
    Ok(angled_value(out))
}

/// TOUCH on angled polygons: how many polygons of `b` share a boundary run of positive length with `p` without
/// sharing area (`.0`), whether any shares area (`.1`), and whether any meets it at points only (`.2`).
fn touch_counts(p: &Polygon, b: &[Polygon]) -> Result<(i64, bool, bool), String> {
    let pb = hull_box(p);
    let (mut n, mut ov, mut pt) = (0i64, false, false);
    for q in b.iter().filter(|q| boxes_meet(&pb, &hull_box(q))) {
        let o = !ba::boolean_polygons(std::slice::from_ref(p), std::slice::from_ref(q), Op::And).map_err(refused)?.is_empty();
        let (edge, point) = contact_angled(p, std::slice::from_ref(q));
        if o {
            ov = true;
        } else if edge {
            n += 1;
        } else if point {
            pt = true;
        }
    }
    Ok((n, ov, pt))
}

/// The polygons of `a` that `keep` accepts, given each polygon and the polygons of `b` whose boxes meet its
/// box (the only ones that can touch it).
fn select_angled(a: &[Polygon], b: &[Polygon], keep: impl Fn(&Polygon, &[Polygon]) -> Result<bool, String>) -> Result<Value, String> {
    let bb: Vec<Rect> = b.iter().map(hull_box).collect();
    let mut out = Vec::new();
    for p in a {
        let pb = hull_box(p);
        let near: Vec<Polygon> = b.iter().zip(&bb).filter(|(_, q)| boxes_meet(&pb, q)).map(|(x, _)| x.clone()).collect();
        if keep(p, &near)? {
            out.push(p.clone());
        }
    }
    Ok(angled_value(out))
}

/// Whether the boundary of `a` meets the boundary of any of `bs`: along a run of positive length (`.0`), or
/// at a point only (`.1`).
fn contact_angled(a: &Polygon, bs: &[Polygon]) -> (bool, bool) {
    use crate::layout::seg::{intersection, Crossing};
    let segs = |p: &Polygon| -> Vec<((i32, i32), (i32, i32))> {
        std::iter::once(&p.hull).chain(&p.holes).flat_map(|r| r.windows(2).map(|w| (w[0], w[1])).collect::<Vec<_>>()).collect()
    };
    let sa = segs(a);
    let (mut edge, mut point) = (false, false);
    for b in bs {
        for t in segs(b) {
            for s in &sa {
                match intersection(*s, t) {
                    Crossing::Overlap(..) => edge = true,
                    Crossing::Point(_) => point = true,
                    Crossing::None => {}
                }
            }
        }
    }
    (edge, point)
}

/// Every edge horizontal or vertical (the closing edge included).
fn is_manhattan(pts: &[(i32, i32)]) -> bool {
    let n = pts.len();
    (0..n).all(|i| {
        let (a, b) = (pts[i], pts[(i + 1) % n]);
        a.0 == b.0 || a.1 == b.1
    })
}

/// The parts of edge `e` with `b` on both sides of it (`inside`) or on neither side (not `inside`); `neg` the
/// rest of `e` instead. Sides are the rows one database unit either side of the edge.
fn edge_parts_by_sides(e: &Edge, b: &Merged, inside: bool, neg: bool) -> Vec<Edge> {
    let (lo, hi) = axis_span(e);
    let (up, dn) = (covered_runs(e, 1, b), covered_runs(e, -1, b));
    // walk the breakpoints; a run is kept when its sides meet the test
    let mut cuts: Vec<i32> = vec![lo, hi];
    for &(x, y) in up.iter().chain(&dn) {
        cuts.push(x);
        cuts.push(y);
    }
    cuts.sort_unstable();
    cuts.dedup();
    let has = |v: &[(i32, i32)], x: i32| v.iter().any(|&(a, b)| a <= x && x < b);
    let mut runs: Vec<(i32, i32)> = Vec::new();
    for w in cuts.windows(2) {
        let (x, y) = (w[0], w[1]);
        let (u, d) = (has(&up, x), has(&dn, x));
        let keep = (if inside { u && d } else { !u && !d }) != neg;
        if keep {
            match runs.last_mut() {
                Some(l) if l.1 == x => l.1 = y,
                _ => runs.push((x, y)),
            }
        }
    }
    runs.into_iter().map(|(x, y)| part(e, x, y)).collect()
}

/// Regions as a polygon layer: only when every region is exact (the shape is settled).
fn regions_poly(rs: &[Region]) -> Result<Arc<Merged>, String> {
    if rs.iter().all(Region::exact) {
        Ok(Arc::new(Merged::from_tiles(&rs.iter().map(|r| r.hi).collect::<Vec<_>>())))
    } else {
        Err("form not run: a REGION shape not settled by any public source is used as a layer".into())
    }
}

/// `v cmp lim` for a deck comparison word.
/// The corners of an outline: the points where it turns (the first may be repeated at the end).
fn ring_corners(r: &[(i32, i32)]) -> usize {
    let r = if r.len() > 1 && r.first() == r.last() { &r[..r.len() - 1] } else { r };
    let n = r.len();
    (0..n)
        .filter(|&i| {
            let (a, b, c) = (r[(i + n - 1) % n], r[i], r[(i + 1) % n]);
            !((a.0 == b.0 && b.0 == c.0) || (a.1 == b.1 && b.1 == c.1))
        })
        .count()
}

fn compare(v: i64, cmp: &str, lim: i64) -> bool {
    match cmp {
        "<" => v < lim,
        "<=" => v <= lim,
        ">" => v > lim,
        ">=" => v >= lim,
        "==" => v == lim,
        _ => false,
    }
}

/// `v cmp lim` for a deck comparison word, on a real value (an angle).
/// Polygon middles (doubled coordinates) and their tiles, as WITH NEIGHBOR measures them.
type Mids = [(i64, i64, Vec<Rect>)];

/// WITH NEIGHBOR: per middle of `ma`, how many middles of `mb` lie at a distance meeting `cmp lim` (a polygon is not
/// its own neighbour; with `nets`, only neighbours on another net). `None` when a polygon of each of two layers has
/// the same middle. A count is a sum, so the order of the search does not matter: under `<`, `<=` and `==` only
/// middles within `lim` on both axes can count, and a grid of cells `lim` wide finds them (the x-only window it
/// replaces holds whole columns of vias, near quadratic on a pad set); under `>` and `>=` the window is kept.
#[inline(never)]
fn neighbour_counts(ma: &Mids, mb: &Mids, lim: f64, cmp: &str, two: bool, nets: Option<(&[usize], &[usize])>) -> Option<Vec<i64>> {
    let count_one = |k: usize, i: usize, n: &mut i64| -> Option<()> {
        let (x, y, ts) = &ma[k];
        let (dx, dy) = (mb[i].0 - x, mb[i].1 - y);
        if (dx, dy) == (0, 0) {
            if two {
                return None;
            }
            if mb[i].2 == *ts {
                return Some(());
            }
        }
        if nets.is_some_and(|(na, nb)| na[k] == nb[i]) {
            return Some(());
        }
        *n += i64::from(compare_f(((dx * dx + dy * dy) as f64).sqrt(), cmp, lim));
        Some(())
    };
    let mut out = Vec::with_capacity(ma.len());
    if ["<", "<=", "=="].contains(&cmp) {
        let s = (lim.ceil() as i64).max(1);
        let mut grid: HashMap<(i64, i64), Vec<usize>> = HashMap::new();
        for (i, m) in mb.iter().enumerate() {
            grid.entry((m.0.div_euclid(s), m.1.div_euclid(s))).or_default().push(i);
        }
        for (k, (x, y, _)) in ma.iter().enumerate() {
            let (cx, cy) = (x.div_euclid(s), y.div_euclid(s));
            let mut n = 0;
            for gx in cx - 1..=cx + 1 {
                for gy in cy - 1..=cy + 1 {
                    for &i in grid.get(&(gx, gy)).map_or(&[][..], |v| &v[..]) {
                        count_one(k, i, &mut n)?;
                    }
                }
            }
            out.push(n);
        }
        return Some(out);
    }
    let mut by_x: Vec<usize> = (0..mb.len()).collect();
    by_x.sort_by_key(|&i| mb[i].0);
    for (k, (x, _, _)) in ma.iter().enumerate() {
        let from = by_x.partition_point(|&i| ((mb[i].0 - x) as f64) < -lim);
        let mut n = 0;
        for &i in by_x[from..].iter().take_while(|&&i| ((mb[i].0 - x) as f64) <= lim) {
            count_one(k, i, &mut n)?;
        }
        out.push(n);
    }
    Some(out)
}

fn compare_f(v: f64, cmp: &str, lim: f64) -> bool {
    match cmp {
        "<" => v < lim,
        "<=" => v <= lim,
        ">" => v > lim,
        ">=" => v >= lim,
        "==" => v == lim,
        _ => false,
    }
}

/// The comparisons of `[NOT] RECTANGLE L c1 n [BY c2 n] [ORTHOGONAL ONLY]`; None for any other form, and for a single
/// comparison that is not `==`.
fn sided(form: &str) -> Option<(&str, Option<&str>)> {
    let f = form.strip_prefix("NOT ").unwrap_or(form);
    let w: Vec<&str> = f.strip_suffix(" ORTHOGONAL ONLY").unwrap_or(f).split(' ').collect();
    let cmp = |c: &str| ["<", "<=", ">", ">=", "=="].contains(&c);
    match w[..] {
        ["RECTANGLE", "L", "==", "n"] => Some(("==", None)),
        ["RECTANGLE", "L", c1, "n", "BY", c2, "n"] if cmp(c1) && cmp(c2) => Some((c1, Some(c2))),
        _ => None,
    }
}

/// A polygon (its tiles) is a rectangle when it fills its bounding box.
fn is_rectangle(ts: &[Rect]) -> bool {
    let bb = bbox_of(ts).expect("a polygon has a tile");
    ts.iter().map(area).sum::<i64>() == area(&bb)
}

fn area(t: &Rect) -> i64 {
    i64::from(t.x1 - t.x0) * i64::from(t.y1 - t.y0)
}

/// The area tile `t` shares with region `l` (its tiles are disjoint after the merge).
fn shared(t: &Rect, l: &Merged) -> i64 {
    l.idx
        .overlaps(t)
        .into_iter()
        .map(|j| {
            let u = l.tiles[j as usize];
            let w = i64::from(t.x1.min(u.x1)) - i64::from(t.x0.max(u.x0));
            let h = i64::from(t.y1.min(u.y1)) - i64::from(t.y0.max(u.y0));
            if w > 0 && h > 0 { w * h } else { 0 }
        })
        .sum()
}

/// Does tile `t` touch region `l`: overlap or a shared edge of positive length; a corner point only when
/// `singular`.
fn contact(t: &Rect, l: &Merged, singular: bool) -> bool {
    l.idx.within(t, 1, None).into_iter().any(|j| {
        let u = l.tiles[j as usize];
        let ox = i64::from(t.x1.min(u.x1)) - i64::from(t.x0.max(u.x0));
        let oy = i64::from(t.y1.min(u.y1)) - i64::from(t.y0.max(u.y0));
        ox >= 0 && oy >= 0 && (singular || ox > 0 || oy > 0)
    })
}

/// Does the polygon (its tiles) hold an axis-parallel rectangle `w` across x by `h` across y? The lower-left
/// corners that would overlap the outside, per outside tile, are removed from the corners the bounding box
/// allows; any left is a fit. Exact on the integer grid.
fn holds_rect(ts: &[Rect], w: i64, h: i64) -> bool {
    let Some(bb) = bbox_of(ts) else { return false };
    let (w, h) = (i32::try_from(w).unwrap_or(i32::MAX / 4), i32::try_from(h).unwrap_or(i32::MAX / 4));
    if w <= 0 || h <= 0 || bb.x1 - bb.x0 < w || bb.y1 - bb.y0 < h {
        return false;
    }
    let corners = Rect { x0: bb.x0, y0: bb.y0, x1: bb.x1 - w + 1, y1: bb.y1 - h + 1 };
    let outside = boolean::boolean(&[grown(&bb, 1)], ts, Op::Not);
    let blocked: Vec<Rect> = outside
        .iter()
        .map(|o| Rect { x0: o.x0 - w + 1, y0: o.y0 - h + 1, x1: o.x1, y1: o.y1 })
        .collect();
    !boolean::boolean(&[corners], &blocked, Op::Not).is_empty()
}

/// A point on a seam between tiles of one polygon is inside it when the four unit squares around it are all
/// covered by the polygon's tiles.
fn grow_point_inside(a: &Merged, comp: &[usize], x: i32, y: i32) -> bool {
    [(x - 1, y - 1), (x, y - 1), (x - 1, y), (x, y)].iter().all(|&(px, py)| {
        comp.iter().any(|&i| {
            let r = a.tiles[i];
            r.x0 <= px && px < r.x1 && r.y0 <= py && py < r.y1
        })
    })
}

/// The first layer an expression measures (AREA or PERIMETER), in reading order.
fn first_measured(e: &[Item]) -> Option<String> {
    for (i, it) in e.iter().enumerate() {
        match it {
            Item::Words(w) if w.len() == 1 && (w[0] == "AREA" || w[0] == "PERIMETER") => {
                if let Some(Item::Group(g)) = e.get(i + 1) {
                    if let [Item::Layer(l)] = g.as_slice() {
                        return Some(l.clone());
                    }
                }
            }
            Item::Group(g) => {
                if let Some(l) = first_measured(g) {
                    return Some(l);
                }
            }
            _ => {}
        }
    }
    None
}

/// What [`ratio_expr`] says of 0 / 0: the decks write `x * !!AREA(g) / (y * !!AREA(g))` to leave a net without g out.
const ZERO_OVER_ZERO: &str = "division by zero, of zero";
const OVER_ZERO: &str = "division by zero";

/// A NET AREA RATIO or DFM PROPERTY expression: numbers, AREA(l), PERIMETER(l), LENGTH(l), COUNT(l), + - * /,
/// unary - and ! (1 for zero, else 0), parentheses; usual precedence. `get` refuses a function its form has not.
fn ratio_expr(e: &[Item], get: &dyn Fn(&str, &str) -> Result<f64, String>) -> Result<f64, String> {
    fn sum(e: &[Item], i: &mut usize, get: &dyn Fn(&str, &str) -> Result<f64, String>) -> Result<f64, String> {
        let mut v = prod(e, i, get)?;
        while let Some(Item::Sym(op)) = e.get(*i) {
            if op != "+" && op != "-" {
                break;
            }
            *i += 1;
            let r = prod(e, i, get)?;
            v = if op == "+" { v + r } else { v - r };
        }
        Ok(v)
    }
    fn prod(e: &[Item], i: &mut usize, get: &dyn Fn(&str, &str) -> Result<f64, String>) -> Result<f64, String> {
        let mut v = unary(e, i, get)?;
        while let Some(Item::Sym(op)) = e.get(*i) {
            if op != "*" && op != "/" {
                break;
            }
            *i += 1;
            let r = unary(e, i, get)?;
            v = if op == "*" { v * r } else if r == 0.0 { return Err(if v == 0.0 { ZERO_OVER_ZERO } else { OVER_ZERO }.into()) } else { v / r };
        }
        Ok(v)
    }
    fn unary(e: &[Item], i: &mut usize, get: &dyn Fn(&str, &str) -> Result<f64, String>) -> Result<f64, String> {
        match e.get(*i) {
            Some(Item::Sym(s)) if s == "!" => {
                *i += 1;
                Ok(if unary(e, i, get)? == 0.0 { 1.0 } else { 0.0 })
            }
            // 1 for a value of 0 or less: `~(AREA(b) / w - 0.5)` holds where b fills at most half of w
            Some(Item::Sym(s)) if s == "~" => {
                *i += 1;
                Ok(if unary(e, i, get)? <= 0.0 { 1.0 } else { 0.0 })
            }
            Some(Item::Sym(s)) if s == "-" => {
                *i += 1;
                Ok(-unary(e, i, get)?)
            }
            Some(Item::Num(n)) => {
                *i += 1;
                Ok(*n)
            }
            Some(Item::Group(g)) => {
                *i += 1;
                let mut j = 0;
                let v = sum(g, &mut j, get)?;
                if j != g.len() {
                    return Err("unread words in a group".into());
                }
                Ok(v)
            }
            Some(Item::Words(w)) if w.len() == 1 && ["AREA", "PERIMETER", "LENGTH", "COUNT"].contains(&w[0].as_str()) => {
                let f = w[0].clone();
                match e.get(*i + 1) {
                    // AREA(): of the window
                    Some(Item::Group(g)) if g.is_empty() => {
                        *i += 2;
                        get(&f, "")
                    }
                    Some(Item::Group(g)) if g.len() == 1 => {
                        let Item::Layer(l) = &g[0] else { return Err("AREA of an expression".into()) };
                        *i += 2;
                        get(&f, l)
                    }
                    _ => Err(format!("{f} without a layer")),
                }
            }
            other => Err(format!("unexpected {other:?}")),
        }
    }
    let mut i = 0;
    let v = sum(e, &mut i, get)?;
    if i != e.len() {
        return Err(format!("unread {:?}", &e[i..]));
    }
    Ok(v)
}

/// The areas of a layer in the windows of one boundary: summed over the cells between all the windows' sides, so that a
/// window is read from four sums however small the step is.
struct AreaGrid {
    xs: Vec<i32>,
    ys: Vec<i32>,
    /// Area below and left of the crossing of `xs[i]` and `ys[j]`, at `i * ys.len() + j`.
    sums: Vec<i64>,
}

impl AreaGrid {
    /// For the windows of side `w` starting at every pair of `starts_x` and `starts_y`, all of them inside `b`.
    fn new(m: &Merged, b: &Rect, starts_x: &[i32], starts_y: &[i32], w: i32) -> AreaGrid {
        let sides = |starts: &[i32]| {
            let mut v: Vec<i32> = starts.iter().flat_map(|&s| [s, s + w]).collect();
            v.sort_unstable();
            v.dedup();
            v
        };
        let (xs, ys) = (sides(starts_x), sides(starts_y));
        let n = ys.len();
        let mut sums = vec![0i64; xs.len() * n];
        for i in m.idx.overlaps(b) {
            let t = m.tiles[i as usize];
            // the cell of a side: the last one starting at or before it
            let first = |v: &[i32], at: i32| v.partition_point(|&s| s <= at).saturating_sub(1);
            for i in first(&xs, t.x0)..xs.len() - 1 {
                if xs[i] >= t.x1 {
                    break;
                }
                let dx = (t.x1.min(xs[i + 1]) - t.x0.max(xs[i])).max(0) as i64;
                for j in first(&ys, t.y0)..n - 1 {
                    if ys[j] >= t.y1 {
                        break;
                    }
                    sums[(i + 1) * n + j + 1] += dx * (t.y1.min(ys[j + 1]) - t.y0.max(ys[j])).max(0) as i64;
                }
            }
        }
        for i in 1..xs.len() {
            for j in 1..n {
                sums[i * n + j] += sums[(i - 1) * n + j] + sums[i * n + j - 1] - sums[(i - 1) * n + j - 1];
            }
        }
        AreaGrid { xs, ys, sums }
    }

    fn of(&self, win: &Rect) -> i64 {
        let at = |v: &[i32], s: i32| v.binary_search(&s).expect("a window's side is a side of the grid");
        let (i0, i1, j0, j1) = (at(&self.xs, win.x0), at(&self.xs, win.x1), at(&self.ys, win.y0), at(&self.ys, win.y1));
        let s = |i: usize, j: usize| self.sums[i * self.ys.len() + j];
        s(i1, j1) - s(i0, j1) - s(i1, j0) + s(i0, j0)
    }
}

/// The polygons of `m` for which `keep` holds (given the polygon's tiles).
fn select(m: &Merged, keep: impl Fn(&[Rect]) -> bool) -> Merged {
    let mut out: Vec<Rect> = Vec::new();
    for c in components(m) {
        let ts: Vec<Rect> = c.iter().map(|&i| m.tiles[i]).collect();
        if keep(&ts) {
            out.extend(ts);
        }
    }
    Merged::from_tiles(&out)
}

/// Stage 3: one rule — every body statement that is not an assignment is an output.
pub(crate) fn eval_rule(cx: &mut Ctx, name: &str, body: &[Vec<Tok>]) -> RuleRun {
    cx.locals = body.iter().filter_map(|t| assignment(t)).map(|(n, rhs)| (n.clone(), rhs.to_vec())).collect();
    cx.local_memo.clear();
    cx.group_memo.clear();
    cx.memo.clear();
    cx.acc.clear();
    let mut markers = Vec::new();
    for toks in body {
        if assignment(toks).is_some() {
            continue;
        }
        // a report statement (RDB, NET AREA RATIO PRINT) writes results the rule already has: not an output
        let words: Vec<&str> = toks.iter().take(4).filter_map(|t| if let Tok::Word(w) = t { Some(w.as_str()) } else { None }).collect();
        if words.first() == Some(&"RDB") || words == ["NET", "AREA", "RATIO", "PRINT"] {
            continue;
        }
        let its = items(toks, cx.sy);
        match cx.expr(&its) {
            Ok(Value::Poly(m)) => markers.extend(every_polygon(&m)),
            Ok(Value::Angled(ps)) => markers.extend(ps.iter().map(|p| Marker::Shape { rect: hull_box(p), value: area2(p) / 2 })),
            Ok(Value::AngledEdges(e)) => markers.extend(e.iter().map(|e| {
                let s = [e.a.0, e.a.1, e.b.0, e.b.1];
                Marker::Edges { a: s, b: s, value: (crate::layout::seg::len2(e.a, e.b) as f64).sqrt().round() as i64 }
            })),
            Ok(Value::Results(r)) => markers.extend(r.iter().cloned()),
            // one result per polygon: regions that meet are one polygon
            Ok(Value::Regions(r)) => markers.extend(region_groups(&r).iter().map(|g| {
                let b = g.iter().map(|&i| r[i].hi).reduce(|a, b| Rect { x0: a.x0.min(b.x0), y0: a.y0.min(b.y0), x1: a.x1.max(b.x1), y1: a.y1.max(b.y1) });
                Marker::Shape { rect: b.expect("a group has a region"), value: 0 }
            })),
            Ok(Value::Edges(e)) => markers.extend(e.iter().map(|e| {
                let s = [e.a.0, e.a.1, e.b.0, e.b.1];
                Marker::Edges { a: s, b: s, value: e.len() }
            })),
            Err(why) => return RuleRun { name: name.to_string(), not_run: Some(why), markers: vec![] },
        }
    }
    RuleRun { name: name.to_string(), not_run: None, markers }
}

/// One rule's comparison between another engine's results and ours (`deck-check` output).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CountRow {
    pub name: String,
    /// The other engine's count of results found, None when its results do not list the check.
    pub theirs: Option<usize>,
    /// Our count, None when the rule did not run or is not in our output.
    pub ours: Option<usize>,
    pub verdict: &'static str,
}

/// Compare another engine's results with ours rule by rule, on zero vs nonzero: `agree`, `differ`,
/// `not-run` (we did not run it), `only-theirs` / `only-ours` (absent on the other side). Rows in our order,
/// then theirs not in ours.
pub fn compare_counts(theirs: &vyges_loom::deck_results::Results, ours_tsv: &str) -> Vec<CountRow> {
    let t: HashMap<&str, usize> = theirs.checks.iter().map(|c| (c.name.as_str(), c.count)).collect();
    let mut rows = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for l in ours_tsv.lines() {
        let f: Vec<&str> = l.split('\t').collect();
        let (Some(name), Some(st)) = (f.first(), f.get(1)) else { continue };
        seen.insert(name.to_string());
        let ours = if *st == "ran" { f.get(2).and_then(|c| c.parse().ok()) } else { None };
        let th = t.get(name).copied();
        let verdict = match (th, ours, *st == "ran") {
            (_, _, false) => "not-run",
            (None, _, true) => "only-ours",
            (Some(a), Some(b), true) if (a == 0) == (b == 0) => "agree",
            _ => "differ",
        };
        rows.push(CountRow { name: name.to_string(), theirs: th, ours, verdict });
    }
    for c in &theirs.checks {
        if !seen.contains(&c.name) {
            rows.push(CountRow { name: c.name.clone(), theirs: Some(c.count), ours: None, verdict: "only-theirs" });
        }
    }
    rows
}

/// The box around a result, DB units.
pub fn marker_box(m: &Marker) -> Rect {
    let span = |xs: &[i32], ys: &[i32]| Rect {
        x0: *xs.iter().min().expect("a marker has points"),
        y0: *ys.iter().min().expect("a marker has points"),
        x1: *xs.iter().max().expect("a marker has points"),
        y1: *ys.iter().max().expect("a marker has points"),
    };
    match m {
        Marker::Edges { a, b, .. } => span(&[a[0], a[2], b[0], b[2]], &[a[1], a[3], b[1], b[3]]),
        Marker::Cycle { boxes } => {
            let xs: Vec<i32> = boxes.iter().flat_map(|r| [r.x0, r.x1]).collect();
            let ys: Vec<i32> = boxes.iter().flat_map(|r| [r.y0, r.y1]).collect();
            span(&xs, &ys)
        }
        Marker::Window { rect, .. } | Marker::Shape { rect, .. } => *rect,
    }
}

/// One result as a tab-separated line: rule, `kept` or `waived`, what was measured, its box in microns, and the
/// measured value in microns (distance, length), square microns (area) or as a fraction (density). `region` and
/// `cycle` results carry no value (`-`).
pub fn marker_line(rule: &str, m: &Marker, waived: bool, per_um: f64) -> String {
    let b = marker_box(m);
    // six decimals, trailing zeros dropped: the DB unit is 1e-6 um at the finest, and a scale such as
    // 1e-6 / 1e-9 is not exactly 1000 in binary, which would otherwise print as 1.0000000000000002
    let fmt = |v: f64| {
        let t = format!("{v:.6}");
        let t = t.trim_end_matches('0').trim_end_matches('.');
        if t == "-0" { "0".to_string() } else { t.to_string() }
    };
    let um = |v: i64| fmt(v as f64 / per_um);
    let (kind, value) = match m {
        Marker::Edges { a, b, value } if a == b => ("length", um(*value)),
        Marker::Edges { value, .. } => ("distance", um(*value)),
        Marker::Shape { value: 0, .. } => ("region", "-".to_string()),
        Marker::Shape { value, .. } => ("area", fmt(*value as f64 / (per_um * per_um))),
        Marker::Window { ppm, .. } => ("density", fmt(*ppm as f64 / 1e6)),
        Marker::Cycle { .. } => ("cycle", "-".to_string()),
    };
    let st = if waived { "waived" } else { "kept" };
    format!("{rule}\t{st}\t{kind}\t{}\t{}\t{}\t{}\t{value}", um(b.x0 as i64), um(b.y0 as i64), um(b.x1 as i64), um(b.y1 as i64))
}

/// The drawn polygons of a flattened cell by (layer, datatype): boundaries, and paths as their outlines.
pub fn drawn_of(elements: &[crate::layout::gds::Element]) -> Drawn {
    use crate::layout::gds::Element;
    let mut d: Drawn = BTreeMap::new();
    for e in elements {
        // the points as drawn: an angled shape stays angled, so a rule reading its layer is not run (a bounding
        // box in its place would be measured as if drawn)
        if let Element::Boundary { layer, datatype: dt, pts } | Element::Box { layer, boxtype: dt, pts } = e {
            d.entry((*layer, *dt)).or_default().push(pts.clone());
        }
    }
    d
}

/// `CMACRO name args...` at deck level, replaced by the macro's body: each parameter word becomes its argument, so
/// the layer an argument names for an output is defined there. A name the body defines that is no parameter is
/// the call's own (`name@k` for the k-th call): two calls do not share it. A call that cannot be expanded stays as
/// it is, with the reason in the list.
pub(crate) fn expand_deck_macros(stmts: &[Stmt]) -> (Vec<Stmt>, Vec<String>) {
    let macros: HashMap<&str, (&[String], &[Vec<Tok>])> = stmts
        .iter()
        .filter_map(|st| if let Stmt::Macro { name, params, body, .. } = st { Some((name.as_str(), (&params[..], &body[..]))) } else { None })
        .collect();
    let call = |toks: &[Tok]| match (toks.first(), toks.get(1)) {
        (Some(Tok::Word(c)), Some(Tok::Word(m))) if c.eq_ignore_ascii_case("CMACRO") => Some(m.clone()),
        _ => None,
    };
    let (mut out, mut problems, mut k) = (Vec::new(), Vec::new(), 0);
    for st in stmts {
        let Stmt::Plain { toks, at } = st else {
            out.push(st.clone());
            continue;
        };
        if call(toks).is_none() {
            out.push(st.clone());
            continue;
        }
        // a body may call another macro: a stack, with a bound that only a macro calling itself reaches
        let (mut todo, mut steps) = (vec![toks.clone()], 0);
        while let Some(t) = todo.pop() {
            let Some(m) = call(&t) else {
                out.push(Stmt::Plain { toks: t, at: at.clone() });
                continue;
            };
            steps += 1;
            let args = &t[2..];
            match macros.get(m.as_str()) {
                Some((ps, body)) if ps.len() == args.len() && steps <= 1000 => {
                    k += 1;
                    let own: Vec<&String> = body.iter().filter_map(|b| assignment(b).map(|a| a.0)).filter(|n| !ps.contains(n)).collect();
                    for b in body.iter().rev() {
                        todo.push(
                            b.iter()
                                .map(|x| match x {
                                    Tok::Word(w) => match ps.iter().position(|p| p == w) {
                                        Some(i) => args[i].clone(),
                                        None if own.contains(&w) => Tok::Word(format!("{w}@{k}")),
                                        None => x.clone(),
                                    },
                                    _ => x.clone(),
                                })
                                .collect(),
                        );
                    }
                }
                _ => {
                    problems.push(format!("{}:{} CMACRO {m} not expanded: no such macro, or another number of arguments", at.0, at.1));
                    out.push(Stmt::Plain { toks: t, at: at.clone() });
                }
            }
        }
    }
    (out, problems)
}

/// One `DEVICE` statement: `DEVICE type[(model)] seed pinlayer[(PIN)]... [(swappable pins)]... [<aux>...]
/// [[property block]]`. A pin name may be quoted. A pin with no name has the one its place gives it in the built-in
/// element types (capacitor, diode, resistor: POS, NEG; bipolar: C, B, E), as the decks name them where they do;
/// otherwise its layer's name.
#[derive(Debug, Clone, PartialEq, Eq)]
struct DeviceRule {
    model: String,
    seed: String,
    /// (layer, pin name), in statement order
    pins: Vec<(String, String)>,
    /// The auxiliary layers: statements alike in seed and pins differ by them (a resistor per oxide).
    aux: Vec<String>,
}

fn device_rule(toks: &[Tok]) -> Option<DeviceRule> {
    let w = |i: usize| if let Some(Tok::Word(x)) = toks.get(i) { Some(x.clone()) } else { None };
    let open = |i: usize| toks.get(i) == Some(&Tok::Open);
    let close = |i: usize| toks.get(i) == Some(&Tok::Close);
    if !w(0)?.eq_ignore_ascii_case("DEVICE") {
        return None;
    }
    let (mut i, mut model) = (2, w(1)?);
    if open(2) && close(4) {
        model = w(3)?;
        i = 5;
    }
    let seed = w(i)?;
    i += 1;
    let by_place: &[&str] = match w(1)?.to_ascii_uppercase().as_str() {
        "C" | "D" | "R" => &["POS", "NEG"],
        "Q" => &["C", "B", "E"],
        _ => &[],
    };
    let mut pins: Vec<(String, String)> = Vec::new();
    while let Some(l) = w(i) {
        if ["NETLIST", "CMACRO", "BY", "TEXT", "MODEL"].iter().any(|k| l.eq_ignore_ascii_case(k)) {
            break;
        }
        // (name), ("name") or ('name'), the last read as three tokens
        let quote = |k: usize| matches!(toks.get(k), Some(Tok::Sym(q)) if q == "'");
        let single = usize::from(open(i + 1) && quote(i + 2) && quote(i + 4));
        if open(i + 1) && close(i + 3 + 2 * single) {
            let (Some(Tok::Word(name)) | Some(Tok::Str(name))) = toks.get(i + 2 + single) else { return None };
            pins.push((l, name.clone()));
            i += 4 + 2 * single;
        } else {
            let name = by_place.get(pins.len()).map_or_else(|| l.clone(), |n| n.to_string());
            pins.push((l, name));
            i += 1;
        }
    }
    // a list of swappable pins, then the auxiliary layers
    if open(i) {
        i = (i..toks.len()).find(|&k| close(k))? + 1;
    }
    let mut aux = Vec::new();
    let is = |k: usize, c: &str| matches!(toks.get(k), Some(Tok::Sym(x)) if x == c);
    while is(i, "<") && is(i + 2, ">") {
        aux.push(w(i + 1)?);
        i += 3;
    }
    (!pins.is_empty()).then_some(DeviceRule { model, seed, pins, aux })
}

/// A device found in the layout: its model, its seed shape's box and the net of each pin.
#[derive(Debug, Clone, PartialEq)]
pub struct Device {
    pub model: String,
    pub at: Rect,
    pub pins: Vec<(String, usize)>,
    /// The values of the deck's measurement statements asked for (`DFM PROPERTY`), in the order asked, each
    /// property in its statement's order: those of the statement's polygon under the device's seed.
    pub props: Vec<(String, f64)>,
}

/// The devices a deck finds in a layout, and what it could not decide.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Devices {
    pub found: Vec<Device>,
    /// The label of each net that carries one (`ATTACH textlayer layer`).
    pub labels: BTreeMap<usize, String>,
    /// Every label on each net that carries any: for a check that labels many pins per net (each placed cell's
    /// pins named `instance/pin`), where more than one label on a net is the design and not a short.
    pub named: BTreeMap<usize, BTreeSet<String>>,
    /// The label conflicts (two labels on a net, a label on two nets), also in `unsettled`.
    pub label_conflicts: Vec<String>,
    /// Seed shapes whose pins are not settled, and statements that did not evaluate: none may be left for a
    /// netlist to be complete.
    pub unsettled: Vec<String>,
    /// Layers of the connectivity left out (they can only part a net).
    pub left_out: Vec<String>,
}

/// Two boxes with an area or a length of side in common.
fn meet(a: &Rect, b: &Rect) -> bool {
    let (w, h) = (a.x1.min(b.x1) - a.x0.max(b.x0), a.y1.min(b.y1) - a.y0.max(b.y0));
    w >= 0 && h >= 0 && (w > 0 || h > 0)
}

/// The devices of the DEVICE statements whose model is in `models`. Each polygon of the seed layer is one device. A
/// pin is the polygon of its layer that meets the seed (overlaps it or shares a length of side); pins on one layer
/// (source and drain) share out the polygons that meet it, left to right and bottom up, and a single one is all of them.
/// A pin alone on its layer may be several polygons, when they are on one net; on two nets the device is not settled.
/// A statement takes a seed which meets a shape of each of its auxiliary layers. A seed whose pins fit a statement
/// asked for, but the auxiliary layers of none, is not settled.
/// One measurement statement evaluated: its primary layer's polygons, and per polygon the values of its properties.
struct Measured {
    name: String,
    prim: Arc<Merged>,
    /// the polygon of each tile of `prim`
    poly_of: Vec<usize>,
    values: Vec<Vec<(String, f64)>>,
}

impl Measured {
    /// The values of the primary polygon under a device seed (the tiles `ts`): there must be exactly one, meeting
    /// the seed with area.
    fn under(&self, ts: &[Rect]) -> Result<Vec<(String, f64)>, String> {
        let hit: BTreeSet<usize> = ts
            .iter()
            .flat_map(|u| self.prim.idx.overlaps(u).into_iter().filter(move |&i| overlap_area(&self.prim.tiles[i as usize], u)))
            .map(|i| self.poly_of[i as usize])
            .collect();
        match hit.len() {
            1 => Ok(self.values[*hit.iter().next().expect("one")].clone()),
            n => Err(format!("{n} polygons of measurement {} under it", self.name)),
        }
    }
}

/// `DFM PROPERTY layer... OVERLAP ABUT ALSO MULTI [name = expression]...`, with no limit inside or after a block and
/// no division (what becomes of a polygon whose value cannot be worked out is not settled): the statement gives its
/// first layer's polygons values and leaves none out.
fn only_annotates(its: &[Item]) -> bool {
    let [Item::Words(head), rest @ ..] = its else { return false };
    let layers = rest.iter().take_while(|i| matches!(i, Item::Layer(_) | Item::Group(_))).count();
    let [Item::Words(opts), blocks @ ..] = &rest[layers..] else { return false };
    let assigns = |i: &Item| {
        let Item::Bracket(b) = i else { return false };
        let named = matches!(b.as_slice(), [Item::Layer(_) | Item::Var(_) | Item::Words(_), Item::Sym(eq), _, ..] if eq == "=");
        named && !b[2..].iter().any(|x| matches!(x, Item::Sym(y) if matches!(y.as_str(), "<" | "<=" | ">" | ">=" | "==" | "!=" | "/")))
    };
    head[..] == ["DFM", "PROPERTY"] && opts[..] == ["OVERLAP", "ABUT", "ALSO", "MULTI"] && !blocks.is_empty() && blocks.iter().all(assigns)
}

/// Two boxes with an area in common.
fn overlap_area(a: &Rect, b: &Rect) -> bool {
    a.x0.max(b.x0) < a.x1.min(b.x1) && a.y0.max(b.y0) < a.y1.min(b.y1)
}

impl Ctx<'_> {
    /// `name = DFM PROPERTY primary other... OVERLAP ABUT ALSO MULTI [prop = expression]...`, per primary polygon.
    /// Rules read (interpretation, no public text): a secondary counts for every primary polygon it overlaps or
    /// abuts (OVERLAP ABUT), for several primaries at once (MULTI), and a primary with none still carries its
    /// properties (ALSO). LENGTH(edge layer) sums the lengths of that layer's edges lying on or inside the polygon,
    /// in microns; COUNT(polygon layer) counts that layer's polygons meeting it with an area or a length of side.
    /// Any other option, function or form is refused by name rather than read some other way. Property names are
    /// given in lower case, as netlists write them (the deck's names are not case sensitive).
    fn measure(&mut self, name: &str) -> Result<Measured, String> {
        let toks = self.defs.get(name).cloned().ok_or("no such statement")?;
        let its = items(&toks, self.sy);
        let mut it = its.iter();
        match it.next() {
            Some(Item::Words(w)) if w.len() == 2 && w[0] == "DFM" && w[1] == "PROPERTY" => {}
            _ => return Err("not a DFM PROPERTY statement".into()),
        }
        let (mut ops, mut opts): (Vec<&Item>, Vec<String>) = (Vec::new(), Vec::new());
        let mut props: Vec<(String, Vec<Item>)> = Vec::new();
        for x in it {
            match x {
                Item::Layer(_) | Item::Group(_) if opts.is_empty() && props.is_empty() => ops.push(x),
                Item::Words(w) if props.is_empty() => opts.extend(w.iter().cloned()),
                Item::Bracket(b) => match b.as_slice() {
                    [Item::Layer(p) | Item::Var(p), Item::Sym(eq), e @ ..] if eq == "=" && !e.is_empty() => props.push((p.clone(), e.to_vec())),
                    [Item::Words(p), Item::Sym(eq), e @ ..] if p.len() == 1 && eq == "=" && !e.is_empty() => props.push((p[0].clone(), e.to_vec())),
                    _ => return Err(format!("property block {}", level_form(b))),
                },
                other => return Err(format!("item {}", level_form(std::slice::from_ref(other)))),
            }
        }
        if opts != ["OVERLAP", "ABUT", "ALSO", "MULTI"] {
            return Err(format!("options {:?} (only OVERLAP ABUT ALSO MULTI is read)", opts.join(" ")));
        }
        let (Some(first), true) = (ops.first(), !props.is_empty()) else { return Err("no primary layer or no property".into()) };
        let prim = as_poly(self.value(first)?)?;
        let polys = components(&prim);
        let mut poly_of = vec![0; prim.tiles.len()];
        for (k, g) in polys.iter().enumerate() {
            for &i in g {
                poly_of[i] = k;
            }
        }
        let pu = self.per_um;
        let pr: &Merged = &prim;
        // per secondary layer and primary polygon: the edge length on it (edge layers) or the polygons meeting it
        let mut length: HashMap<String, Vec<f64>> = HashMap::new();
        let mut count: HashMap<String, Vec<f64>> = HashMap::new();
        for x in &ops[1..] {
            let Item::Layer(l) = x else { return Err("a secondary that is not a named layer".into()) };
            match self.value(x)? {
                Value::Edges(es) => {
                    let mut v = vec![0.0; polys.len()];
                    for e in es.iter() {
                        // the edge's middle, at twice the resolution, on or inside a tile of the polygon
                        let (mx, my) = (e.a.0 as i64 + e.b.0 as i64, e.a.1 as i64 + e.b.1 as i64);
                        let near = Rect { x0: (mx / 2) as i32 - 1, y0: (my / 2) as i32 - 1, x1: (mx / 2) as i32 + 1, y1: (my / 2) as i32 + 1 };
                        let on: BTreeSet<usize> = prim
                            .idx
                            .overlaps(&near)
                            .into_iter()
                            .filter(|&i| {
                                let t = &prim.tiles[i as usize];
                                2 * t.x0 as i64 <= mx && mx <= 2 * t.x1 as i64 && 2 * t.y0 as i64 <= my && my <= 2 * t.y1 as i64
                            })
                            .map(|i| poly_of[i as usize])
                            .collect();
                        let len = ((e.b.0 - e.a.0) as f64).hypot((e.b.1 - e.a.1) as f64) / pu;
                        for k in on {
                            v[k] += len;
                        }
                    }
                    length.insert(l.clone(), v);
                }
                Value::Poly(m) => {
                    let mut v = vec![0.0; polys.len()];
                    for g in components(&m) {
                        let on: BTreeSet<usize> = g
                            .iter()
                            .flat_map(|&j| {
                                let u = m.tiles[j];
                                pr.idx.overlaps(&grown(&u, 1)).into_iter().filter(move |&i| meet(&pr.tiles[i as usize], &u))
                            })
                            .map(|i| poly_of[i as usize])
                            .collect();
                        for k in on {
                            v[k] += 1.0;
                        }
                    }
                    count.insert(l.clone(), v);
                }
                _ => return Err(format!("secondary {l}: neither rectilinear edges nor polygons")),
            }
        }
        let mut values = Vec::with_capacity(polys.len());
        for k in 0..polys.len() {
            let get = |f: &str, l: &str| -> Result<f64, String> {
                let table = match f {
                    "LENGTH" => &length,
                    "COUNT" => &count,
                    _ => return Err(format!("{f}({l}) not read")),
                };
                table.get(l).map(|v| v[k]).ok_or_else(|| format!("{f}({l}): not a secondary of that kind"))
            };
            values.push(props.iter().map(|(p, e)| Ok((p.to_ascii_lowercase(), ratio_expr(e, &get)?))).collect::<Result<Vec<_>, String>>()?);
        }
        Ok(Measured { name: name.to_string(), prim, poly_of, values })
    }
}

fn find_devices(cx: &mut Ctx, stmts: &[Stmt], models: &[String], measures: &[String]) -> Devices {
    let mut out = Devices::default();
    let mut measured = Vec::new();
    for m in measures {
        match cx.measure(m) {
            Ok(x) => measured.push(x),
            Err(why) => {
                out.unsettled.push(format!("measurement {m}: {why}"));
                return out;
            }
        }
    }
    let rules = stmts.iter().filter_map(|s| if let Stmt::Plain { toks, .. } = s { device_rule(toks) } else { None });
    let rules: Vec<DeviceRule> = rules.collect();
    // how many statements have each seed layer
    let mut variants: HashMap<String, usize> = HashMap::new();
    for d in &rules {
        *variants.entry(d.seed.clone()).or_default() += 1;
    }
    let rules: Vec<DeviceRule> = rules.into_iter().filter(|d| models.iter().any(|m| m.eq_ignore_ascii_case(&d.model))).collect();
    // a model asked for that no readable DEVICE statement gives is said, not left out: its devices would be missing
    for m in models {
        if !rules.iter().any(|d| d.model.eq_ignore_ascii_case(m)) {
            out.unsettled.push(format!("{m}: the deck has no DEVICE statement of this model that can be read"));
        }
    }
    cx.conn = cx.connects.len();
    let nets = match cx.nets() {
        Ok(n) => n,
        Err(why) => {
            out.unsettled.push(format!("connectivity: {why}"));
            return out;
        }
    };
    let (named, _) = cx.labelled(&nets);
    let mut seen: BTreeMap<&String, usize> = BTreeMap::new();
    for (n, ts) in &named {
        if ts.len() > 1 {
            out.label_conflicts.push(format!("one net labelled {}: a short", ts.iter().cloned().collect::<Vec<_>>().join(" and ")));
        }
        for t in ts {
            if seen.insert(t, *n).is_some() {
                out.label_conflicts.push(format!("label {t} on two nets: an open, or joined outside this cell"));
            }
        }
    }
    out.unsettled.extend(out.label_conflicts.iter().cloned());
    out.labels = named.iter().filter_map(|(n, ts)| Some((*n, ts.iter().next()?.clone()))).collect();
    out.named = named;
    // seeds whose pins fit, but not the auxiliary layers: by seed layer and box, (model, what is missing)
    let mut short_of: BTreeMap<(String, [i32; 4]), (String, String)> = BTreeMap::new();
    let mut taken: BTreeSet<(String, [i32; 4])> = BTreeSet::new();
    for d in &rules {
        let seed = match cx.layer(&d.seed).and_then(as_poly) {
            Ok(m) => m,
            Err(why) => {
                out.unsettled.push(format!("{}: {why}", d.model));
                continue;
            }
        };
        let aux: Vec<(&String, Result<Arc<Merged>, String>)> =
            if seed.tiles.is_empty() { Vec::new() } else { d.aux.iter().map(|l| (l, cx.layer(l).and_then(as_poly))).collect() };
        for g in components(&seed) {
            let ts: Vec<Rect> = g.iter().map(|&i| seed.tiles[i]).collect();
            let at = bbox_of(&ts).expect("a polygon has a tile");
            let key = (d.seed.clone(), [at.x0, at.y0, at.x1, at.y1]);
            let mut pins: Vec<(String, usize)> = Vec::new();
            let mut why = None;
            for (k, (layer, pin)) in d.pins.iter().enumerate() {
                let Some((m, polys, net, of)) = nets.layers.get(layer) else {
                    why = Some(format!("pin {pin} on a layer not in the connectivity"));
                    break;
                };
                // The polygons with a tile that meets the device, ascending, as a scan of every polygon gives them: the
                // layer's tile index asked one unit wider (it answers overlap with area only), then the closed test.
                // A scan of every polygon per device took hours on a block of 10^5 devices.
                let hit: std::collections::BTreeSet<usize> = ts
                    .iter()
                    .flat_map(|u| m.idx.overlaps(&grown(u, 1)).into_iter().filter(move |&i| meet(&m.tiles[i as usize], u)))
                    .map(|i| of[i as usize])
                    .collect();
                let mut on: Vec<(Rect, usize)> =
                    hit.into_iter().map(|j| (bbox_of(&polys[j]).expect("a polygon has a tile"), net[j])).collect();
                on.sort_by_key(|(b, _)| (b.x0, b.y0));
                let same: Vec<usize> = (0..d.pins.len()).filter(|&j| d.pins[j].0 == *layer).collect();
                let nth = same.iter().position(|&j| j == k).expect("the pin itself");
                match on.len() {
                    1 => pins.push((pin.clone(), on[0].1)),
                    n if n == same.len() => pins.push((pin.clone(), on[nth].1)),
                    // one pin drawn as several shapes (the fingers of a capacitor): they are one pin when one net
                    n if n > 1 && same.len() == 1 && on.iter().all(|x| x.1 == on[0].1) => pins.push((pin.clone(), on[0].1)),
                    n => {
                        why = Some(format!("pin {pin}: {n} shapes of its layer meet the device"));
                        break;
                    }
                }
            }
            if why.is_none() {
                let met = |m: &Merged| ts.iter().any(|u| m.idx.overlaps(&grown(u, 1)).into_iter().any(|i| meet(&m.tiles[i as usize], u)));
                let missing = aux.iter().find_map(|(l, v)| match v {
                    Ok(m) if met(m) => None,
                    Ok(_) => Some(format!("no shape of auxiliary layer {l} meets it")),
                    // a layer not read matters where it tells one statement from another
                    Err(_) if variants[&d.seed] == 1 => None,
                    Err(e) => Some(format!("auxiliary layer {l}: {e}")),
                });
                if let Some(m) = missing {
                    short_of.entry(key).or_insert((d.model.clone(), m));
                    continue;
                }
                taken.insert(key.clone());
            }
            match why {
                None => match measured.iter().map(|m| m.under(&ts)).collect::<Result<Vec<_>, String>>() {
                    Ok(v) => out.found.push(Device { model: d.model.clone(), at, pins, props: v.concat() }),
                    Err(w) => out.unsettled.push(format!("{} at ({}, {}): {w}", d.model, at.x0, at.y0)),
                },
                // statements with one seed may differ in a pin's layer (a gate per oxide): the seed is the statement
                // whose pins it has, and is listed only when it has those of none
                Some(w) if variants[&d.seed] > 1 => {
                    short_of.entry(key).or_insert((d.model.clone(), w));
                }
                Some(w) => out.unsettled.push(format!("{} at ({}, {}): {w}", d.model, at.x0, at.y0)),
            }
        }
    }
    for ((seed, at), (model, why)) in short_of {
        if !taken.contains(&(seed, at)) {
            out.unsettled.push(format!("{model} at ({}, {}): {why}", at[0], at[1]));
        }
    }
    out.left_out = cx.lenient.take().unwrap_or_default();
    out.unsettled.extend(std::mem::take(&mut cx.soft_conflicts));
    out
}

/// The devices of the models named in a layout, by the deck's own DEVICE and CONNECT statements.
pub fn devices(stmts: &[Stmt], drawn: &Drawn, texts: &Texts, per_um: f64, models: &[String]) -> Devices {
    devices_measured(stmts, drawn, texts, per_um, models, &[])
}

/// [`devices`], each device also carrying the values of the deck's measurement statements named in `measures`
/// (`name = DFM PROPERTY primary other... [prop = expression]...`), from the primary polygon under its seed.
/// A device with no such polygon, or with more than one, is not settled.
///
/// A hole holding an island of its layer has no settled output in HOLES. When the layout has one where the deck
/// asks, the devices are found under both readings and only those that come out the same in both are kept; the
/// others are not settled.
pub fn devices_measured(stmts: &[Stmt], drawn: &Drawn, texts: &Texts, per_um: f64, models: &[String], measures: &[String]) -> Devices {
    let run = |less_island| {
        let (_, _, d, met) =
            drive(stmts, drawn, texts, per_um, &[], Some(models), measures, Some(HoleReading { less_island }), 1, &|_, _, _| {});
        (d, met)
    };
    let (first, met) = run(false);
    if !met {
        return first;
    }
    agreed(first, run(true).0)
}

/// What two readings of one layout agree on: the devices of the same model at the same seed, with the same
/// measured values and the same nets up to their numbering (and the same labels on them). Everything either
/// leaves unsettled stays so, and a device only one of them has, or has otherwise, is added to it.
fn agreed(a: Devices, b: Devices) -> Devices {
    type Key<'a> = (&'a str, i32, i32, i32, i32);
    fn by_seed(d: &Devices) -> BTreeMap<Key<'_>, Vec<&Device>> {
        let mut m: BTreeMap<Key, Vec<&Device>> = BTreeMap::new();
        for x in &d.found {
            m.entry((&x.model, x.at.x0, x.at.y0, x.at.x1, x.at.y1)).or_default().push(x);
        }
        m
    }
    let (ma, mb) = (by_seed(&a), by_seed(&b));
    let (mut to, mut from): (HashMap<usize, usize>, HashMap<usize, usize>) = Default::default();
    let mut differ: BTreeSet<Key> = BTreeSet::new();
    for (k, xs) in &ma {
        let ys = mb.get(k).map_or(&[][..], |v| v);
        let same = xs.len() == ys.len()
            && xs.iter().zip(ys).all(|(x, y)| {
                x.props == y.props
                    && x.pins.len() == y.pins.len()
                    && x.pins.iter().zip(&y.pins).all(|(p, q)| {
                        p.0 == q.0
                            && *to.entry(p.1).or_insert(q.1) == q.1
                            && *from.entry(q.1).or_insert(p.1) == p.1
                            && a.named.get(&p.1) == b.named.get(&q.1)
                    })
            });
        if !same {
            differ.insert(*k);
        }
    }
    differ.extend(mb.keys().filter(|k| !ma.contains_key(*k)));
    let join = |x: &[String], y: &[String]| {
        let mut v = x.to_vec();
        v.extend(y.iter().filter(|w| !x.contains(w)).cloned());
        v
    };
    let mut unsettled = join(&a.unsettled, &b.unsettled);
    for k in &differ {
        let w = format!("{} at ({}, {}): depends on how HOLES reads a hole holding an island of its layer", k.0, k.1, k.2);
        if !unsettled.contains(&w) {
            unsettled.push(w);
        }
    }
    let found =
        a.found.iter().filter(|x| !differ.contains(&(x.model.as_str(), x.at.x0, x.at.y0, x.at.x1, x.at.y1))).cloned().collect();
    Devices {
        found,
        label_conflicts: join(&a.label_conflicts, &b.label_conflicts),
        left_out: join(&a.left_out, &b.left_out),
        unsettled,
        labels: a.labels,
        named: a.named,
    }
}

/// The driver: the three stages in order, for the rules named (all when `only` is empty).
/// The rules that could find nothing on this layout: every declared layer a rule reaches, through the definitions
/// it names (rule-local ones included), has no shape and no text drawn. A 0 from such a rule says nothing about the
/// layout, and must not read as a clean result. Names are matched in any capitals and every word that names a
/// layer or a definition is followed, so the walk reaches a superset of what the rule reads: it can miss a vacuous
/// rule, never mark one that reads a drawn shape. A rule that reaches no declared layer at all is not marked.
pub fn vacuous_rules(stmts: &[Stmt], drawn: &Drawn, texts: &Texts) -> std::collections::HashSet<String> {
    let (stmts, _) = expand_deck_macros(stmts);
    let (map, _) = layer_map(&stmts);
    let up = |w: &str| w.to_ascii_uppercase();
    let mut declared: HashMap<String, bool> = HashMap::new();
    for (name, srcs) in &map {
        let drawn_here = srcs.iter().any(|&(l, dt)| {
            let hit = |&(dl, ddt): &(i16, i16)| dl == l && dt.is_none_or(|d| d == ddt);
            drawn.iter().any(|(k, ps)| hit(k) && !ps.is_empty()) || texts.iter().any(|(k, ts)| hit(k) && !ts.is_empty())
        });
        *declared.entry(up(name)).or_default() |= drawn_here;
    }
    let mut defs: HashMap<String, Vec<&[Tok]>> = HashMap::new();
    for (n, rhs) in stmts.iter().filter_map(|st| if let Stmt::Plain { toks, .. } = st { assignment(toks) } else { None }) {
        defs.entry(up(n)).or_default().push(rhs);
    }
    let mut out = std::collections::HashSet::new();
    for st in &stmts {
        let Stmt::Rule { name, body, .. } = st else { continue };
        let mut todo: Vec<&[Tok]> = body.iter().map(|t| &t[..]).collect();
        let mut seen = std::collections::HashSet::new();
        let (mut reached, mut any_drawn) = (false, false);
        while let Some(toks) = todo.pop() {
            for t in toks {
                let (Tok::Word(w) | Tok::Str(w)) = t else { continue };
                let w = up(w);
                if !seen.insert(w.clone()) {
                    continue;
                }
                if let Some(&d) = declared.get(&w) {
                    reached = true;
                    any_drawn |= d;
                }
                if let Some(rhs) = defs.get(&w) {
                    todo.extend(rhs.iter().copied());
                }
            }
        }
        if reached && !any_drawn {
            out.insert(name.clone());
        }
    }
    out
}

pub fn run(stmts: &[Stmt], drawn: &Drawn, texts: &Texts, per_um: f64, only: &[String]) -> (Vec<RuleRun>, Vec<String>) {
    run_told(stmts, drawn, texts, per_um, only, 4, &|_, _, _| {})
}

/// Told at the end of a rule: the rule, its seconds, and the layers derived for it that took a second or more.
pub type Told<'a> = &'a dyn Fn(&RuleRun, f64, &[(String, f64)]);

/// `run`, with each rule and the seconds it took told as it ends: a whole deck on a whole block is long, and a
/// silent run cannot be told from a stuck one. The rules run on so many threads; what comes back does not depend
/// on it, only the order in which `done` hears of them.
pub fn run_told(stmts: &[Stmt], drawn: &Drawn, texts: &Texts, per_um: f64, only: &[String], threads: usize, done: Told) -> (Vec<RuleRun>, Vec<String>) {
    let (runs, problems, ..) = drive(stmts, drawn, texts, per_um, only, None, &[], None, threads, done);
    (runs, problems)
}

#[allow(clippy::too_many_arguments)]
fn drive(stmts: &[Stmt], drawn: &Drawn, texts: &Texts, per_um: f64, only: &[String], devices: Option<&[String]>, measures: &[String], holes: Option<HoleReading>, threads: usize, done: Told) -> (Vec<RuleRun>, Vec<String>, Devices, bool) {
    let (stmts, unexpanded) = expand_deck_macros(stmts);
    let stmts = &stmts[..];
    let tmap = text_map(stmts);
    let sy = crate::deck::symbols(stmts);
    let (map, mut problems) = layer_map(stmts);
    problems.extend(unexpanded);
    let defs = definitions(stmts);
    let vars = variables(stmts, &sy);
    let (connects, def_conn, at) = connectivity(stmts);
    // soft connections: the body of a transistor is a well, tied through them, and rules ask for a well's net
    let soft: Vec<(String, String, Option<String>)> = stmts
        .iter()
        .filter_map(|st| {
            let Stmt::Plain { toks, .. } = st else { return None };
            let w: Vec<&String> = toks.iter().filter_map(|t| if let Tok::Word(w) = t { Some(w) } else { None }).collect();
            match w.as_slice() {
                [h, a, b] if h.eq_ignore_ascii_case("SCONNECT") => Some((a.to_string(), b.to_string(), None)),
                [h, a, b, by, c] if h.eq_ignore_ascii_case("SCONNECT") && by.eq_ignore_ascii_case("BY") => {
                    Some((a.to_string(), b.to_string(), Some(c.to_string())))
                }
                _ => None,
            }
        })
        .collect();
    let name_lists: HashMap<String, Vec<String>> = stmts
        .iter()
        .filter_map(|st| {
            let Stmt::Plain { toks, .. } = st else { return None };
            let [Tok::Word(h), Tok::Word(name), names @ ..] = toks.as_slice() else { return None };
            let names: Option<Vec<String>> = names.iter().map(|t| if let Tok::Str(v) = t { Some(v.trim().to_string()) } else { None }).collect();
            (h.eq_ignore_ascii_case("VARIABLE")).then_some(())?;
            names.filter(|n| !n.is_empty()).map(|n| (name.clone(), n))
        })
        .collect();
    let attach: Vec<(String, String)> = stmts
        .iter()
        .filter_map(|st| match st {
            Stmt::Plain { toks, .. } => match toks.as_slice() {
                [Tok::Word(h), Tok::Word(text), Tok::Word(layer)] if h.eq_ignore_ascii_case("ATTACH") => Some((text.clone(), layer.clone())),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let total = connects.len();
    let context = |store, me| Ctx {
        store,
        me,
        holes,
        holes_met: false,
        sy: &sy,
        defs: &defs,
        map: &map,
        drawn,
        texts,
        text_map: &tmap,
        vars: &vars,
        per_um,
        precision: stmts.iter().find_map(|st| match st {
            Stmt::Plain { toks, .. } => match &toks[..] {
                [Tok::Word(h), Tok::Num(v)] if h.eq_ignore_ascii_case("PRECISION") && *v > 0.0 => Some(*v),
                _ => None,
            },
            _ => None,
        }),
        memo: HashMap::new(),
        inner: 0.0,
        slow: Vec::new(),
        locals: HashMap::new(),
        local_memo: HashMap::new(),
        group_memo: HashMap::new(),
        lenient: devices.map(|_| Vec::new()),
        soft: soft.clone(),
        soft_conflicts: Vec::new(),
        connects: connects.clone(),
        conn: total,
        attach: attach.clone(),
        name_lists: &name_lists,
        net_labels: HashMap::new(),
        def_conn: def_conn.clone(),
        acc: HashMap::new(),
        last_acc: None,
        net_values: HashMap::new(),
    };
    if let Some(models) = devices {
        let store = Store::default();
        let mut cx = context(&store, 0);
        let d = find_devices(&mut cx, stmts, models, measures);
        return (Vec::new(), problems, d, cx.holes_met);
    }
    // macros: CMACRO name args... in a rule body is the macro's body with each parameter word replaced by its
    // argument, in place
    let macros: HashMap<&str, (&[String], &[Vec<Tok>])> = stmts
        .iter()
        .filter_map(|st| if let Stmt::Macro { name, params, body, .. } = st { Some((name.as_str(), (&params[..], &body[..]))) } else { None })
        .collect();
    let expand = |body: &[Vec<Tok>]| -> Result<Vec<Vec<Tok>>, String> {
        let mut v = Vec::new();
        for t in body {
            match (t.first(), t.get(1)) {
                (Some(Tok::Word(c)), Some(Tok::Word(m))) if c.eq_ignore_ascii_case("CMACRO") => {
                    let (ps, mb) = macros.get(m.as_str()).ok_or_else(|| format!("form not run: CMACRO of {m}, not a macro of the deck"))?;
                    let args = &t[2..];
                    if args.len() != ps.len() {
                        return Err(format!("form not run: CMACRO {m} with {} arguments for {} parameters", args.len(), ps.len()));
                    }
                    for st in mb.iter() {
                        v.push(
                            st.iter()
                                .map(|x| match x {
                                    Tok::Word(w) => ps.iter().position(|p| p == w).map_or_else(|| x.clone(), |i| args[i].clone()),
                                    _ => x.clone(),
                                })
                                .collect(),
                        );
                    }
                }
                _ => v.push(t.clone()),
            }
        }
        Ok(v)
    };
    // each rule with the CONNECTs before it
    let rules = stmts.iter().filter_map(|st| if let Stmt::Rule { name, body, .. } = st { Some((name, expand(body))) } else { None });
    let rules: Vec<_> = rules.zip(&at).filter(|((name, _), _)| only.is_empty() || only.contains(name)).map(|((name, body), &conn)| (name, body, conn)).collect();
    // what each definition and each rule names, and the connectivity it may ask for
    let named = |toks: &mut dyn Iterator<Item = &Tok>, conn: usize| -> Vec<Key> {
        let words = toks.filter_map(|t| if let Tok::Word(w) = t { Some(w) } else { None });
        let names: BTreeSet<&String> = words.filter(|w| defs.contains_key(*w) || map.contains_key(*w)).collect();
        names.into_iter().map(|n| Key::Layer(n.clone())).chain(std::iter::once(Key::Nets(conn))).collect()
    };
    let def_reads = defs.iter().map(|(n, toks)| (n.clone(), named(&mut toks.iter(), def_conn.get(n).copied().unwrap_or(total)))).collect();
    let reads: Vec<Vec<Key>> = rules.iter().map(|(_, b, conn)| b.as_ref().map_or_else(|_| Vec::new(), |b| named(&mut b.iter().flatten(), *conn))).collect();
    // any connectivity may ask for these
    let stamped = defs.iter().filter(|(_, t)| matches!(t.first(), Some(Tok::Word(s)) if s.eq_ignore_ascii_case("STAMP"))).map(|(n, _)| n);
    let pinned = connects.iter().flatten().chain(stamped).map(|n| Key::Layer(n.clone())).collect();
    let store = Store::new(def_reads, &reads, &pinned, threads.max(1));

    let next = std::sync::atomic::AtomicUsize::new(0);
    let holes_met = std::sync::atomic::AtomicBool::new(false);
    let mut out: Vec<Option<RuleRun>> = rules.iter().map(|_| None).collect();
    let work = |me: usize, told: std::sync::mpsc::Sender<Ended>| {
        let mut cx = context(&store, me);
        loop {
            let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let Some((name, body, conn)) = rules.get(i) else { break };
            cx.conn = *conn;
            let place = store.enter();
            let t0 = std::time::Instant::now();
            let r = match body {
                Ok(b) => eval_rule(&mut cx, name, b),
                Err(why) => RuleRun { name: name.to_string(), not_run: Some(why.clone()), markers: vec![] },
            };
            store.read(&reads[i]);
            drop(place);
            // the receiver outlives the workers
            let _ = told.send((i, r, t0.elapsed().as_secs_f64(), std::mem::take(&mut cx.slow)));
        }
        holes_met.fetch_or(cx.holes_met, std::sync::atomic::Ordering::Relaxed);
    };
    std::thread::scope(|s| {
        let (tx, rx) = std::sync::mpsc::channel();
        for me in 0..(threads.max(1) * WAITING).clamp(1, rules.len().max(1)) {
            let (tx, work) = (tx.clone(), &work);
            std::thread::Builder::new().stack_size(WORKER_STACK).spawn_scoped(s, move || work(me, tx)).expect("a thread for the rules");
        }
        drop(tx);
        for (i, r, secs, slow) in rx {
            done(&r, secs, &slow);
            out[i] = Some(r);
        }
    });
    (out.into_iter().flatten().collect(), problems, Devices::default(), holes_met.into_inner())
}

/// A rule by its place in the deck, its result, its seconds, and the layers derived for it that took a second or more.
type Ended = (usize, RuleRun, f64, Vec<(String, f64)>);

/// Threads per place to work, so that a place is not empty while others wait for a layer.
const WAITING: usize = 4;

/// A definition nested deeply is evaluated by recursion.
const WORKER_STACK: usize = 64 << 20;

#[cfg(test)]
mod tests {
    /// WITH NEIGHBOR counts: the grid search gives the counts of a search over every pair, for each comparison it
    /// is used for, on random middles plus a column of one x (the via column that made the x-only window quadratic);
    /// limits that are not whole units, and middles on a cell boundary, included. One layer: a polygon is not its own
    /// neighbour, another polygon with the same middle is.
    #[test]
    fn neighbour_grid_counts_as_every_pair() {
        let mut x = 0x2545f4914f6cdd1du64;
        let mut rnd = |m: i64| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x % m as u64) as i64
        };
        let tile = |i: i64| vec![Rect { x0: i as i32, y0: 0, x1: i as i32 + 1, y1: 1 }];
        let mut mids: Vec<(i64, i64, Vec<Rect>)> = (0..300).map(|i| (rnd(400) - 200, rnd(400) - 200, tile(i))).collect();
        mids.extend((0..60).map(|i| (17, i * 9 - 250, tile(1000 + i))));
        mids.push((17, 2, tile(5000)));
        mids.push((17, 2, tile(5001)));
        for lim in [1.0, 9.0, 12.5, 40.0, 63.999] {
            for cmp in ["<", "<=", "=="] {
                let got = super::neighbour_counts(&mids, &mids, lim, cmp, false, None).expect("one layer is never refused");
                for (k, (x, y, ts)) in mids.iter().enumerate() {
                    let want = mids
                        .iter()
                        .filter(|m| m.2 != *ts)
                        .filter(|m| super::compare_f((((m.0 - x).pow(2) + (m.1 - y).pow(2)) as f64).sqrt(), cmp, lim))
                        .count() as i64;
                    assert_eq!(got[k], want, "middle {k} ({x}, {y}) under {cmp} {lim}");
                }
            }
        }
        // two layers sharing a middle: refused, by the grid as by the window
        let b = vec![(17, 2, tile(9000))];
        assert!(super::neighbour_counts(&mids, &b, 5.0, "<", true, None).is_none());
        assert!(super::neighbour_counts(&mids, &b, 5.0, ">", true, None).is_none());
    }

    use super::*;

    fn rect(x0: i32, y0: i32, x1: i32, y1: i32) -> Vec<(i32, i32)> {
        vec![(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
    }

    /// Run the rules of `deck` text over shapes given per (layer, datatype); per_um 1000 (nm units).
    type Shape = ((i16, i16), Vec<(i32, i32)>);

    fn go(deck: &str, shapes: &[Shape]) -> Vec<(String, Option<String>, usize)> {
        // one directory per call: tests run in parallel, and two decks of the same length once shared one
        static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let k = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("deck-eval-{}-{k}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        let mut drawn: Drawn = BTreeMap::new();
        for (k, p) in shapes {
            drawn.entry(*k).or_default().push(p.clone());
        }
        run(&st, &drawn, &Texts::new(), 1000.0, &[]).0.into_iter().map(|r| (r.name, r.not_run, r.markers.len())).collect()
    }

    /// Rule (the reference flow's checker, KLayout 0.30.4 DRC on the box): a limit in microns between two grid steps
    /// is rounded to the nearest database unit, half up, before it is measured. On a 0.001 grid, boxes 50 apart, 51
    /// apart, and a corner pair 50 apart (30, 40): `space(0.0504)` flags none (limit 50), `space(0.0505)` the gap of
    /// 50 and the corner (limit 51), `space(0.051)` still not the gap of 51.
    #[test]
    fn a_limit_between_grid_steps_rounds_to_the_nearest_unit() {
        let deck = "LAYER A 1\nR1 { EXT A < 0.0504 }\nR2 { EXT A < 0.0505 ABUT < 90 SINGULAR }\nR3 { EXT A < 0.051 OPPOSITE }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((1, 0), rect(150, 0, 250, 100)),
            ((1, 0), rect(1000, 0, 1100, 100)),
            ((1, 0), rect(1151, 0, 1251, 100)),
            ((1, 0), rect(3000, 0, 3100, 100)),
            ((1, 0), rect(3130, 140, 3230, 240)),
        ];
        let got: Vec<(Option<String>, usize)> = go(deck, &shapes).into_iter().map(|g| (g.1, g.2)).collect();
        assert_eq!(got, [(None, 0), (None, 2), (None, 1)]);
    }

    /// Rule (reading, see the SIZE ... TRUNCATE form): on orthogonal shapes TRUNCATE leaves SIZE as it is, with
    /// UNDEROVER and OVERUNDER too; on an angled shape it is not run, naming the truncation. A 100-wide bar with a
    /// 30-wide tab and a 20 gap to a second bar: each form gives what it gives without TRUNCATE.
    #[test]
    fn size_truncate_is_the_same_size_on_orthogonal_shapes() {
        let forms = ["BY 0.02", "BY 0.02 UNDEROVER", "BY 0.02 OVERUNDER"];
        let mut deck = String::from("LAYER A 1\nLAYER T 2\n");
        for (k, f) in forms.iter().enumerate() {
            let t = f.replacen("BY 0.02", "BY 0.02 TRUNCATE 0.02", 1);
            deck += &format!("X{k} {{ (SIZE A {t}) XOR (SIZE A {f}) }}\nN{k} {{ AREA (SIZE A {t}) > 0 }}\n");
        }
        deck += "R { SIZE T BY 0.01 TRUNCATE 0.01 }\nZ { (SIZE A BY 0.02 TRUNCATE 0) XOR (SIZE A BY 0.02) }\n\
                 Z0 { (SIZE A BY 0 TRUNCATE 0) XOR A }\nNEG { SIZE A BY 0.02 TRUNCATE -0.01 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 1000, 100)),
            ((1, 0), rect(400, 100, 430, 160)),
            ((1, 0), rect(0, 180, 1000, 280)),
            ((2, 0), vec![(0, 1000), (100, 1000), (0, 1100)]),
        ];
        let got = go(&deck, &shapes);
        let st: Vec<(&str, Option<usize>)> = got.iter().map(|(n, w, c)| (n.as_str(), w.is_none().then_some(*c))).collect();
        // over: one merged shape; under-over: the tab goes, two bars; over-under: the gap fills, one shape
        assert_eq!(st[..6], [("X0", Some(0)), ("N0", Some(1)), ("X1", Some(0)), ("N1", Some(2)), ("X2", Some(0)), ("N2", Some(1))]);
        assert!(got[6].1.as_deref().is_some_and(|w| w.contains("angled")), "{:?}", got[6]);
        assert_eq!((&got[7].1, got[7].2, &got[8].1, got[8].2), (&None, 0, &None, 0), "a truncation of 0 runs, and changes nothing");
        assert!(got[9].1.is_some(), "a negative truncation is not run: {:?}", got[9]);
    }

    /// Rule (reading, as the OPPOSITE path reads it): SYMMETRIC without EXTENDED changes nothing, on the REGION
    /// form too, which runs in another path. A 40-wide bar between two edge-layer strips: with and without it, the
    /// same width region; on the polygon layer, the same.
    #[test]
    fn symmetric_without_extended_changes_nothing_on_region() {
        let deck = "LAYER A 1\nLAYER B 2\nE = A COIN EDGE B\nR1 { INT E < 0.05 ABUT < 90 OPPOSITE SYMMETRIC REGION }\n\
                    R2 { INT E < 0.05 ABUT < 90 OPPOSITE REGION }\nR3 { INT A < 0.05 ABUT < 90 OPPOSITE SYMMETRIC REGION }\n\
                    R4 { INT A < 0.05 ABUT < 90 OPPOSITE REGION }\nR5 { (INT A < 0.05 OPPOSITE SYMMETRIC REGION) XOR (INT A < 0.05 OPPOSITE REGION) }\n";
        let got = go(deck, &[((1, 0), rect(0, 0, 40, 100)), ((2, 0), rect(-10, 0, 0, 100)), ((2, 0), rect(40, 0, 50, 100))]);
        let st: Vec<(Option<String>, usize)> = got.into_iter().map(|g| (g.1, g.2)).collect();
        assert_eq!(st, [(None, 1), (None, 1), (None, 1), (None, 1), (None, 0)]);
    }

    /// Rule: `RECTANGLE L c1 a BY c2 b` asks one pair of sides for c1 and the other pair for c2, whichever way the
    /// rectangle lies and whichever constraint names the longer side. Under `>= 0.03 BY == 0.1`: a 40 x 100 box and
    /// a 100 x 40 one are kept, a 40 x 30 is not. Under `>= 0.05 BY == 0.004` (long side first): 90 x 4 and 4 x 90
    /// are kept, 40 x 4 is too short.
    #[test]
    fn rectangle_sides_are_met_whichever_way_it_lies() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nLAYER D 4\nR1 { RECTANGLE A >= 0.03 BY == 0.1 }\nR2 { NOT RECTANGLE A >= 0.03 BY == 0.1 }\n\
                    R3 { RECTANGLE B >= 0.03 BY == 0.1 }\nR4 { RECTANGLE C >= 0.05 BY == 0.004 }\nR5 { RECTANGLE A >= 0.05 BY == 0.004 }\n\
                    R6 { RECTANGLE D >= 0.05 BY == 0.004 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 40, 100)),
            ((1, 0), rect(400, 0, 440, 30)),
            ((2, 0), rect(0, 0, 100, 40)),
            ((3, 0), rect(0, 0, 4, 90)),
            ((4, 0), rect(0, 0, 90, 4)),
            ((4, 0), rect(0, 100, 40, 104)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), Some(1), Some(1), Some(0), Some(1)], "{r:?}");
    }

    /// Rule: `NOT RECTANGLE L == a ORTHOGONAL ONLY` ("the bar's length is a") passes a bar with either pair of sides
    /// a long: 110 x 30 and 30 x 110 pass, 100 x 30 does not. `== a BY >= a ORTHOGONAL ONLY` passes 80 x 90
    /// and 90 x 80, not 70 x 90. A single comparison other than == is not run.
    #[test]
    fn rectangle_by_one_length_and_orthogonal_only() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { NOT RECTANGLE A == 0.11 ORTHOGONAL ONLY }\nR2 { RECTANGLE A == 0.11 }\n\
                    R3 { NOT RECTANGLE B == 0.08 BY >= 0.08 ORTHOGONAL ONLY }\nR4 { RECTANGLE A > 0.11 }\nR5 { RECTANGLE C == 0.05 }\n\
                    R6 { RECTANGLE C == 0.05 ORTHOGONAL ONLY }\nLAYER C 3\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 110, 30)),
            ((1, 0), rect(200, 0, 230, 110)),
            ((1, 0), rect(400, 0, 500, 30)),
            ((2, 0), rect(0, 0, 80, 90)),
            ((2, 0), rect(200, 0, 290, 80)),
            ((2, 0), rect(400, 0, 470, 90)),
            ((3, 0), vec![(0, 0), (40, 30), (25, 50), (-15, 20)]), // sides 50 and 25, tilted
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(2), Some(1), None, Some(1), Some(0)], "{r:?}");
    }

    /// Rule (Euclidean `== d REGION`): a parallel pair facing over a run is at d over that run alone, so the region
    /// is the OPPOSITE one; a corner pair at exactly d has no settled region and is not run. Horizontal edges of two
    /// boxes 100 apart, facing over 40 (offset 60), under `INT E == 0.1 REGION` on the edges of the union hole: the
    /// region is the 40 x 100 run. Two boxes whose horizontal edges are 60 apart vertically and 80 along (a corner
    /// pair at exactly 100) are not run.
    #[test]
    fn exact_euclidean_region_is_the_opposite_region_or_not_run() {
        let deck = "LAYER A 1\nLAYER B 2\nEA = ANGLE A == 0\nEB = ANGLE B == 0\nR1 { EXT EA == 0.1 REGION }\nR2 { EXT EB == 0.1 REGION }\n\
                    R3 { EXT EA == 0.1 OPPOSITE REGION }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 50)),
            ((1, 0), rect(60, 150, 160, 200)),
            ((2, 0), rect(0, 0, 100, 50)),
            ((2, 0), rect(180, 110, 280, 160)),
        ];
        let got = go(deck, &shapes);
        assert_eq!((&got[0].1, got[0].2), (&None, 1), "{:?}", got[0]);
        assert_eq!(got[0].2, got[2].2);
        assert!(got[1].1.as_deref().is_some_and(|w| w.contains("corner or non-parallel")), "{:?}", got[1]);
        // the same with the edges of one operand: in brackets, the parts measured, as with OPPOSITE
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nR1 { INT [A] == 0.04 }\nR2 { INT [A] == 0.04 OPPOSITE }\nR3 { EXT [B] C == 0.1 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 40, 100)), ((2, 0), rect(0, 0, 100, 50)), ((3, 0), rect(180, 110, 280, 160))];
        let got = go(deck, &shapes);
        assert_eq!((&got[0].1, got[0].2), (&None, got[1].2), "{got:?}");
        assert!(got[0].2 > 0, "{got:?}");
        assert!(got[2].1.as_deref().is_some_and(|w| w.contains("corner or non-parallel")), "{got:?}");
    }

    /// A rule all of whose layers, through its definitions, hold no shape is vacuous; one that reaches a drawn shape,
    /// or one that names a layer only through a rule-local definition, is judged the same way.
    #[test]
    fn a_rule_reading_only_empty_layers_is_vacuous() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nD = A AND B\nE = SIZE C BY 0.01\nR1 { INT D < 0.1 }\nR2 { INT E < 0.1 }\n\
                    R3 { x = d OR E\n x }\nR4 { INT b < 0.1 }\n";
        let dir = std::env::temp_dir().join(format!("deck-vacuous-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (stmts, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        let mut drawn = Drawn::new();
        drawn.insert((3, 0), vec![vec![(0, 0), (10, 0), (10, 10), (0, 10)]]);
        let v = vacuous_rules(&stmts, &drawn, &Texts::new());
        let mut got: Vec<&str> = v.iter().map(String::as_str).collect();
        got.sort();
        assert_eq!(got, ["R1", "R4"]);
    }

    /// Rule (the reference flow's checker, KLayout `extended(b, e, o, i, joined = true)`, measured on these shapes):
    /// CORNER FILL adds at each right-angle meeting the square facing neither edge. A 100 x 100 box gains 4 x 10^2
    /// outside and nothing inside; an L (100 x 100 less a 60 x 60 corner) gains 5 x 10^2 outside and 1 x 10^2 inside.
    /// Areas: box o 10 -> 4400, i 10 -> 3600, both -> 8000; L o -> 4400, i -> 3600, both -> 8000 (KLayout's figures).
    #[test]
    fn corner_fill_matches_the_klayout_joined_expansion() {
        let l_shape = vec![(0, 0), (100, 0), (100, 40), (40, 40), (40, 100), (0, 100)];
        for (shape, want) in [(rect(0, 0, 100, 100), [4400, 3600, 8000]), (l_shape, [4400, 3600, 8000])] {
            for (k, form) in ["OUTSIDE BY 0.01", "INSIDE BY 0.01", "INSIDE BY 0.01 OUTSIDE BY 0.01"].iter().enumerate() {
                let deck = format!("LAYER A 1\nX = EXPAND EDGE A {form} CORNER FILL\nR1 {{ AREA X == {} }}\n", want[k] as f64 / 1e6);
                let got = go(&deck, &[((1, 0), shape.clone())]);
                assert_eq!((&got[0].1, got[0].2), (&None, 1), "{form} on {:?}: {:?}", shape.len(), got[0]);
            }
        }
    }

    /// Rule (reading D4): CORNER TO CORNER keeps the pairs nearest at an end of each edge. Boxes meeting corner to
    /// corner (both of KLayout's pairs are end to end) keep 2, as NOT PROJ does: on orthogonal shapes a pair that
    /// faces across both measured sides without projecting is always nearest end to end, so the two agree there.
    /// The end-versus-inside test itself: a horizontal edge ending 10 short of a vertical one is nearest an end of
    /// each when the vertical one starts above it, and an end and an inside point when it runs past it.
    #[test]
    fn corner_to_corner_keeps_only_end_to_end_pairs() {
        let deck = "LAYER C 3\nLAYER D 4\nR1 { EXT C D < 0.24 CORNER TO CORNER }\nR2 { EXT C D < 0.24 NOT PROJ }\n\
                    R3 { EXT C D < 0.24 ABUT < 90 CORNER TO CORNER }\nR4 { EXT C D < 0.24 OPPOSITE CORNER TO CORNER }\n";
        let shapes = vec![((3, 0), rect(10000, 0, 11000, 2000)), ((4, 0), rect(11200, 2100, 12000, 5100))];
        let got: Vec<_> = go(deck, &shapes).into_iter().map(|g| (g.1, g.2)).collect();
        assert_eq!(got[..3], [(None, 2), (None, 2), (None, 2)], "{got:?}");
        assert!(got[3].0.is_some(), "{got:?}");
        let h = ((0, 0), (10, 0));
        assert!(any_measure::nearest_at_ends(h, ((20, 5), (20, 15))));
        assert!(!any_measure::nearest_at_ends(h, ((20, -5), (20, 15))));
        assert!(!any_measure::nearest_at_ends(((20, -5), (20, 15)), h));
    }

    /// Rule: PERIMETER keeps the polygons whose perimeter meets the constraint, holes included. A 40 x 100 box
    /// (280), a 60 x 60 box (240) and a 100 x 100 ring with a 20 x 20 hole (400 + 80).
    #[test]
    fn perimeter_selects_by_the_whole_boundary() {
        let deck = "LAYER A 1\nR1 { PERIMETER A != 0.28 }\nR2 { PERIMETER A == 0.48 }\nR3 { PERIMETER A > 0.24 < 0.4 }\nR4 { PERIMETER A <= 0.24 }\n";
        // the ring drawn as four boxes, merged into one polygon with a hole
        let shapes = vec![
            ((1, 0), rect(0, 0, 40, 100)),
            ((1, 0), rect(200, 0, 260, 60)),
            ((1, 0), rect(1000, 0, 1100, 40)),
            ((1, 0), rect(1000, 60, 1100, 100)),
            ((1, 0), rect(1000, 40, 1040, 60)),
            ((1, 0), rect(1060, 40, 1100, 60)),
        ];
        let got: Vec<_> = go(deck, &shapes).into_iter().map(|g| (g.1, g.2)).collect();
        assert_eq!(got, [(None, 2), (None, 1), (None, 1), (None, 1)], "{got:?}");
    }

    /// Rule (measured on the real tool, deck corpus): one-layer EXT with SPACE keeps only pairs between two polygons,
    /// with NOTCH only pairs within one. A U (a notch 40 wide) between two boxes 50 away: the plain check finds all
    /// three, SPACE the two box pairs, NOTCH the notch.
    #[test]
    fn space_and_notch_split_pairs_by_polygon() {
        let deck = "LAYER A 1\nR1 { EXT A < 0.06 }\nR2 { EXT A < 0.06 SPACE }\nR3 { EXT A < 0.06 NOTCH }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 40)),
            ((1, 0), rect(0, 40, 30, 200)),
            ((1, 0), rect(70, 40, 100, 200)),
            ((1, 0), rect(150, 0, 250, 200)),
            ((1, 0), rect(-150, 0, -50, 200)),
        ];
        let got: Vec<_> = go(deck, &shapes).into_iter().map(|g| (g.1, g.2)).collect();
        assert_eq!(got, [(None, 3), (None, 2), (None, 1)], "{got:?}");
    }

    /// A form refused as written is read again with its words respelt as layers in other capitals; when that is
    /// refused at the same level (a keyword read as a layer of its name), the first reason is the one reported. A
    /// rule-local layer `centers` and an EXTENTS square off the grid: the reason names the grid, not `EXTENTS L L n`.
    #[test]
    fn a_respelt_form_refused_again_reports_the_first_reason() {
        let deck = "LAYER A 1\nR0 { centers = EXTENTS A CENTERS 0.002\n centers }\nR1 { EXTENTS A CENTERS 0.003 }\n";
        let got = go(deck, &[((1, 0), rect(0, 0, 40, 100))]);
        assert_eq!(got[0].1, None);
        let why = got[1].1.as_deref().unwrap();
        assert!(why.contains("EXTENTS L CENTERS n") && why.contains("off the grid"), "{why}");
    }

    /// A form refused inside a deck layer names that layer, the innermost one, once: R reads Y, Y reads X, and the
    /// form is refused in X.
    #[test]
    fn a_refusal_names_the_innermost_deck_layer() {
        let deck = "LAYER A 1\nX = SHRINK A LEFT BY 0.01 LEFT BY 0.01\nY = X OR A\nR { Y }\nS { SHRINK A LEFT BY 0.01 LEFT BY 0.01 }\n";
        let got = go(deck, &[((1, 0), rect(0, 0, 100, 100))]);
        let why = got[0].1.as_deref().unwrap();
        assert!(why.ends_with(" [in layer X]") && why.matches("[in layer").count() == 1, "{why}");
        assert!(!got[1].1.as_deref().unwrap().contains("[in layer"), "a form in the rule itself names no layer");
    }

    /// Rule: `PROJ >= p` without OPPOSITE keeps the Euclidean distance and only filters the pairs by how far one
    /// WHOLE edge projects onto the other, as the reference flow's checker does (KLayout `separation` with
    /// `projection_limits`; every count below is KLayout 0.30.4's on the same shapes). A triangle whose 45-degree
    /// edge ends at (2000, 0) and a box whose corner (2000, 300) is 212 from that edge's line, inside its span: under
    /// 240 Euclidean, the box's left edge pairs (it projects 1980 onto the slanted edge) and its bottom edge too,
    /// but the bottom edge projects only 212, so `PROJ >= 1.001` keeps one pair. Square across (OPPOSITE) neither
    /// pairs: no part of the slanted edge lies within 240 square across the left edge. A limit of 2.5 keeps none.
    /// On orthogonal boxes 200 apart the filter is the shared run: 900 under 1.0, 1100 over it. `PROJ > 0`
    /// asks for any run at all.
    #[test]
    fn proj_filters_euclidean_pairs_by_whole_edge_projection() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nLAYER D 4\nR1 { EXT A B < 0.24 PROJ >= 1.001 }\n\
                    R2 { EXT A B < 0.24 OPPOSITE PROJ >= 1.001 }\nR3 { EXT A B < 0.24 PROJ >= 2.5 }\nR4 { EXT A B < 0.24 }\n\
                    R5 { EXT C D < 0.24 PROJ >= 1.0 }\nR6 { EXT A B < 0.24 ABUT < 90 OPPOSITE PROJ >= 1.001 }\n\
                    R7 { EXT C D < 0.24 PROJ > 0 }\nR8 { EXT C D < 0.24 ABUT < 90 SINGULAR }\n\
                    R9 { EXT C D < 0.24 NOT PROJ }\nR10 { EXT C D < 0.24 }\nR11 { EXT A B < 0.24 NOT PROJ }\n";
        let at = |run: i32| {
            let shapes = vec![
                ((1, 0), vec![(0, 0), (2000, 0), (0, 2000)]),
                ((2, 0), rect(2000, 300, 3750, 3100)),
                ((3, 0), rect(10000, 0, 11000, 2000)),
                ((4, 0), rect(11200, 2000 - run, 12000, 5000 - run)),
            ];
            go(deck, &shapes).into_iter().map(|g| (g.1, g.2)).collect::<Vec<_>>()
        };
        // R6: ABUT < 90 with OPPOSITE runs on the angled layer too (it was refused), and agrees with R2
        let run = at(900);
        assert_eq!(run[..8], [(None, 1), (None, 0), (None, 0), (None, 2), (None, 0), (None, 0), (None, 1), (None, 1)]);
        // NOT PROJ is the complement over the same pairs: PROJ > 0 and NOT PROJ split the plain count, here and at
        // the corner. On the triangle both pairs project (one by 1980, one by 212), so NOT PROJ keeps neither
        assert_eq!((&run[8], &run[10]), (&(None, 0), &(None, 0)));
        assert_eq!(run[6].1 + run[8].1, run[9].1);
        assert_eq!(at(1100)[4], (None, 1));
        // PROJ > 0 is a projection of one unit at least: boxes meeting only corner to corner (223.6 apart, run -100)
        // have none, so the pair the corner reading finds goes (KLayout: 2 pairs plain, 0 with a minimum of 1)
        let corner = at(-100);
        assert_eq!((&corner[6], corner[7].1 > 0), (&(None, 0), true));
        // at the corner both of KLayout's 2 pairs project by nothing: NOT PROJ keeps both (the plain rule, R10, runs
        // on the orthogonal measurement and reports the corner as one marker, so it is no count to split here)
        assert_eq!((&corner[8], corner[9].1), (&(None, 2), 1));
    }

    /// Rule: wide-metal spacing ("space of Metal(n) lines at least one of which is wider than 0.39 um, over a
    /// parallel run of more than 1.0 um, is 0.24 um") is measured in microns, whatever the layout's database unit.
    /// Two 1.25 um wide bars, 2.2 um tall, 0.23 um apart on a 0.005 um grid (200 steps per micron); one bar is
    /// drawn twice, on top of itself, as layouts often do. The pair is reported; 0.25 um apart it is not; and the
    /// same numbers read as nanometres (bars 0.25 um wide, too narrow to be wide) report nothing.
    #[test]
    fn wide_spacing_is_in_microns_on_a_coarse_grid_and_a_twin_hides_nothing() {
        let deck = "LAYER m 1\nwide = SIZE m BY 0.195 UNDEROVER\nR { EXT m wide < 0.24 OPPOSITE PROJ >= 1.001 }\n";
        let at = |gap: i32, per_um: f64| {
            let (st, _, _) = {
                let dir = std::env::temp_dir().join(format!("deck-eval-wide-{}-{gap}-{}", std::process::id(), per_um as i64));
                std::fs::create_dir_all(&dir).unwrap();
                std::fs::write(dir.join("d.cal"), deck).unwrap();
                crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap()
            };
            let left = rect(0, 0, 250, 440);
            let right = rect(250 + gap, 0, 500 + gap, 440);
            let mut drawn: Drawn = BTreeMap::new();
            drawn.entry((1, 0)).or_default().extend([left, right.clone(), right]);
            let r = run(&st, &drawn, &Texts::new(), per_um, &[]).0;
            assert!(r[0].not_run.is_none(), "{:?}", r[0].not_run);
            r[0].markers.len()
        };
        assert!(at(46, 200.0) > 0, "0.23 um apart, both bars 1.25 um wide");
        assert_eq!(at(50, 200.0), 0, "0.25 um apart");
        assert_eq!(at(46, 1000.0), 0, "the same numbers in nanometres: no wide bar");
    }

    /// `go` with text labels: (layer, texttype, x, y, string).
    fn go_text(deck: &str, shapes: &[Shape], labels: &[(i16, i16, i32, i32, &str)]) -> Vec<(String, Option<String>, usize)> {
        static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let k = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("deck-eval-t-{}-{k}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        let mut drawn: Drawn = BTreeMap::new();
        for (k, p) in shapes {
            drawn.entry(*k).or_default().push(p.clone());
        }
        let mut texts = Texts::new();
        for (l, t, x, y, s) in labels {
            texts.entry((*l, *t)).or_default().push((*x, *y, s.to_string()));
        }
        run(&st, &drawn, &texts, 1000.0, &[]).0.into_iter().map(|r| (r.name, r.not_run, r.markers.len())).collect()
    }

    /// Rule (interpretation; the decks wrap REGION outputs in selections such as `NOT INSIDE NODRC`): with REGION
    /// a spacing, width or enclosure check yields the area between each measured pair. Facing edges over the same
    /// run give the rectangle between them, settled under every reading and usable as any layer. Where one edge
    /// goes on past the other, a Euclidean reading may take in its end, so the region is only bounded: a
    /// selection runs when every reading gives the same answer (an absent layer, or a layer meeting the part
    /// every reading holds) and is NOT RUN otherwise. A SINGULAR corner point-touch has no settled region.
    #[test]
    fn region_outputs() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER N 3\n\
                    R1 { EXT A < 0.1 ABUT < 90 SINGULAR REGION }\n\
                    R2 { (EXT A < 0.1 ABUT < 90 SINGULAR REGION) INTERACT B }\n\
                    R3 { (EXT A < 0.1 ABUT < 90 SINGULAR REGION) NOT INSIDE N }\n\
                    R4 { (EXT A < 0.1 ABUT < 90 SINGULAR REGION) NOT INTERACT B }\n\
                    R5 { INT A < 0.1 ABUT < 90 SINGULAR REGION }\n";
        // equal facing edges 50 apart (x 0..1000); B covers part of the gap
        let eq = vec![((1, 0), rect(0, 0, 1000, 500)), ((1, 0), rect(0, 550, 1000, 1000)), ((2, 0), rect(400, 510, 450, 540))];
        let r = go(deck, &eq);
        assert_eq!(r[0], ("R1".into(), None, 1), "{r:?}");
        assert_eq!(r[1], ("R2".into(), None, 1), "{r:?}");
        assert_eq!(r[2], ("R3".into(), None, 1), "an absent N decides NOT INSIDE under every reading: {r:?}");
        assert_eq!(r[3], ("R4".into(), None, 0), "{r:?}");
        assert_eq!(r[4], ("R5".into(), None, 0), "no width below 0.1: {r:?}");
        // the upper shape goes on 200 past the lower one; B sits in the gap only past the shared run
        let uneq = vec![((1, 0), rect(0, 0, 1000, 500)), ((1, 0), rect(0, 550, 1200, 1000)), ((2, 0), rect(1050, 510, 1100, 540))];
        let r = go(deck, &uneq);
        assert_eq!(r[0], ("R1".into(), None, 1), "{r:?}");
        assert!(r[1].1.as_deref().is_some_and(|w| w.contains("not settled")), "B meets only the unsettled end: {r:?}");
        assert_eq!(r[2], ("R3".into(), None, 1), "{r:?}");
        // B over the shared run settles INTERACT whatever the ends
        let uneq_mid = vec![((1, 0), rect(0, 0, 1000, 500)), ((1, 0), rect(0, 550, 1200, 1000)), ((2, 0), rect(400, 510, 450, 540))];
        let r = go(deck, &uneq_mid);
        assert_eq!((r[1].1.clone(), r[1].2, r[3].1.clone(), r[3].2), (None, 1, None, 0), "{r:?}");
        // a corner point-touch with SINGULAR: no settled region
        let touch = vec![((1, 0), rect(0, 0, 500, 500)), ((1, 0), rect(500, 500, 1000, 1000))];
        let r = go(deck, &touch);
        assert!(r[0].1.as_deref().is_some_and(|w| w.contains("corner point-touch")), "{r:?}");
    }

    /// Rule (interpretation; the decks write `EXT A B < d ABUT < 90 SINGULAR` for spacings that must not touch,
    /// and a public port's fixtures named for coincident edges expect a result): ABUT < 90 takes in abutting
    /// edges, which meet at an angle of 0: two layers touching along an edge for EXT, a shape on the boundary of
    /// the one around it for ENC (no enclosure). Shapes that only overlap abut nowhere. With REGION such a pair
    /// has no area and no settled output.
    #[test]
    fn abut_takes_in_touching_edges() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { EXT A B < 0.1 ABUT < 90 SINGULAR }\nR2 { ENC A B < 0.1 ABUT < 90 SINGULAR }\n\
                    R3 { EXT A B < 0.1 ABUT < 90 SINGULAR REGION }\n";
        // A [0,1000]^2; B abuts it on the right; and B2 around A2 touching its left side
        let shapes = vec![
            ((1, 0), rect(0, 0, 1000, 1000)),
            ((2, 0), rect(1000, 0, 2000, 1000)),
            ((1, 0), rect(5000, 200, 5500, 800)),
            ((2, 0), rect(5000, 0, 6000, 1000)),
        ];
        let r = go(deck, &shapes);
        assert_eq!(r[0], ("R1".into(), None, 1), "{r:?}");
        assert!(r[1].1.is_none() && r[1].2 >= 1, "A2 on B2's left side: no enclosure there: {r:?}");
        assert!(r[2].1.as_deref().is_some_and(|w| w.contains("abutting")), "{r:?}");
        // overlapping, not abutting: nothing at distance 0
        let over = vec![((1, 0), rect(0, 0, 1000, 1000)), ((2, 0), rect(500, 0, 2000, 1000))];
        let r = go(deck, &over);
        assert_eq!(r[0], ("R1".into(), None, 0), "{r:?}");
    }

    /// Rule (interpretation; the decks use `... NOT INSIDE EDGE NODRC` as a waiver of edge results): INSIDE EDGE
    /// keeps the parts of A's edges with B on both sides, OUTSIDE EDGE those with B on neither side; a part on
    /// B's boundary is neither; NOT keeps the rest of A's edges. A has edges 0..1000 at y = 0 and y = 400; B
    /// covers x 300..600 across y = 400 and ends on y = 0 from above.
    #[test]
    fn inside_and_outside_edge() {
        let deck = "LAYER A 1\nLAYER B 2\nE = LENGTH A > 0.5\nR1 { E INSIDE EDGE B }\nR2 { E NOT INSIDE EDGE B }\n\
                    R3 { E OUTSIDE EDGE B }\nR4 { E NOT OUTSIDE EDGE B }\nR5 { LENGTH (E INSIDE EDGE B) == 0.3 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 1000, 400)), ((2, 0), rect(300, 0, 600, 700))];
        let r = go(deck, &shapes);
        let c: Vec<usize> = r.iter().map(|x| { assert!(x.1.is_none(), "{r:?}"); x.2 }).collect();
        // inside: the top edge over 300..600 (B on both sides); the bottom edge has B above only
        // not inside: top 0..300 and 600..1000, bottom whole; outside: top two runs, bottom 0..300 and 600..1000
        assert_eq!(c, [1, 3, 4, 2, 1], "{r:?}");
    }

    /// Rule (interpretation): for EXT and INT, SINGULAR adds the corner point-touches and ABUT < 90 the abutting
    /// edges, each on its own: without SINGULAR a corner touch gives nothing, without ABUT < 90 two layers
    /// touching along an edge give nothing; the measured pairs are the same either way. ENC needs ABUT < 90.
    #[test]
    fn singular_and_abut_each_optional() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { EXT A B < 0.1 }\nR2 { EXT A B < 0.1 SINGULAR }\nR3 { EXT A B < 0.1 ABUT < 90 }\n\
                    R4 { EXT A B < 0.1 ABUT < 90 SINGULAR }\nR5 { ENC A B < 0.1 ABUT < 90 }\n";
        // A1 meets B1 at a corner; A2 abuts B2 along an edge; A3 is 50 from B3
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(100, 100, 200, 200)),
            ((1, 0), rect(1000, 0, 1100, 100)),
            ((2, 0), rect(1100, 0, 1200, 100)),
            ((1, 0), rect(2000, 0, 2100, 100)),
            ((2, 0), rect(2150, 0, 2250, 100)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        // ENC: none has a B around it
        assert_eq!(c, [Some(1), Some(2), Some(2), Some(3), Some(0)], "{r:?}");
    }

    /// Rule: a measurement pairs edges of its operands, so an edge-layer operand with no edges (ANGLE == 45 of
    /// a Manhattan layout, as the decks use for diagonal spacing) gives no result; one holding edges is not run.
    #[test]
    fn measuring_an_empty_edge_layer() {
        let deck = "LAYER A 1\nX = ANGLE A == 45\nY = ANGLE A == 0\nR1 { EXT X A < 0.1 REGION }\nR2 { INT X < 0.1 }\nR3 { EXT Y < 0.1 }\nR4 { (EXT X A < 0.1 REGION) NOT INSIDE A }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((1, 0), rect(150, 0, 250, 100))];
        let r = go(deck, &shapes);
        assert_eq!((&r[0], &r[1]), (&("R1".into(), None, 0), &("R2".into(), None, 0)), "{r:?}");
        // an edge layer holding edges is measured from its edges' sides (since the edge-layer reading): the 50 gap
        // lies between vertical edges, which Y (the horizontal ones) does not hold
        assert_eq!(r[2], ("R3".into(), None, 0), "{r:?}");
        // the REGION output is a layer: selections take it
        assert_eq!(r[3], ("R4".into(), None, 0), "{r:?}");
    }

    /// Rule: an angled shape in the layout reaches the evaluator as drawn, so a rule reading its layer is not run,
    /// never run on the shape's bounding box.
    #[test]
    fn angled_shapes_are_kept_as_drawn() {
        use crate::layout::gds::Element;
        let pts = vec![(0, 0), (100, 100), (100, 200), (0, 100), (0, 0)];
        let d = drawn_of(&[Element::Boundary { layer: 1, datatype: 0, pts: pts.clone() }]);
        assert_eq!(d.get(&(1, 0)).map(|v| v[0].clone()), Some(pts), "{d:?}");
        let dir = std::env::temp_dir().join(format!("deck-eval-angled-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), "LAYER A 1\nR { A INTERACT A SINGULAR ONLY }\n").unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        let r = run(&st, &d, &Texts::new(), 1000.0, &[]).0;
        assert!(r[0].not_run.as_deref().is_some_and(|w| w.contains("angled")), "{:?}", r[0].not_run);
    }

    /// Rule (interpretation): OPPOSITE keeps only pairs whose edges project onto each other, measured square
    /// across: a corner-to-corner pair is not one; with REGION a projecting pair's region is the rectangle over
    /// the shared run, exact even where one edge goes on past it. A1 and B1 face each other 50 apart over half
    /// their length (B1 shifted); A2 and B2 are diagonal, 30 apart at the corners.
    #[test]
    fn opposite_keeps_projecting_pairs() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { EXT A B < 0.1 ABUT < 90 OPPOSITE }\nR2 { EXT A B < 0.1 ABUT < 90 }\n\
                    R3 { AREA (EXT A B < 0.1 ABUT < 90 OPPOSITE REGION) < 0.0026 }\nR4 { ENC A B < 0.1 ABUT < 90 OPPOSITE }\n\
                    R5 { AREA (EXT A B < 0.1 ABUT < 90 OPPOSITE REGION) < 0.0024 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(150, 50, 250, 150)),
            ((1, 0), rect(1000, 0, 1100, 100)),
            ((2, 0), rect(1120, 120, 1220, 220)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        // R1: A1-B1 only; R2 adds the A2-B2 corner pair; R3/R5: the region is the 50 x 50 rectangle between A1
        // and B1 (area 0.0025), not widened past the shared run; R4 runs
        // and finds none: neither A has a B around it
        assert_eq!(c, [Some(1), Some(2), Some(1), Some(0), Some(0)], "{r:?}");
    }

    /// Rule (interpretation): HOLES without a constraint gives every hole of L filled; INNER, the innermost holes,
    /// is the same on holes without an island of L (both readings, no island of L and no hole of L inside, keep
    /// them); a hole holding an island is not run. A ring with a 100 x 100 hole; a ring holding an island.
    #[test]
    fn holes_unconstrained_and_inner() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { HOLES A }\nR2 { HOLES A INNER }\nR3 { AREA (HOLES A INNER) < 0.0101 }\nR4 { HOLES B INNER }\n";
        // a ring of four bars, 50 wide, around a hole s - 100 across
        let ring = |x: i32, s: i32| {
            vec![rect(x, 0, x + s, 50), rect(x, s - 50, x + s, s), rect(x, 0, x + 50, s), rect(x + s - 50, 0, x + s, s)]
        };
        let mut shapes: Vec<Shape> = ring(0, 200).into_iter().map(|p| ((1, 0), p)).collect();
        shapes.extend(ring(1000, 400).into_iter().map(|p| ((2, 0), p)));
        shapes.push(((2, 0), rect(1150, 150, 1250, 250)));
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), Some(1), None], "{r:?}");
    }

    /// Rule (interpretation; the decks use TOUCH for butted taps and active pieces): TOUCH keeps the polygons of A
    /// sharing part of an edge with B from outside, `== n` those touching n polygons of B; NOT TOUCH the rest. A
    /// polygon inside B (overlap, no shared outside edge) does not touch under any reading; one both overlapping
    /// and touching, or meeting B at a corner point only, is not settled and the layout is not run.
    #[test]
    fn touch_and_touch_counts() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nR1 { A TOUCH B }\nR2 { A NOT TOUCH B }\nR3 { A TOUCH B == 2 }\nR4 { TOUCH A B }\nR5 { C TOUCH B }\n";
        let shapes = vec![
            // a1 butts one B on its right; a2 butts B on both sides; a3 lies inside a B; a4 is apart
            ((1, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(100, 0, 200, 100)),
            ((1, 0), rect(1000, 0, 1100, 100)),
            ((2, 0), rect(900, 0, 1000, 100)),
            ((2, 0), rect(1100, 0, 1200, 100)),
            ((2, 0), rect(2000, 0, 2300, 300)),
            ((1, 0), rect(2100, 100, 2200, 200)),
            ((1, 0), rect(3000, 0, 3100, 100)),
            // C meets B at a corner point only
            ((3, 0), rect(200, 100, 300, 200)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(2), Some(2), Some(1), Some(2), None], "{r:?}");
    }

    /// Rule (interpretation; the decks write only `ANGLED < 1`): on orthogonal shapes every measured pair has no
    /// angled edge, so `ANGLED < 1` keeps every pair; any other ANGLED constraint is not run.
    #[test]
    fn angled_below_one_on_orthogonal_shapes() {
        let deck = "LAYER A 1\nR1 { INT A < 0.06 ABUT < 90 SINGULAR ANGLED < 1 }\nR2 { INT A < 0.06 ABUT < 90 SINGULAR ANGLED > 0 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 50, 500))];
        let r = go(deck, &shapes);
        assert_eq!(r[0], ("R1".into(), None, 1), "{r:?}");
        assert!(r[1].1.is_some(), "{r:?}");
    }

    /// Rule (interpretation): ENCLOSE RECTANGLE A w l keeps the polygons holding a w x l rectangle, either way
    /// round; NOT the rest. A 100 x 300 bar holds 100 x 300 and 300 x 100 read either way; a 100 x 100 square
    /// cannot hold a 100 x 300 one at any angle; an L whose arms are 100 x 250 cannot hold 100 x 300
    /// orthogonally but its bounding-box diagonal could take one rotated, so without ORTHOGONAL ONLY it is not
    /// run.
    #[test]
    fn enclose_rectangle() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { ENCLOSE RECTANGLE A 0.1 0.3 }\nR2 { ENCLOSE RECTANGLE A 0.3 0.1 }\n\
                    R3 { NOT ENCLOSE RECTANGLE A 0.1 0.3 }\nR4 { ENCLOSE RECTANGLE B 0.1 0.3 }\nR5 { ENCLOSE RECTANGLE B 0.1 0.3 ORTHOGONAL ONLY }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 300)),
            ((1, 0), rect(1000, 0, 1100, 100)),
            ((2, 0), rect(0, 0, 100, 250)),
            ((2, 0), rect(0, 0, 250, 100)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), Some(1), None, Some(0)], "{r:?}");
    }

    /// Rule (interpretation): EXPAND EDGE makes each edge a rectangle reaching INSIDE BY into the shape it bounds
    /// and OUTSIDE BY out of it, EXTEND BY longer at both ends. The right side of a 100 x 100 square, OUTSIDE BY
    /// 0.02: 20 x 100 (area 0.002); INSIDE BY 0.02 OUTSIDE BY 0.01: 30 x 100; EXTEND BY 0.01 adds 10 at each end.
    #[test]
    fn expand_edge() {
        let deck = "LAYER A 1\nLAYER B 2\nE = A COIN EDGE B\n\
                    R1 { AREA (EXPAND EDGE E OUTSIDE BY 0.02) < 0.00201 }\nR2 { AREA (EXPAND EDGE E OUTSIDE BY 0.02) < 0.002 }\n\
                    R3 { AREA (EXPAND EDGE E INSIDE BY 0.02 OUTSIDE BY 0.01) < 0.00301 }\nR4 { AREA (EXPAND EDGE E INSIDE BY 0.02 OUTSIDE BY 0.01) < 0.003 }\n\
                    R5 { AREA (EXPAND EDGE E OUTSIDE BY 0.02 EXTEND BY 0.01) < 0.00241 }\nR6 { AREA (EXPAND EDGE E OUTSIDE BY 0.02 EXTEND BY 0.01) < 0.0024 }\n\
                    R7 { (EXPAND EDGE E OUTSIDE BY 0.02) AND A }\n";
        // B marks the right side x = 100 of A
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(100, 0, 300, 100))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        // R7: the outside rectangle lies outside A
        assert_eq!(c, [Some(1), Some(0), Some(1), Some(0), Some(1), Some(0), Some(0)], "{r:?}");
    }

    /// Rule (interpretation, as COIN EDGE reads coincidence): TOUCH EDGE keeps the whole edges of A that coincide
    /// with an edge of B over a run of positive length; NOT TOUCH EDGE the rest. A butts B along its right side
    /// over half its height: the right edge (100 long) is kept whole; A's top edge ends on B's side, a point
    /// contact, and is not kept; C meets B at a corner only.
    #[test]
    fn touch_edge() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nR1 { A TOUCH EDGE B }\nR2 { LENGTH (A TOUCH EDGE B) == 0.1 }\nR3 { A NOT TOUCH EDGE B }\nR4 { C TOUCH EDGE B }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(100, 50, 200, 150)),
            ((3, 0), rect(200, 150, 300, 250)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), Some(3), Some(0)], "{r:?}");
    }

    /// Rule (interpretation, read as INSIDE is): ENCLOSE keeps the polygons of A wholly covering some polygon of
    /// B (a shared boundary allowed), `== n` those covering n of them; NOT ENCLOSE the rest. a1 holds two B, a2
    /// one B that pokes out, a3 none.
    #[test]
    fn enclose() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { A ENCLOSE B }\nR2 { A NOT ENCLOSE B }\nR3 { A ENCLOSE B == 2 }\nR4 { A ENCLOSE B == 1 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 500, 200)),
            ((2, 0), rect(0, 50, 100, 150)),
            ((2, 0), rect(300, 50, 400, 150)),
            ((1, 0), rect(1000, 0, 1500, 200)),
            ((2, 0), rect(1400, 50, 1600, 150)),
            ((1, 0), rect(2000, 0, 2500, 200)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(2), Some(1), Some(0)], "{r:?}");
    }

    /// Rule (interpretation): ENC with ABUT < 90 and no SINGULAR measures as with SINGULAR, leaving out only
    /// the corner point-touches (a point stitch). A1 inside B1 by 50 on all sides but 20 on the right: one
    /// result either way.
    #[test]
    fn enc_without_singular() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { ENC A B < 0.03 ABUT < 90 }\nR2 { ENC A B < 0.03 ABUT < 90 SINGULAR }\n";
        let shapes = vec![((1, 0), rect(50, 50, 180, 150)), ((2, 0), rect(0, 0, 200, 200))];
        let r = go(deck, &shapes);
        assert_eq!((&r[0].1, r[0].2), (&None, 1), "{r:?}");
        assert_eq!((&r[1].1, r[1].2), (&None, 1), "{r:?}");
    }

    /// Rule (interpretation): EXTENT DRAWN gives the bounding box of the drawn shapes, ORIGINAL of every layer,
    /// a list of the layers named, IGNORE leaving some out. ORIGINAL runs when shapes on layers the deck never
    /// declares do not widen the box.
    #[test]
    fn extent_drawn() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { AREA (EXTENT DRAWN ORIGINAL) < 0.0901 }\nR2 { AREA (EXTENT DRAWN ORIGINAL) < 0.09 }\n\
                    R3 { AREA (EXTENT DRAWN ORIGINAL IGNORE B) < 0.0101 }\nR4 { AREA (EXTENT DRAWN A) < 0.0101 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(200, 200, 300, 300)), ((9, 0), rect(50, 50, 60, 60))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(0), Some(1), Some(1)], "{r:?}");
        // a shape on an undeclared layer outside the box: ORIGINAL not run
        let wide = vec![((1, 0), rect(0, 0, 100, 100)), ((9, 0), rect(500, 500, 600, 600))];
        assert!(go(deck, &wide)[0].1.as_deref().is_some_and(|w| w.contains("undeclared")));
    }

    /// Rule (interpretation): WITH EDGE keeps the polygons of A having edges of E on their boundary, `== n`
    /// counting those edges; NOT WITH EDGE the rest. E = the vertical sides of A (LENGTH-selected): a1 has two,
    /// a2 (wider than tall, its vertical sides short) none.
    #[test]
    fn with_edge() {
        let deck = "LAYER A 1\nE = LENGTH A > 0.15\nV = ANGLE E == 90\nR1 { A WITH EDGE V }\nR2 { A WITH EDGE V == 2 }\nR3 { A NOT WITH EDGE V }\nR4 { A WITH EDGE V == 1 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 200)), ((1, 0), rect(1000, 0, 1200, 100))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), Some(1), Some(0)], "{r:?}");
    }

    /// One rule body over shapes of layers A (1) and B (2): the number of results, or why it did not run.
    fn one(body: &str, a: &[Vec<(i32, i32)>], b: &[Vec<(i32, i32)>]) -> Result<usize, String> {
        let shapes: Vec<Shape> = a.iter().map(|p| ((1, 0), p.clone())).chain(b.iter().map(|p| ((2, 0), p.clone()))).collect();
        let deck = format!("PRECISION 10000\nLAYER A 1\nLAYER B 2\nLAYER 3X 1\nR {{ {body} }}\n");
        let (_, why, n) = go(&deck, &shapes).pop().expect("one rule");
        why.map_or(Ok(n), Err)
    }

    /// CUT: some area in common and some outside; a shape inside, apart or abutting is not cut.
    #[test]
    fn cut_is_partly_inside() {
        let b = [rect(0, 0, 100, 100)];
        let a = [rect(10, 10, 20, 20), rect(90, 40, 120, 50), rect(200, 0, 210, 10), rect(-10, 0, 0, 10)];
        assert_eq!(one("A CUT B", &a, &b), Ok(1));
        assert_eq!(one("CUT A B", &a, &b), Ok(1));
        assert_eq!(one("A NOT CUT B", &a, &b), Ok(3));
    }

    /// The layer or the operation may be written first; NOT LENGTH and NOT AREA keep the rest.
    #[test]
    fn layer_first_length_angle_area() {
        let a = [rect(0, 0, 100, 40), rect(200, 0, 210, 10)];
        assert_eq!(one("A LENGTH == 0.04", &a, &[]), Ok(2));
        assert_eq!(one("A NOT LENGTH <= 0.04", &a, &[]), Ok(2));
        assert_eq!(one("NOT LENGTH A == 0.04", &a, &[]), Ok(6));
        assert_eq!(one("A ANGLE == 90", &a, &[]), Ok(4));
        assert_eq!(one("NOT AREA A <= 0.0001", &a, &[]), Ok(1));
        assert_eq!(one("COIN OUTSIDE EDGE A B", &a, &[rect(100, 0, 120, 40)]), Ok(1));
        assert_eq!(one("A NOT COIN IN EDGE B", &a[..1], &a[..1]), Ok(0));
    }

    /// Counts: `!= n` is the rest of `== n`. A polygon holding none is selected under one reading and not under
    /// another, so with one present the rule does not run.
    #[test]
    fn counts_not_equal_and_negated() {
        let a = [rect(0, 0, 100, 100), rect(200, 0, 300, 100)];
        let b = [rect(10, 10, 20, 20), rect(210, 10, 220, 20), rect(240, 10, 250, 20)];
        assert_eq!(one("A ENCLOSE B != 1", &a, &b), Ok(1));
        assert_eq!(one("A NOT INTERACT B >= 2", &a, &b), Ok(1));
        assert_eq!(one("A NOT ENCLOSE B == 1", &a, &b), Ok(1));
        assert!(one("A ENCLOSE B != 1", &[a[0].clone(), rect(500, 0, 600, 10)], &b).unwrap_err().contains("not settled"));
        assert_eq!(one("A NOT INTERACT B >= 2", &[a[0].clone(), rect(500, 0, 600, 10)], &b), Ok(2));
    }

    /// INTERACT with a count and SINGULAR ALSO: a corner in common counts too.
    #[test]
    fn count_with_corner_contacts() {
        let b = [rect(100, 100, 120, 120), rect(100, 0, 120, 20)];
        assert_eq!(one("A INTERACT B == 2 SINGULAR ALSO", &[rect(0, 0, 100, 100)], &b), Ok(1));
        assert_eq!(one("A INTERACT B == 2", &[rect(0, 0, 100, 100)], &b), Ok(0));
        assert_eq!(one("A NOT INTERACT B == 2 SINGULAR ALSO", &[rect(0, 0, 100, 100)], &b), Ok(0));
    }

    /// A width range keeps the parts between the two limits.
    #[test]
    fn width_between_two_limits() {
        let a = [rect(0, 0, 30, 500), rect(100, 0, 150, 500), rect(300, 0, 380, 500)];
        assert_eq!(one("A WITH WIDTH >= 0.05 < 0.08", &a, &[]), Ok(1));
        assert_eq!(one("A WITH WIDTH >= 0.03 <= 0.05", &a, &[]), Ok(2));
        assert_eq!(one("A NOT WITH WIDTH <= 0.03", &a, &[]), Ok(2));
    }

    /// WITH NEIGHBOR counts the others whose middles lie within the distance, a polygon never itself.
    #[test]
    fn neighbours_by_their_middles() {
        let a = [rect(0, 0, 32, 32), rect(70, 0, 102, 32), rect(140, 0, 172, 32), rect(400, 0, 432, 32)];
        assert_eq!(one("WITH NEIGHBOR A >= 1 SPACE < 0.071 CENTERS", &a, &[]), Ok(3));
        assert_eq!(one("WITH NEIGHBOR A > 1 SPACE < 0.071 CENTERS", &a, &[]), Ok(1));
        assert_eq!(one("WITH NEIGHBOR A >= 1 SPACE < 0.07 CENTERS", &a, &[]), Ok(0));
        assert_eq!(one("WITH NEIGHBOR A >= 1 SPACE <= 0.07 CENTERS", &a, &[]), Ok(3));
        assert_eq!(one("WITH NEIGHBOR A B >= 1 SPACE < 0.1 CENTERS", &a, &[rect(400, 60, 432, 92)]), Ok(1));
        // diagonal: 50 and 50 across is 70.7 apart
        assert_eq!(one("WITH NEIGHBOR A >= 1 SPACE < 0.071 CENTERS", &[rect(0, 0, 32, 32), rect(50, 50, 82, 82)], &[]), Ok(2));
        assert!(one("WITH NEIGHBOR A B >= 1 SPACE < 0.1 CENTERS", &a, &a[..1]).is_err());
        assert!(one("WITH NEIGHBOR A >= 1 SPACE < 0.1", &a, &[]).is_err(), "between sides: not read");
    }

    /// ENDPOINT: an edge meeting the end of another; an end on the middle of an edge is not settled.
    #[test]
    fn touch_edge_at_an_end() {
        // two squares meeting in one corner: two edges of each end there
        let (a, b) = ([rect(0, 0, 10, 10)], [rect(10, 10, 20, 20)]);
        assert_eq!(one("A TOUCH EDGE B ENDPOINT ONLY", &a, &b), Ok(2));
        assert_eq!(one("A NOT TOUCH EDGE B ENDPOINT ALSO", &a, &b), Ok(2));
        assert_eq!(one("A TOUCH EDGE B ENDPOINT ONLY", &a, &[]), Ok(0));
        assert_eq!(one("A NOT TOUCH EDGE B ENDPOINT ALSO", &a, &[]), Ok(4));
        assert!(one("A TOUCH EDGE B ENDPOINT ONLY", &a, &[rect(10, -5, 20, 5)]).is_err());
    }

    /// EXPAND EDGE BY grows each edge to both sides; a count may have two limits; the option may come first.
    #[test]
    fn expand_both_ways_and_count_ranges() {
        let a = [rect(0, 0, 100, 40)];
        assert_eq!(one("AREA (EXPAND EDGE (A LENGTH == 0.04) BY 0.005) == 0.0004", &a, &[]), Ok(2));
        assert_eq!(one("A AND (EXPAND EDGE (A LENGTH == 0.04) BY 0.005)", &a, &[]), Ok(2));
        let b = [rect(10, 10, 20, 20), rect(30, 10, 40, 20), rect(50, 10, 60, 20)];
        assert_eq!(one("A INTERACT B >= 2 <= 3", &a, &b), Ok(1));
        assert_eq!(one("A INTERACT B > 1 < 3", &a, &b), Ok(0));
        assert_eq!(one("A INTERACT SINGULAR ALSO B", &a, &[rect(100, 40, 120, 60)]), Ok(1));
    }

    /// CENTERLINE: a strip of that width in the middle between the two edges.
    #[test]
    fn centre_strip_between_facing_edges() {
        let a = [rect(0, 0, 30, 500), rect(100, 0, 140, 500)];
        assert_eq!(one("AREA (INT A == 0.03 OPPOSITE REGION CENTERLINE 0.002) == 0.001", &a, &[]), Ok(1));
        assert_eq!(one("(INT A == 0.03 OPPOSITE REGION CENTERLINE 0.002) AND B", &a, &[rect(14, 0, 16, 10)]), Ok(1));
        assert_eq!(one("(INT A == 0.03 OPPOSITE REGION CENTERLINE 0.002) AND B", &a, &[rect(0, 0, 14, 10)]), Ok(0));
        assert!(one("INT A == 0.03 OPPOSITE REGION CENTERLINE 0.003", &a, &[]).is_err());
    }

    /// WITH TEXT whose pattern is missing is refused, not a crash.
    #[test]
    fn with_text_without_a_pattern() {
        assert!(one("WITH TEXT A B", &[rect(0, 0, 10, 10)], &[]).is_err());
        assert!(one("A WITH TEXT b", &[rect(0, 0, 10, 10)], &[]).is_err());
    }

    /// Corners only: EXT the inner corners (open to the outside), INT the outer ones; the two edge ends in brackets,
    /// the square between them with REGION EXTENTS.
    #[test]
    fn corners_by_intersecting_only() {
        let l = [vec![(0, 0), (100, 0), (100, 20), (20, 20), (20, 60), (0, 60)]];
        assert_eq!(one("EXT A < 0.005 ABUT == 90 INTERSECTING ONLY", &l, &[]), Ok(1));
        assert_eq!(one("INT A < 0.005 ABUT == 90 INTERSECTING ONLY", &l, &[]), Ok(5));
        assert_eq!(one("EXT [A] <= 0.005 ABUT == 90 INTERSECTING ONLY", &l, &[]), Ok(2));
        assert_eq!(one("AREA (EXT A <= 0.005 ABUT == 90 INTERSECTING ONLY REGION EXTENTS) == 0.000025", &l, &[]), Ok(1));
        // the square lies outside the L at its inner corner, inside at an outer one
        assert_eq!(one("(EXT A <= 0.005 ABUT == 90 INTERSECTING ONLY REGION EXTENTS) AND A", &l, &[]), Ok(0));
        assert_eq!(one("(INT A <= 0.005 ABUT == 90 INTERSECTING ONLY REGION EXTENTS) NOT A", &l, &[]), Ok(0));
        // REGION alone (interpretation): what the two ends span, a triangle, half the square
        assert_eq!(one("AREA (EXT A <= 0.004 ABUT == 90 INTERSECTING ONLY REGION) == 0.000008", &l, &[]), Ok(1));
        assert_eq!(one("AREA (EXT A <= 0.004 INTERSECTING ONLY ABUT == 90 REGION) == 0.000008", &l, &[]), Ok(1));
        assert_eq!(one("(EXT A <= 0.005 ABUT == 90 INTERSECTING ONLY REGION) AND A", &l, &[]), Ok(0));
    }

    /// ENC with INSIDE ALSO, SYMMETRIC: what is found without them stands; a shape partly outside with no pair found is
    /// not settled.
    #[test]
    fn enclosure_options_that_change_nothing() {
        let b = [rect(0, 0, 100, 100)];
        for (a, want) in [(rect(30, 30, 60, 60), 0), (rect(5, 30, 60, 60), 1), (rect(300, 0, 320, 20), 0)] {
            assert_eq!(one("A ENC B < 0.02 ABUT < 90 SINGULAR INSIDE ALSO", &[a], &b).map(|n| n.min(1)), Ok(want));
        }
        assert_ne!(one("A ENC B < 0.02 ABUT < 90 SINGULAR INSIDE ALSO", &[rect(50, 50, 200, 60)], &b), Ok(0));
        assert_eq!(one("EXT A B < 0.02 ABUT < 90 OPPOSITE SYMMETRIC", &[rect(110, 0, 120, 50)], &b), Ok(1));
        assert_eq!(one("(A LENGTH == 0.05) ENC B < 0.02 ABUT < 90 OPPOSITE SYMMETRIC", &[rect(10, 30, 60, 60)], &b), one("(A LENGTH == 0.05) ENC B < 0.02 ABUT < 90 OPPOSITE", &[rect(10, 30, 60, 60)], &b));
    }

    /// Rule: a layer's bare name in parentheses gives its edges that are NOT measured, so an exact or a maximum value
    /// is written with it; an expression in parentheses is measured as any operand is.
    #[test]
    fn bare_name_in_parentheses_gives_the_edges_not_measured() {
        let wide = |w: i32| [rect(0, 0, w, 100)];
        for (w, want) in [(14, 0), (13, 2), (15, 2)] {
            assert_eq!(one("S = ANGLE A == 90\nINT (S) == 0.014 ABUT < 90 OPPOSITE", &wide(w), &[]), Ok(want), "width {w}");
        }
        assert_eq!(one("INT (A) <= 0.05 ABUT < 90 OPPOSITE", &[rect(0, 0, 40, 40)], &[]), Ok(0));
        assert_eq!(one("INT (A) <= 0.05 ABUT < 90 OPPOSITE", &wide(40), &[]), Ok(2), "the two short sides, 100 apart");
        assert_eq!(one("INT (A AND A) <= 0.05 ABUT < 90 OPPOSITE", &wide(40), &[]), Ok(1), "an expression: the pair");
        // enclosed by exactly 10 on the left and right, 20 above and below
        let b = [rect(0, 0, 120, 140)];
        assert_eq!(one("ENC (A) B <= 0.01 ABUT < 90 OPPOSITE", &[rect(10, 20, 110, 120)], &b), Ok(2));
        assert_eq!(one("(A) ENC B <= 0.02 ABUT < 90 OPPOSITE SYMMETRIC", &[rect(10, 20, 110, 120)], &b), Ok(0));
        assert_eq!(one("ENC [A] B <= 0.01 ABUT < 90 OPPOSITE", &[rect(10, 20, 110, 120)], &b), Ok(2));
        // on the outer edge: distance 0, taken in by ABUT < 90; clear of B: never measured
        assert_eq!(one("ENC (A) B < 0.5 ABUT < 90 OPPOSITE", &[rect(0, 20, 110, 120)], &b), Ok(0));
        assert_eq!(one("ENC (A) B < 0.5 OPPOSITE", &[rect(0, 20, 110, 120)], &b), Ok(1));
        assert_eq!(one("ENC (A) B < 0.5 ABUT < 90 OPPOSITE", &[rect(125, 20, 130, 30)], &b), Ok(4));
        // a neighbour within 20 on one side only, along part of the edge
        assert_eq!(one("EXT (A) B < 0.02 ABUT < 90 OPPOSITE", &[rect(130, 0, 200, 140)], &b), Ok(3));
        assert_eq!(one("EXT (A) B < 0.02 ABUT < 90 OPPOSITE", &[rect(130, 0, 200, 150)], &b), Ok(4));
        // nor may such a name be dropped, leaving the other layer measured alone
        assert_eq!(one("none = ANGLE (A NOT A) == 90\nEXT None B < 0.05 ABUT < 90 OPPOSITE SYMMETRIC", &wide(14), &[rect(0, 0, 10, 100), rect(40, 0, 50, 100)]), Ok(0));
        // the same with names in another letter case
        assert_eq!(one("wide = ANGLE A == 90\nINT (Wide) == 0.014 ABUT < 90 OPPOSITE", &wide(14), &[]), Ok(0));
        assert_eq!(one("wide = ANGLE A == 90\nINT (Wide) == 0.014 ABUT < 90 OPPOSITE", &wide(15), &[]), Ok(2));
        assert_eq!(one("out = ANGLE B == 0\nENC (A) Out < 0.021 ABUT < 90 OPPOSITE", &[rect(10, 20, 110, 119)], &b), Ok(3));
        assert_eq!(one("INT (A) <= 0.03 + 0.02 ABUT < 90 OPPOSITE", &wide(40), &[]), Ok(2));
        assert!(one("INT (A) <= 0.05 ABUT < 90", &wide(40), &[]).is_err());
        // an outer edge layer, nothing marked: the parts of A under the limit
        for (d, want) in [(0.02, 0), (0.021, 1)] {
            assert_eq!(one(&format!("E = ANGLE B == 0\nA ENC E < {d} ABUT < 90 OPPOSITE SYMMETRIC"), &[rect(10, 20, 110, 119)], &b), Ok(want));
        }
    }

    /// Rule: ENC without OPPOSITE measures to the nearest point, so past the end of the outer edge a part of the inner one is
    /// in range as far as the corner is: 20 below it, up to 25, that is 15 more; between grid points, the nearest one.
    #[test]
    fn marked_enclosure_to_the_nearest_point() {
        // an L: its inner corner at (100, 100); A 20 inside its lower arm all round
        let b = [rect(0, 0, 200, 100), rect(0, 100, 100, 200)];
        let a = [rect(20, 20, 180, 80)];
        let len = |rule: &str, l: &str| one(&format!("E = {rule}\nLENGTH E == {l}"), &a, &b);
        assert_eq!(len("ENC [A] B < 0.025", "0.095"), Ok(1), "x 85 to 180 of the upper side");
        assert_eq!(len("ENC [A] B < 0.025 OPPOSITE", "0.08"), Ok(1), "x 100 to 180");
        assert_eq!(len("ENC [A] B <= 0.025", "0.095"), Ok(1), "the same part");
        assert_eq!(len("ENC [A] B < 0.024", "0.093"), Ok(1), "13.27 more: 13");
        assert_eq!(len("ENC [A] B < 0.027", "0.098"), Ok(1), "18.14 more: 18");
        assert_eq!(len("ENC [A] B < 0.021", "0.086"), Ok(1), "6.4 more: 6");
        assert_eq!(len("ENC [A] B < 0.026", "0.097"), Ok(1), "16.61 more: 17");
        assert_eq!(len("ENC (A) B < 0.025", "0.065"), Ok(1), "the rest of it");
        assert_eq!(one("ENC (A) B < 0.025", &a, &b), Ok(1));
        assert_eq!(one("S = LENGTH A == 0.16\nENC (S) B < 0.025 ABUT < 90", &a, &b), Ok(1), "of an edge layer");
        // no shared run: the upper side ends 10 short of the corner, and 20 below it
        assert_eq!(one("E = ENC [A] B < 0.025\nLENGTH E == 0.005", &[rect(40, 40, 90, 80)], &b), Ok(1));
        assert_eq!(one("E = ENC [A] B < 0.025\nLENGTH E == 0.003", &[rect(40, 40, 90, 80)], &b), Ok(1), "its right side, 10 beside: 22.9, 20 below the corner");
        assert_eq!(one("ENC [A] B < 0.025 OPPOSITE", &[rect(40, 40, 90, 80)], &b), Ok(0));
        assert!(one("ENC [A] B < 0.025 SINGULAR", &a, &b).is_err());
    }

    /// Rule: a shape crossing the outer layer's edge is measured where it lies inside; the crossing is no pair. A deck's
    /// `gate ENC diffusion < d` asks how far diffusion reaches past the gate's sides, and every gate crosses it.
    #[test]
    fn a_crossing_is_not_an_enclosure_of_zero() {
        let diffusion = [rect(0, 0, 300, 100)];
        let rule = "ENC A B < 0.05 ABUT < 90 SINGULAR";
        assert_eq!(one(rule, &[rect(100, -50, 200, 150)], &diffusion), Ok(0));
        assert_eq!(one(rule, &[rect(30, -50, 200, 150)], &diffusion), Ok(1), "30 past the left side");
        // the gate's side on the diffusion's: distance 0
        assert_eq!(one(rule, &[rect(0, -50, 100, 150)], &diffusion), Ok(1));
        assert_eq!(one("ENC A B < 0.05 SINGULAR", &[rect(0, -50, 100, 150)], &diffusion), Ok(0));
        // the same with one corner cut at 45 degrees
        let cut = [vec![(0, 0), (300, 0), (300, 80), (280, 100), (0, 100)]];
        assert_eq!(one(rule, &[rect(100, -50, 200, 150)], &cut), Ok(0));
        assert_eq!(one(rule, &[rect(30, -50, 200, 150)], &cut), Ok(1));
    }

    /// An edge layer has an angle only where two of its edges meet: CONVEX EDGE with ANGLE1 >= 0 ANGLE2 > 0 keeps those.
    #[test]
    fn convex_edge_of_an_edge_layer() {
        // the cut's corner lies over A: two of its edges run on inside A from there
        let a = [rect(0, 0, 100, 100)];
        let rule = "E = B INSIDE EDGE A\nCONVEX EDGE E ANGLE1 >= 0 ANGLE2 > 0";
        assert_eq!(one(rule, &a, &[rect(-10, 50, 110, 120)]), Ok(0));
        assert_eq!(one(rule, &a, &[rect(50, 50, 110, 120)]), Ok(2));
    }

    /// WITH TEXT and no text layer: with no label that matches there is none to find.
    #[test]
    fn with_text_and_no_text_layer() {
        assert_eq!(one("WITH TEXT A \"PAD\"", &[rect(0, 0, 10, 10)], &[]), Ok(0));
        assert_eq!(one("NOT WITH TEXT A \"PAD\"", &[rect(0, 0, 10, 10)], &[]), Ok(1));
    }

    /// CENTERLINE with PROJ: the strips of facing edges with a run of that length. ABUT == 0: edges on one another.
    #[test]
    fn centre_strip_by_run_and_abut_at_zero() {
        let a = [rect(0, 0, 14, 50), rect(100, 0, 114, 90)];
        for (p, want) in [("PROJ >= 0.06", 1), ("PROJ >= 0.014 <= 0.06", 1), ("PROJ >= 0.014", 2), ("PROJ < 0.014", 0)] {
            assert_eq!(one(&format!("INT A == 0.014 OPPOSITE REGION CENTERLINE 0.002 PARA ONLY {p}"), &a, &[]), Ok(want), "{p}");
        }
        let b = [rect(0, 0, 100, 200)];
        assert_eq!(one("ENC [A] B <= 0.009 ABUT == 0 OPPOSITE", &[rect(0, 50, 32, 82)], &b), Ok(1));
        assert_eq!(one("C = B WITH WIDTH >= 1\nDENSITY A B [AREA(A)/AREA(B)] < 0.2 WINDOW 1 STEP 0.5 BACKUP INSIDE OF LAYER C BY POLYGON", &a, &b), Ok(0));
    }

    /// Rule: DFM PROPERTY NET gives each net the value of the first layer in its chain with a shape on the net; a layer
    /// cut or selected from a connected one is on its nets. Here: a line marked MARK is at 1.2, one joined to a thick
    /// gate at 1.8, any other at 100.
    #[test]
    fn a_net_takes_its_value_from_the_layers_on_it() {
        let deck = "LAYER M 1\nLAYER MARK 2\nLAYER PC 3\nLAYER RX 4\nLAYER THICK 5\nLAYER V 6\nCONNECT M PC BY V\n\
                    MHI = M INTERACT MARK\nGATE = PC AND RX\nGT = GATE INTERACT THICK\n\
                    LNP = DFM PROPERTY NET M PC MHI GT\n\n[volt=(COUNT(GT)>0) ? 1.8 : \n (COUNT(MHI)>0) ? 1.2 : \n 100]\n\
                    M12 = DFM PROPERTY M LNP NODAL MULTI [-=PROPERTY(LNP,volt)] == 1.2\n\
                    R1 { COPY M12 }\nR2 { DFM PROPERTY M LNP NODAL MULTI [-=PROPERTY(LNP,volt)] == 1.8 }\n\
                    R3 { DFM PROPERTY M LNP NODAL MULTI [-=PROPERTY(LNP,volt)] > 50 }\n\
                    R4 { EXT (NET AREA RATIO PC M12 > 0) PC < 0.03 ABUT < 90 SINGULAR NOT CONNECTED }\n";
        let dir = std::env::temp_dir().join(format!("deck-netv-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        let mut drawn = Drawn::new();
        let mut put = |l: i16, x0, y0, x1, y1| drawn.entry((l, 0)).or_default().push(rect(x0, y0, x1, y1));
        for x in [0, 1000, 2000, 3000] {
            put(1, x, 0, x + 100, 100);
        }
        put(2, 1000, 0, 1100, 100);
        // a poly line on the marked net, one beside it on no line's net, and a gate of a thick device on the third line
        put(3, 1000, 50, 1020, 400);
        put(6, 1005, 55, 1015, 65);
        put(3, 1040, 50, 1060, 400);
        put(3, 2000, 50, 2020, 400);
        put(6, 2005, 55, 2015, 65);
        put(4, 1900, 200, 2100, 300);
        put(5, 1900, 200, 2100, 300);
        let got = run(&st, &drawn, &Texts::new(), 1000.0, &[]).0;
        for (r, n) in [("R1", 1), ("R2", 1), ("R3", 2), ("R4", 1)] {
            let x = &got.iter().find(|g| g.name == r).unwrap_or_else(|| panic!("{r}"));
            assert_eq!((x.not_run.clone(), x.markers.len()), (None, n), "{r}");
        }
    }

    /// Rule: DISCONNECT drops the nets made so far; a rule after it sees only the CONNECTs that follow it.
    #[test]
    fn disconnect_starts_the_nets_anew() {
        let deck = "LAYER M 1\nLAYER V 2\nLAYER N 3\nDRC INCREMENTAL CONNECT YES\nCONNECT M N BY V\n\
                    R1 { EXT M < 0.05 OPPOSITE NOT CONNECTED }\nDISCONNECT\nCONNECT M\nR2 { EXT M < 0.05 OPPOSITE NOT CONNECTED }\n\
                    CONNECT M N BY V\nR3 { EXT M < 0.05 OPPOSITE NOT CONNECTED }\n";
        let dir = std::env::temp_dir().join(format!("deck-disc-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        // two lines 40 apart, joined above
        let mut drawn = Drawn::new();
        for (l, x0, x1) in [(1, 0, 100), (1, 140, 240), (2, 40, 60), (2, 180, 200), (3, 0, 240)] {
            drawn.entry((l, 0)).or_default().push(rect(x0, 0, x1, 100));
        }
        let got = run(&st, &drawn, &Texts::new(), 1000.0, &[]).0;
        let n: Vec<_> = got.iter().map(|g| (g.not_run.clone(), g.markers.len())).collect();
        assert_eq!(n, [(None, 0), (None, 1), (None, 0)]);
    }

    /// Rule: A AND B NOT CONNECTED is the overlap of shapes on different nets; NET AREA RATIO takes an expression that
    /// selects from a connected layer; a STAMP belongs to the section it is written in.
    #[test]
    fn overlap_of_two_nets_and_expressions_on_nets() {
        let deck = "LAYER M 1\nLAYER N 2\nLAYER V 3\nLAYER K 4\nLAYER W 5\nDRC INCREMENTAL CONNECT YES\nCONNECT M N BY V\n\
                    R1 { M AND N NOT CONNECTED }\nR2 { NET AREA RATIO M (N INTERACT K) > 0 }\n\
                    BIGW = W OR MK\nMK = NET AREA RATIO M N > 0\nDISCONNECT\nCONNECT M\nCONNECT N\nSW = STAMP BIGW BY M\n\
                    R3 { M AND N NOT CONNECTED }\n\
                    CUTM = M AND W\nPART = CUTM NOT OUTSIDE V\nR4 { NET AREA RATIO PART M > 0 }\nR5 { NET AREA RATIO M PART > 0 }\n\
                    CONNECT M N BY V\nWARM = NET AREA RATIO M N > 0\nHOT = M INTERACT WARM\nSH = STAMP HOT BY M\nCOOL = NET AREA RATIO HOT N > 0\n\
                    R6 { NET AREA RATIO SH M > 0 }\nR7 { COPY COOL }\n";
        let dir = std::env::temp_dir().join(format!("deck-andnc-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        // a line of M under two of N, joined to the first
        let mut drawn = Drawn::new();
        for (l, x0, y0, x1, y1) in [(1, 0, 0, 300, 20), (2, 50, -50, 70, 50), (2, 150, -50, 170, 50), (3, 55, 5, 65, 15), (4, 50, 40, 70, 50), (5, 40, 0, 80, 20), (5, 200, 0, 210, 20)] {
            drawn.entry((l, 0)).or_default().push(rect(x0, y0, x1, y1));
        }
        let got = run(&st, &drawn, &Texts::new(), 1000.0, &[]).0;
        let n: Vec<_> = got.iter().map(|g| (g.not_run.clone(), g.markers.len())).collect();
        assert_eq!(n, [(None, 1), (None, 1), (None, 2), (None, 1), (None, 1), (None, 1), (None, 1)]);
    }

    /// DENSITY of an area with no window is of the whole layout; EXTENT of a layer is the box around it.
    #[test]
    fn density_of_the_layout_and_extent_of_a_layer() {
        let l = vec![(0, 0), (100, 0), (100, 20), (20, 20), (20, 60), (0, 60)];
        assert_eq!(one("DENSITY A [AREA(A)] >= 0.0028", std::slice::from_ref(&l), &[]), Ok(1));
        assert_eq!(one("DENSITY A [AREA(A)] >= 0.0029", std::slice::from_ref(&l), &[]), Ok(0));
        assert_eq!(one("AREA (EXTENT A) == 0.006", std::slice::from_ref(&l), &[]), Ok(1));
        assert!(one("EXTENT A", &[l, rect(200, 0, 210, 10)], &[]).is_err());
    }

    /// Rule: with MEASURE ALL a pair counts also where another shape stands between the two.
    #[test]
    fn measure_all_sees_past_what_stands_between() {
        let deck = "LAYER M 1\nLAYER HI 2\nCONNECT M\nMH = M INTERACT HI\n\
                    R1 { EXT M MH < 0.05 ABUT < 90 NOT CONNECTED SINGULAR MEASURE ALL }\n\
                    R2 { EXT M HI < 0.05 ABUT < 90 SINGULAR MEASURE ALL }\n";
        let dir = std::env::temp_dir().join(format!("deck-mall-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        // lines 10 wide, 10 apart: the first is marked, and the second and third are within 50 of it
        let mut drawn = Drawn::new();
        for x in [0, 20, 40, 80] {
            drawn.entry((1, 0)).or_default().push(rect(x, 0, x + 10, 100));
        }
        drawn.entry((2, 0)).or_default().push(rect(0, 0, 10, 100));
        let got = run(&st, &drawn, &Texts::new(), 1000.0, &[]).0;
        assert_eq!((got[0].not_run.clone(), got[0].markers.len()), (None, 2));
        assert!(got[1].not_run.as_deref().is_some_and(|w| w.contains("overlap")), "{:?}", got[1].not_run);
    }

    /// REGION of the corners (INTERSECTING ONLY) is the triangle over the measured ends; of facing edges, all between them.
    #[test]
    fn regions_of_corners_and_of_facing_edges() {
        let a = [rect(0, 0, 100, 100)];
        let keep = "K = INT A <= 0.02 ABUT == 90 REGION INTERSECTING ONLY\n";
        // legs 20: the point (5, 5) lies in it, (15, 15) does not
        assert_eq!(one(&format!("{keep}B AND K"), &a, &[rect(4, 4, 6, 6)]), Ok(1));
        assert_eq!(one(&format!("{keep}B AND K"), &a, &[rect(14, 14, 16, 16)]), Ok(0));
        let bars = [rect(0, 0, 14, 100), rect(200, 0, 214, 10)];
        assert_eq!(one("INT A == 0.014 OPPOSITE REGION PARA ONLY PROJ >= 0.014", &bars, &[]), Ok(1));
        assert_eq!(one("AREA (INT A < 0.02 OPPOSITE REGION PARA ONLY PROJ < 0.05) == 0.00014", &bars, &[]), Ok(1));
    }

    /// Rule: WITH NEIGHBOR ... NOT CONNECTED counts neighbours on other nets only; a net with none of the layer a ratio
    /// gives out gives nothing, and x / 0 is under no limit.
    #[test]
    fn neighbours_on_other_nets_and_ratios_over_nothing() {
        let deck = "LAYER V 1\nLAYER M 2\nCONNECT V M\n\
                    R1 { WITH NEIGHBOR V >= 1 SPACE < 0.05 CENTERS NOT CONNECTED }\n\
                    R2 { WITH NEIGHBOR V >= 1 SPACE < 0.05 CENTERS }\n\
                    R3 { NET AREA RATIO V M < 9 [AREA(V)/!!AREA(M)] }\n";
        let dir = std::env::temp_dir().join(format!("deck-nbr-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        // vias 30 apart: two on one line, the third alone
        let mut drawn = Drawn::new();
        for x in [0, 30, 60] {
            drawn.entry((1, 0)).or_default().push(rect(x, 0, x + 10, 10));
        }
        drawn.entry((2, 0)).or_default().push(rect(0, 0, 40, 10));
        let got = run(&st, &drawn, &Texts::new(), 1000.0, &[]).0;
        let n: Vec<_> = got.iter().map(|g| (g.not_run.clone(), g.markers.len())).collect();
        assert_eq!(n, [(None, 2), (None, 3), (None, 2)]);
    }

    /// A measurement against a layer with nothing finds nothing, whatever its options; the edges not measured are all.
    #[test]
    fn a_measurement_against_nothing() {
        let a = [rect(0, 0, 100, 100)];
        assert_eq!(one("A ENC B < 0.01 SQUARE ABUT < 90 SINGULAR", &a, &[]), Ok(0));
        assert_eq!(one("ENC (A) B < 0.01", &a, &[]), Ok(4));
        assert_eq!(one("ENC [A] B < 0.01", &a, &[]), Ok(0));
    }

    /// OFFGRID counts in the deck's PRECISION (10000 here: 10 is one nanometre); a quoted name is a layer.
    #[test]
    fn corners_off_the_grid() {
        let a = [rect(0, 0, 10, 13)];
        assert_eq!(one("OFFGRID A 10", &a, &[]), Ok(0));
        assert_eq!(one("OFFGRID A 50", &a, &[]), Ok(2));
        assert_eq!(one("OFFGRID \"3X\" 50.0", &a, &[]), Ok(2));
        assert_eq!(one("\"3X\" NOT B", &a, &[]), Ok(1));
    }

    /// CONVEX EDGE with other constraints at each end runs where both ways round give the same edges.
    #[test]
    fn convex_edge_with_two_ends() {
        let l = vec![(0, 0), (100, 0), (100, 20), (20, 20), (20, 60), (0, 60)];
        // a rectangle is the same both ways round
        assert_eq!(one("CONVEX EDGE A ANGLE1 == 90 LENGTH1 >= 0.03 ANGLE2 > 0 LENGTH2 >= 0.03", &[rect(0, 0, 50, 10)], &[]), Ok(2));
        // the L has edges with a convex corner at one end and a concave one at the other
        assert!(one("CONVEX EDGE A ANGLE1 == 90 ANGLE2 == 270", &[l], &[]).unwrap_err().contains("one way round"));
    }

    /// With nothing on one side there is no pair to measure, whatever the options; ENC ... OUTSIDE ALSO would
    /// report an inner shape with nothing around it, so an empty outer layer does not settle it.
    #[test]
    fn a_measurement_with_an_empty_side() {
        let a = [rect(0, 0, 10, 10)];
        assert_eq!(one("EXT A B == 0.05 ABUT > 0 < 90 OPPOSITE REGION", &a, &[]), Ok(0));
        assert_eq!(one("INT B == 0.05 OPPOSITE REGION CENTERLINE 0.001", &a, &[]), Ok(0));
        assert!(one("ENC A B < 0.05 ABUT < 90 OUTSIDE ALSO MEASURE ALL", &a, &[]) != Ok(0));
    }

    /// Rule: the two-layer prefix spellings `AND a b` and `XOR a b` are `a AND b` and `a XOR b`; XOR is the area
    /// in exactly one. A [0,200]x[0,100], B [100,300]x[0,100]: AND 100 x 100, XOR two 100 x 100 pieces.
    #[test]
    fn prefix_and_xor() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { AREA (AND A B) < 0.0101 }\nR2 { AREA (XOR A B) < 0.0101 }\nR3 { A XOR B }\n";
        let shapes = vec![((1, 0), rect(0, 0, 200, 100)), ((2, 0), rect(100, 0, 300, 100))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(2), Some(2)], "{r:?}");
    }

    /// Growing part by part is growing the whole: also where the step jumps a gap of `b` (8, under the step of 10) and
    /// where it must not (12), at a corner, and for a last step that is the rest.
    #[test]
    fn growth_inside_part_by_part_is_that_of_the_whole() {
        let r = |x0, y0, x1, y1| Rect { x0, y0, x1, y1 };
        let b = Merged::from_tiles(&[r(0, 0, 100, 20), r(108, 0, 200, 20), r(212, 0, 300, 20), r(300, 20, 340, 90), r(0, 60, 30, 300)]);
        let a = Merged::from_tiles(&[r(80, 0, 90, 20), r(290, 5, 295, 10), r(5, 70, 10, 75)]);
        for (d, st) in [(0, 10), (7, 10), (8, 8), (9, 9), (10, 10), (35, 10), (145, 10), (500, 10), (60, 11), (60, 13)] {
            let (mut whole, mut left) = (Merged::from_tiles(&a.tiles), d);
            while left > 0 {
                let k = st.min(left);
                whole = Merged::from_tiles(&boolean::boolean(&grow(&whole, k as i32).tiles, &b.tiles, Op::And));
                left -= k;
            }
            assert_eq!(grow_inside(&a, &b, d, st).tiles, whole.tiles, "by {d} in steps of {st}");
        }
    }

    /// Looking edges up by place finds every edge whose box meets the box asked about, also one that only touches it
    /// at a corner: the same as walking through all of them.
    #[test]
    fn edges_near_a_box_are_those_a_scan_finds() {
        let all: Vec<Edge> = (0..900)
            .map(|i| {
                let (x, y) = (10 * (i % 30), 10 * (i / 30));
                Edge { a: (x, y), b: if i % 2 == 0 { (x + 10, y) } else { (x, y + 10) } }
            })
            .collect();
        let near = Near::new(&all, edge_box);
        for k in 0..50 {
            let r = Rect { x0: 5 * k, y0: 4 * k, x1: 5 * k + 10 + k, y1: 4 * k + 25 };
            let meets = |e: &&Edge| {
                let q = edge_box(e);
                q.x0 <= r.x1 && q.x1 >= r.x0 && q.y0 <= r.y1 && q.y1 >= r.y0
            };
            let scan: Vec<&Edge> = all.iter().filter(meets).collect();
            assert!(!scan.is_empty());
            assert_eq!(near.at(&r), scan, "box {r:?}");
        }
    }

    /// `NOT LENGTH` is the edges that `LENGTH` leaves, in their order, an edge and its reverse being two. On a large
    /// layer it must stay a lookup: a scan per edge took minutes on a block with a few hundred thousand gates.
    #[test]
    fn the_edges_left_keep_their_order_and_direction() {
        let e = |a: (i32, i32), b: (i32, i32)| Edge { a, b };
        let all = [e((0, 0), (9, 0)), e((9, 0), (0, 0)), e((9, 0), (9, 5)), e((0, 5), (0, 0))];
        assert_eq!(edges_left(&all, &[all[1], all[3]]), vec![all[0], all[2]]);
        let many: Vec<Edge> = (0..200_000).map(|i| e((i, 0), (i, 7))).collect();
        let t0 = std::time::Instant::now();
        assert_eq!(edges_left(&many, &many[..199_999]), vec![many[199_999]]);
        assert!(t0.elapsed().as_secs() < 10, "not a lookup any more");
    }

    /// Rule (interpretation, contact as INTERACT reads it): INTERACT == n keeps the polygons of A meeting exactly
    /// n polygons of B. a1 overlaps two B, a2 one, a3 none.
    #[test]
    fn interact_count() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { A INTERACT B == 1 }\nR2 { A INTERACT B == 2 }\nR3 { A INTERACT B > 0 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 500, 100)),
            ((2, 0), rect(50, 50, 100, 150)),
            ((2, 0), rect(300, 50, 350, 150)),
            ((1, 0), rect(1000, 0, 1500, 100)),
            ((2, 0), rect(1500, 0, 1600, 100)),
            ((1, 0), rect(2000, 0, 2500, 100)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), Some(2)], "{r:?}");
    }

    /// Rule: OR EDGE is the edges of either edge layer, a stretch both hold taken once. The left side of A and
    /// the right side of A (two LENGTH-selected sets sharing nothing), then a set with itself.
    #[test]
    fn or_edge() {
        let deck = "LAYER A 1\nLAYER B 2\nL = A COIN EDGE B\nT = LENGTH A > 0.15\nR1 { L OR EDGE T }\nR2 { LENGTH (T OR EDGE T) > 0 }\n";
        // B touches A's left side; T: A's two 200-long sides
        let shapes = vec![((1, 0), rect(0, 0, 100, 200)), ((2, 0), rect(-100, 0, 0, 200))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(2), Some(2)], "{r:?}");
    }

    /// Rule (antenna decks; interpretation where noted): with DRC INCREMENTAL CONNECT YES a statement sees only
    /// the CONNECTs before it. NET AREA RATIO a g > v is, per net holding g, AREA(a) / AREA(g) (or the bracket
    /// expression over AREA and PERIMETER of the listed layers, `!` giving 1 for zero), the first layer's
    /// polygons of each net over the limit being the output; ACCUMULATE keeps the value per gate polygon and
    /// ACCUMULATE prior adds the prior output's value for the net's gate (interpretation: one value per net, a
    /// net whose gates carry different priors is not run); RDB and PRINT statements are reports, not outputs.
    /// NET AREA a > v keeps the polygons of a on nets holding more than v of a.
    #[test]
    fn net_area_ratio_with_incremental_connect() {
        let deck = "DRC INCREMENTAL CONNECT YES\nLAYER P 1\nLAYER G 2\nLAYER M 3\nLAYER C 4\nLAYER D 5\nCONNECT P G\n\
                    AC = NET AREA RATIO P G >= 0 ACCUMULATE\n\
                    R1 { NET AREA RATIO P G > 2 }\nR2 { NET AREA RATIO P M G > 0 [ AREA ( M ) / AREA ( G ) ] }\n\
                    CONNECT M P BY C\nCONNECT M D\n\
                    R3 { X = NET AREA RATIO P M G > 10 [ AREA ( M ) / AREA ( G ) ]\nX\nRDB r3.rep P M G\n}\n\
                    R4 { NET AREA RATIO P M G > 12 ACCUMULATE AC [ AREA ( M ) / AREA ( G ) ] }\n\
                    R5 { NET AREA RATIO P M D G > 10 [ AREA ( M ) / AREA ( G ) - ! ! AREA ( D ) * 100 ] }\n\
                    R6 { NET AREA M > 0.2 }\nR7 { NET AREA RATIO P G > 2 [ PERIMETER ( P ) / AREA ( G ) ] }\n";
        // gate 1: G 100 x 100 under P 300 x 100 (ratio 3); M 0.11 over a C on P (ratio 11); a diode D on M
        // gate 2: G 100 x 100 under P 150 x 100 (ratio 1.5), no M
        let shapes = vec![
            ((2, 0), rect(0, 0, 100, 100)),
            ((1, 0), rect(0, 0, 300, 100)),
            ((4, 0), rect(250, 20, 280, 80)),
            ((3, 0), rect(200, 0, 1300, 100)),
            ((5, 0), rect(1200, 0, 1300, 100)),
            ((2, 0), rect(5000, 0, 5100, 100)),
            ((1, 0), rect(5000, 0, 5150, 100)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        // R2: M is not connected before it, so it adds nothing (0, not > 0); R3: 11 > 10; R4: 11 + 3 > 12 (11 alone is not);
        // R5: the diode takes 100 off; R6: M (0.11 um2) is not over 0.2; R7: P's perimeter 0.8 / 0.01 = 80
        assert_eq!(c, [Some(1), Some(0), Some(1), Some(1), Some(0), Some(0), Some(2)], "{r:?}");
    }

    /// Rule (interpretation): with ACCUMULATE prior, a net holding none of the layer the expression measures
    /// that passes on its prior alone is not settled (is such a net checked at this stage?) and is not run; a
    /// value carrier (`>= 0`) keeps its values. P over the gate carries 3; M is absent.
    #[test]
    fn accumulate_on_a_net_without_the_measured_layer() {
        let deck = "LAYER P 1\nLAYER G 2\nLAYER M 3\nCONNECT P G\nCONNECT M P\nAC = NET AREA RATIO P G >= 0 ACCUMULATE\n\
                    R1 { NET AREA RATIO P M G > 2 ACCUMULATE AC [ AREA ( M ) / AREA ( G ) ] }\n\
                    R2 { NET AREA RATIO P M G > 5 ACCUMULATE AC [ AREA ( M ) / AREA ( G ) ] }\n";
        let shapes = vec![((2, 0), rect(0, 0, 100, 100)), ((1, 0), rect(0, 0, 300, 100))];
        let r = go(deck, &shapes);
        assert!(r[0].1.as_deref().is_some_and(|w| w.contains("not settled")), "{r:?}");
        assert_eq!(r[1], ("R2".into(), None, 0), "{r:?}");
    }

    /// Rule: a ratio exactly at the limit is not over it (ten 0.1 x 0.1 contacts on a 0.1 x 0.1 gate: 10, not
    /// > 10, though 0.1 / 0.01 is not exactly 10 in binary); a listed layer no CONNECT names adds nothing.
    #[test]
    fn net_area_ratio_at_the_limit() {
        let deck = "LAYER P 1\nLAYER G 2\nLAYER C 3\nLAYER D 4\nCONNECT P G\nCONNECT C P\n\
                    R1 { NET AREA RATIO C G > 10 [ AREA ( C ) / AREA ( G ) ] }\nR2 { NET AREA RATIO C G > 9.99 }\n\
                    R3 { NET AREA RATIO C D G > 9 [ AREA ( C ) / AREA ( G ) - AREA ( D ) ] }\n";
        let mut shapes = vec![((2, 0), rect(0, 0, 100, 100)), ((1, 0), rect(0, 0, 2000, 100))];
        for k in 0..10 {
            shapes.push(((3, 0), rect(k * 200, 0, k * 200 + 100, 100)));
        }
        shapes.push(((4, 0), rect(5000, 0, 9000, 4000)));
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(0), Some(10), Some(10)], "{r:?}");
    }

    /// Rule: AREA keeps the polygons whose area meets every constraint given. Squares of 0.01, 0.04 and 0.09.
    #[test]
    fn area_constraints() {
        let deck = "LAYER A 1\nR1 { AREA A > 0.01 }\nR2 { AREA A >= 0.01 }\nR3 { AREA A > 0.01 < 0.09 }\nR4 { AREA A == 0.04 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((1, 0), rect(1000, 0, 1200, 200)), ((1, 0), rect(2000, 0, 2300, 300))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(2), Some(3), Some(1), Some(1)], "{r:?}");
    }

    /// Rule: deck arithmetic on constants folds before the check (`< 0.1 - 0.001` is `< 0.099`), products
    /// first; a sign after BY stays a sign. A 99-wide bar is under 0.1 but not under 0.099.
    #[test]
    fn deck_arithmetic() {
        let deck = "LAYER A 1\nR1 { INT A < 0.1 - 0.001 ABUT < 90 SINGULAR }\nR2 { INT A < 0.1 ABUT < 90 SINGULAR }\n\
                    R3 { INT A < 0.05 * 2 + 0.0005 ABUT < 90 SINGULAR }\nR4 { AREA (SIZE A BY - 0.01) < 0.0158 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 99, 200))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        // R4: 79 x 180 = 0.01422 < 0.0158
        assert_eq!(c, [Some(0), Some(1), Some(1), Some(1)], "{r:?}");
    }

    /// Rule (interpretation): HOLES L INNER EMPTY is HOLES L INNER on holes holding no shape of L, the only kind
    /// run. A ring around a 100 x 100 hole.
    #[test]
    fn holes_inner_empty() {
        let deck = "LAYER A 1\nR1 { HOLES A INNER EMPTY }\nR2 { AREA (HOLES A INNER EMPTY) < 0.0101 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 200, 50)),
            ((1, 0), rect(0, 150, 200, 200)),
            ((1, 0), rect(0, 0, 50, 200)),
            ((1, 0), rect(150, 0, 200, 200)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1)], "{r:?}");
    }

    /// Rule: NOT CONNECTED keeps the pairs whose two shapes are on different nets, CONNECTED those on one net
    /// (connectivity from the CONNECT statements). Three A bars 50 apart; the first two joined through C.
    #[test]
    fn connected_and_not_connected() {
        let deck = "LAYER A 1\nLAYER C 2\nCONNECT A C\nR1 { EXT A < 0.06 OPPOSITE NOT CONNECTED }\nR2 { EXT A < 0.06 OPPOSITE CONNECTED }\nR3 { EXT A < 0.06 OPPOSITE }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 500)),
            ((1, 0), rect(150, 0, 250, 500)),
            ((1, 0), rect(300, 0, 400, 500)),
            ((2, 0), rect(50, 400, 200, 450)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), Some(2)], "{r:?}");
    }

    /// Rule: the same for the edges of one operand: `EXT [A] B ... NOT CONNECTED` gives those of A near a B on another net. A
    /// at 50 from two B bars, one of them joined to it through C; the bars are 500 and 300 long.
    #[test]
    fn marked_operand_not_connected() {
        let rules = |a: &str| {
            format!(
                "LAYER A 1\nLAYER C 2\nLAYER B 3\nCONNECT A C\nCONNECT B C\n\
                 R1 {{ E = EXT [A] B < 0.06 {a} OPPOSITE NOT CONNECTED\nLENGTH E == 0.3 }}\nR2 {{ E = EXT [A] B < 0.06 {a} OPPOSITE CONNECTED\nLENGTH E == 0.5 }}\n\
                 R3 {{ EXT [A] B < 0.06 {a} OPPOSITE }}\nR4 {{ EXT A [B] < 0.06 {a} OPPOSITE NOT CONNECTED }}\nR5 {{ E = EXT (A) B < 0.06 {a} OPPOSITE NOT CONNECTED\nLENGTH E == 0.2 }}\n\
                 R6 {{ EXT [B] < 0.3 {a} OPPOSITE NOT CONNECTED }}\nR7 {{ EXT [(A AND C)] B < 0.12 {a} OPPOSITE NOT CONNECTED }}\n"
            )
        };
        let mut shapes = vec![((3, 0), rect(0, 0, 100, 500)), ((1, 0), rect(150, 0, 250, 500)), ((3, 0), rect(300, 0, 400, 300)), ((2, 0), rect(50, 400, 200, 450))];
        let count = |shapes: &[_], a: &str| go(&rules(a), shapes).iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect::<Vec<Option<usize>>>();
        assert_eq!(count(&shapes, ""), [Some(1), Some(1), Some(2), Some(1), Some(1), Some(2), None], "R7: A and C are both in the connectivity");
        assert_eq!(count(&shapes, "ABUT < 90"), [Some(1), Some(1), Some(2), Some(1), Some(1), Some(2), None]);
        // a B on the edge of A: with ABUT < 90 their nets are not settled
        shapes.push(((3, 0), rect(150, 500, 250, 600)));
        assert_eq!(count(&shapes, "ABUT < 90")[0], None);
        assert_eq!(count(&shapes, "")[0], Some(1), "not asked for");
    }

    /// Rule (as on orthogonal shapes): a layer with angled shapes joins the connectivity, its polygons joining
    /// those of the other layer they share area with (exact). C is a 45-degree strap over the first two A bars
    /// (and only touching the third at a point): bars 1-2 are one net, bar 3 another. A form reading the tiles of
    /// the angled layer itself (NET AREA on C) is not run by name.
    #[test]
    fn angled_layer_in_the_connectivity() {
        let deck = "LAYER A 1\nLAYER C 2\nCONNECT A C\nR1 { EXT A < 0.06 OPPOSITE NOT CONNECTED }\nR2 { EXT A < 0.06 OPPOSITE CONNECTED }\n\
                    R3 { NET AREA C > 0 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 500)),
            ((1, 0), rect(150, 0, 250, 500)),
            ((1, 0), rect(300, 0, 400, 500)),
            ((2, 0), vec![(50, 300), (100, 300), (250, 450), (200, 450)]),
            ((2, 0), vec![(260, 450), (300, 490), (260, 490)]),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), None], "{r:?}");
        assert!(r[2].1.as_deref().unwrap_or("").contains("C holding angled shapes in the connectivity"), "{r:?}");
    }

    /// Rule (as on orthogonal shapes): EXT ... CONNECTED keeps the pairs whose two polygons are on one net, NOT
    /// CONNECTED those on two; at any angle. Three 45-degree bars 70.7 units apart, the first two joined by C.
    #[test]
    fn connected_on_angled_shapes() {
        let deck = "LAYER A 1\nLAYER C 2\nCONNECT A C\nR1 { EXT A < 0.08 CONNECTED }\nR2 { EXT A < 0.08 NOT CONNECTED }\n\
                    R3 { EXT A < 0.08 }\nR4 { EXT A < 0.08 OPPOSITE REGION NOT CONNECTED }\n";
        let bar = |x: i32| vec![(x, 0), (x + 100, 0), (x + 600, 500), (x + 500, 500)];
        let shapes = vec![((1, 0), bar(0)), ((1, 0), bar(200)), ((1, 0), bar(400)), ((2, 0), rect(50, 10, 260, 30))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c[..3], [Some(1), Some(1), Some(2)], "{r:?}");
        assert_eq!(r[3].1, None, "{r:?}");
        assert_eq!(r[3].2, 1, "{r:?}");
    }

    /// Rule (as on orthogonal shapes): NET AREA RATIO reads a layer with angled shapes by its exact area. P holds
    /// two diamonds (areas 20000 and 5000 units, 0.02 and 0.005 um2), each over one 20 x 20 gate of G: ratios 50
    /// and 12.5; with P as the gate layer, 0.02 and 0.08. S, the angled polygons a NET AREA RATIO keeps, keeps
    /// their nets (a listed layer).
    #[test]
    fn net_area_ratio_on_angled_layers() {
        let deck = "LAYER P 1\nLAYER G 2\nCONNECT P G\nR1 { NET AREA RATIO P G > 20 }\nR2 { NET AREA RATIO P G > 12.5 }\n\
                    R3 { NET AREA RATIO G P > 0.05 }\nR4 { NET AREA RATIO P G >= 12.5 }\nS = NET AREA RATIO P G > 20\n\
                    R5 { NET AREA RATIO S G > 0 }\n";
        let shapes = vec![
            ((1, 0), vec![(100, 0), (200, 100), (100, 200), (0, 100)]),
            ((1, 0), vec![(1050, 0), (1100, 50), (1050, 100), (1000, 50)]),
            ((2, 0), rect(90, 90, 110, 110)),
            ((2, 0), rect(1040, 40, 1060, 60)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), Some(1), Some(2), Some(1)], "{r:?}");
    }

    /// Rule (as on orthogonal shapes): STAMP S = STAMP P BY M gives each polygon of P the net of the polygons of
    /// M it shares area with, also where M holds angled shapes (exact). Bars 1 and 2 sit on one 45-degree strap,
    /// bar 3 on another; a polygon over two nets of M is not run.
    #[test]
    fn stamp_by_an_angled_layer() {
        let deck = "LAYER M 1\nLAYER P 2\nLAYER Q 3\nCONNECT M Q\nS = STAMP P BY M\n\
                    R1 { EXT S < 0.06 OPPOSITE CONNECTED }\nR2 { EXT S < 0.06 OPPOSITE NOT CONNECTED }\n";
        let shapes = vec![
            ((1, 0), vec![(50, 300), (100, 300), (250, 450), (200, 450)]),
            ((1, 0), vec![(320, 300), (380, 300), (380, 360)]),
            ((2, 0), rect(0, 0, 100, 500)),
            ((2, 0), rect(150, 0, 250, 500)),
            ((2, 0), rect(300, 0, 400, 500)),
            ((4, 0), rect(0, 1000, 10, 1010)),
            ((4, 0), rect(60, 290, 390, 310)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1)], "{r:?}");
        let r = go(&deck.replace("STAMP P BY", "STAMP P2 BY").replace("LAYER P 2", "LAYER P2 4"), &shapes);
        assert!(r[0].1.as_deref().unwrap_or("").contains("over two nets of M"), "{r:?}");
    }

    /// Rule: a layer selecting whole polygons of a connected layer (`X NOT INTERACT Y`, or NET AREA RATIO X ...,
    /// whose output is polygons of X) keeps their nets, so NET AREA RATIO can use it as a listed layer.
    #[test]
    fn selections_keep_nets() {
        let deck = "LAYER M 1\nLAYER P 2\nLAYER Y 3\nCONNECT M P\nG = M NOT INTERACT Y\nR1 { NET AREA RATIO P G > 0 }\n\
                    H = NET AREA RATIO M G > 0\nR2 { NET AREA RATIO P H > 0 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(10, 10, 60, 60)), ((1, 0), rect(500, 0, 600, 100)), ((3, 0), rect(550, 0, 560, 10))];
        let r = go(deck, &shapes);
        assert_eq!(r[0], ("R1".into(), None, 1), "{r:?}");
        // R2: H is the M polygon on the net with G, and keeps that net
        assert_eq!(r[1], ("R2".into(), None, 1), "{r:?}");
    }

    /// Rule: STAMP A BY B is A's polygons, each taking the net of the B polygons it overlaps (B's nets are not
    /// joined through it). P over the gate net of M; Q over nothing; R over two nets is not run.
    #[test]
    fn stamp_takes_the_net() {
        let deck = "LAYER M 1\nLAYER G 2\nLAYER P 3\nCONNECT M G\nS = STAMP P BY M\nR1 { NET AREA RATIO S G > 0 }\nR2 { S }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(0, 0, 50, 50)),
            ((3, 0), rect(10, 10, 60, 60)),
            ((3, 0), rect(500, 500, 600, 600)),
        ];
        let r = go(deck, &shapes);
        assert_eq!(r[0], ("R1".into(), None, 1), "{r:?}");
        assert_eq!(r[1], ("R2".into(), None, 2), "{r:?}");
        let mut two = shapes.clone();
        two.push(((1, 0), rect(200, 0, 300, 100)));
        two.push(((3, 0), rect(50, 0, 250, 20)));
        let r = go(deck, &two);
        assert!(r[0].1.as_deref().is_some_and(|w| w.contains("two nets")), "{r:?}");
    }

    /// Rule: WITH TEXT keeps the polygons holding a label of the text layer that matches the pattern, `?` any
    /// run of characters; a label on a boundary is not run. Text layer from LAYER MAP ... TEXTTYPE.
    #[test]
    fn with_text() {
        let deck = "LAYER A 1\nLAYER MAP 1 TEXTTYPE 5 20\nLAYER AT 20\nR1 { WITH TEXT A ?VDD? AT }\nR2 { A WITH TEXT \"VSS\" AT }\n\
                    R3 { WITH TEXT A ?GND? AT }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((1, 0), rect(200, 0, 300, 100)), ((1, 0), rect(400, 0, 500, 100))];
        let labels = [(1, 5, 50, 50, "XVDDY"), (1, 5, 250, 50, "VSS"), (1, 5, 300, 50, "GND")];
        let r = go_text(deck, &shapes, &labels);
        assert_eq!(r[0], ("R1".into(), None, 1), "{r:?}");
        assert_eq!(r[1], ("R2".into(), None, 1), "{r:?}");
        assert!(r[2].1.as_deref().is_some_and(|w| w.contains("boundary")), "{r:?}");
    }

    /// Rule (as on orthogonal shapes): WITH TEXT on angled polygons keeps those holding a matching label (an
    /// exact point test; a label on the boundary is not run). The label at (100, 150) lies inside the diamond, the
    /// one at (1050, 150) on the second diamond's edge.
    #[test]
    fn with_text_on_angled_polygons() {
        let deck = "LAYER A 1\nLAYER MAP 1 TEXTTYPE 5 20\nLAYER AT 20\nR1 { WITH TEXT A ?VDD? AT }\nR2 { A NOT WITH TEXT ?VDD? AT }\n\
                    R3 { A WITH TEXT \"VSS\" AT }\n";
        let shapes = vec![
            ((1, 0), vec![(100, 0), (200, 100), (100, 200), (0, 100)]),
            ((1, 0), vec![(1100, 0), (1200, 100), (1100, 200), (1000, 100)]),
            ((1, 0), vec![(2100, 0), (2200, 100), (2100, 200), (2000, 100)]),
        ];
        let labels = [(1, 5, 100, 150, "VDD1"), (1, 5, 1050, 150, "VSS")];
        let r = go_text(deck, &shapes, &labels);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c[..2], [Some(1), Some(2)], "{r:?}");
        assert!(r[2].1.as_deref().unwrap_or("").contains("on a polygon's boundary"), "{r:?}");
    }

    /// Rule: NET keeps the polygons on nets that carry one of the names, NOT NET the others, a net without any label
    /// among them. The net runs through every connected layer: the well of the second pair has its name on the metal
    /// only. `?` is any run of characters. A layer selected or cut out of a connected one keeps its nets; a layer that
    /// is in no CONNECT has none, and is not run.
    #[test]
    fn polygons_by_net_name() {
        let deck = "LAYER W 1\nLAYER M 2\nLAYER X 3\nLAYER MAP 9 TEXTTYPE 0 20\nLAYER T 20\nCONNECT W M\nATTACH T M\n\
                    R1 { NET W VDD }\nR2 { NOT NET W VDD }\nR3 { NET W VDD VSS }\nR4 { NET W \"V?\" }\nR5 { NET W NONE }\n\
                    B = W AND X\nR6 { NET B VSS }\nR7 { NET X VDD }\nR8 { NOT NET (W AND X) VSS }\n\
                    R9 { W NET VDD VSS }\nR10 { W NOT NET \"VDD\" }\n";
        let mut shapes = Vec::new();
        for x in [0, 1000, 2000] {
            shapes.push(((1, 0), rect(x, 0, x + 500, 100)));
            shapes.push(((2, 0), rect(x + 400, 50, x + 800, 100)));
        }
        shapes.push(((3, 0), rect(100, 0, 1200, 100)));
        let labels = [(9, 0, 700, 75, "VDD"), (9, 0, 1700, 75, "VSS")];
        let r = go_text(deck, &shapes, &labels);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(2), Some(2), Some(2), Some(0), Some(1), None, Some(1), Some(2), Some(2)], "{r:?}");
        let twice = [(9, 0, 700, 75, "VDD"), (9, 0, 1700, 75, "Vdd")];
        let r = go_text(deck, &shapes, &twice);
        assert!(r[0].1.as_deref().is_some_and(|w| w.contains("letter case")), "{r:?}");
    }

    /// Rule (interpretation, from decks that look for floating gates so): `a OVER b == 0` keeps a's polygons on the nets
    /// that hold none of b, one layer after the other; a layer without shapes takes nothing away, and one in no CONNECT
    /// is not run. `OVER` between two layers is the ratio without it.
    #[test]
    fn nets_without_a_layer() {
        let deck = "LAYER G 1\nLAYER M 2\nLAYER D 3\nLAYER P 4\nLAYER E 5\nLAYER X 6\nCONNECT G M\nCONNECT M D\nCONNECT M P\nCONNECT M E\n\
                    F1 = NET AREA RATIO G OVER D == 0\nF2 = NET AREA RATIO F1 OVER P == 0\nR1 { COPY F1 }\nR2 { COPY F2 }\n\
                    R3 { NET AREA RATIO F2 OVER E == 0 }\nR4 { NET AREA RATIO G D == 0 }\nR5 { NET AREA RATIO G OVER D > 0 }\n\
                    R6 { NET AREA RATIO G OVER X == 0 }\n";
        let mut shapes = Vec::new();
        for (x, on) in [(0, Some(3)), (1000, Some(4)), (2000, None)] {
            shapes.push(((1, 0), rect(x, 0, x + 100, 100)));
            shapes.push(((2, 0), rect(x + 50, 0, x + 500, 50)));
            if let Some(l) = on {
                shapes.push(((l, 0), rect(x + 400, 0, x + 450, 50)));
            }
        }
        shapes.push(((6, 0), rect(5000, 0, 5100, 100)));
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(2), Some(1), Some(1), Some(2), Some(1), None], "{r:?}");
    }

    /// Rule: EXPAND TEXT draws a box around each label of the layer with the name, with one of the names a variable
    /// lists, or that fits a pattern; joined to the metal under it, the box marks the net (here R4: the poly whose net
    /// has a named pin). A variable that holds neither names nor a number is not run where there are labels.
    #[test]
    fn boxes_around_labels() {
        let deck = "LAYER G 1\nLAYER M 2\nLAYER MAP 9 TEXTTYPE 0 20\nLAYER T 20\nVARIABLE V \"VDD\" \"VCC\"\nCONNECT G M\n\
                    P = EXPAND TEXT V T BY 0.01\nCONNECT M P\nR1 { COPY P }\nR2 { EXPAND TEXT \"?\" T BY 0.01 PRIMARY ONLY }\n\
                    R3 { AREA P == 0.0004 }\nR4 { NET AREA RATIO G OVER P > 0 }\nR5 { NET AREA RATIO G OVER P == 0 }\n\
                    VARIABLE Q A + \"x\"\nR6 { EXPAND TEXT Q T BY 0.01 }\n";
        let mut shapes = Vec::new();
        for x in [0, 1000, 2000] {
            shapes.push(((1, 0), rect(x, 0, x + 100, 100)));
            shapes.push(((2, 0), rect(x + 50, 0, x + 500, 50)));
        }
        let labels = [(9, 0, 400, 25, "VDD"), (9, 0, 1400, 25, "VCC"), (9, 0, 2400, 25, "A")];
        let r = go_text(deck, &shapes, &labels);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(2), Some(3), Some(2), Some(2), Some(1), None], "{r:?}");
    }

    /// Rule: a soft connection gives a well the net of its tap, so a well can be asked for by its supply's name; the
    /// taps of one well on two nets stay two nets, also when they are of two layers, and the well then has none: a rule
    /// that asks for its net is not run, one that counts the taps' nets finds the well.
    #[test]
    fn a_well_by_the_name_of_its_supply() {
        let deck = "LAYER W 1\nLAYER A 2\nLAYER B 3\nLAYER M 4\nLAYER MAP 9 TEXTTYPE 0 20\nLAYER T 20\nCONNECT M A\nCONNECT M B\n\
                    SCONNECT A W\nSCONNECT B W\nATTACH T M\nR1 { NET W VDD }\nR2 { NOT NET W VDD }\nR3 { NET M VSS }\n\
                    R4 { W INTERACT (A OR B) > 0 }\nR5 { W INTERACT A > 0 BY NET }\nR6 { NET M VDD }\n";
        let well = |x: i32| ((1, 0), rect(x, 0, x + 1000, 100));
        let tap = |l: i16, x: i32| [((l, 0), rect(x, 20, x + 50, 60)), ((4, 0), rect(x, 20, x + 80, 60))];
        let labels = [(9, 0, 40, 40, "VDD"), (9, 0, 2040, 40, "VSS")];
        let mut shapes = vec![well(0), well(2000)];
        shapes.extend([tap(2, 0), tap(3, 2000)].concat());
        let count = |r: &[(String, Option<String>, usize)]| r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect::<Vec<_>>();
        let r = go_text(deck, &shapes, &labels);
        assert_eq!(count(&r), [Some(1), Some(1), Some(1), Some(2), Some(1), Some(1)], "{r:?}");
        // the first well is tied to VSS as well, by a tap of the other layer
        shapes.extend(tap(3, 500));
        let labels = [(9, 0, 40, 40, "VDD"), (9, 0, 2040, 40, "VSS"), (9, 0, 540, 40, "VSS")];
        let r = go_text(deck, &shapes, &labels);
        assert_eq!(count(&r), [None, None, Some(2), Some(2), Some(1), Some(1)], "{r:?}");
        assert!(r[0].1.as_deref().is_some_and(|w| w.contains("two nets")), "{r:?}");
    }

    /// Rule: no path leads to a supply that no net is named after, so a path check for one selects nothing; for a supply
    /// that is there the paths would have to be followed through the devices, and it is not run.
    #[test]
    fn paths_to_a_supply_that_is_not_there() {
        let deck = "LAYER M 1\nLAYER N 2\nLAYER MAP 9 TEXTTYPE 0 20\nLAYER T 20\nCONNECT M N\nATTACH T M\n\
                    R1 { PATHCHK POWER M POWERNAME VIO \"VAUX\" }\nR2 { PATHCHK POWER PORTS ALSO M POWERNAME VIO }\nR3 { PATHCHK POWER M POWERNAME VIO VDD }\n\
                    R4 { PATHCHK POWER PORTS ALSO POWERNAME VIO }\nR5 { PATHCHK POWER POWERNAME VDD }\n";
        let r = go_text(deck, &[((1, 0), rect(0, 0, 100, 100))], &[(9, 0, 50, 50, "VDD")]);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(0), Some(0), None, Some(0), None], "{r:?}");
    }

    /// Rule: CONNECT of two layers joins shapes that share a length of side as well as shapes that overlap, not shapes
    /// that share a corner: a gate cut out of its poly is on the net of the poly beside it. The same when the poly is
    /// drawn with an angled end.
    #[test]
    fn connect_joins_shapes_side_by_side() {
        let deck = "LAYER G 1\nLAYER P 2\nLAYER D 3\nCONNECT G P\nCONNECT P D\nR1 { NET AREA RATIO G OVER D == 0 }\n";
        for angled in [false, true] {
            let end = |x: i32, y: i32| if angled { vec![(x, y), (x + 100, y), (x + 120, y + 20), (x, y + 20)] } else { rect(x, y, x + 100, y + 20) };
            let shapes = vec![
                ((1, 0), rect(0, 0, 20, 20)), ((2, 0), end(20, 0)), ((3, 0), rect(50, 5, 60, 15)),
                ((1, 0), rect(1000, 0, 1020, 20)), ((2, 0), end(1020, 20)), ((3, 0), rect(1050, 25, 1060, 35)),
            ];
            let r = go(deck, &shapes);
            assert_eq!((r[0].1.clone(), r[0].2), (None, 1), "angled {angled}: {r:?}");
        }
    }

    /// Rule: CONNECT of several layers joins the first with each of the others: a contact layer listed with the kinds of
    /// diffusion it lands on is on the net of every one, not of the first kind only.
    #[test]
    fn connect_joins_the_first_layer_with_each() {
        let deck = "LAYER T 1\nLAYER A 2\nLAYER B 3\nLAYER C 4\nLAYER W 5\nCONNECT T A B C\nR1 { W INTERACT C > 1 BY NET }\n";
        let shapes = vec![((1, 0), rect(0, 0, 500, 20)), ((4, 0), rect(0, 0, 100, 100)), ((4, 0), rect(400, 0, 500, 100)), ((5, 0), rect(90, 40, 410, 60))];
        assert_eq!(go(deck, &shapes)[0].2, 0, "one net through T");
        assert_eq!(go(deck, &shapes[1..])[0].2, 1, "without T two");
    }

    /// Rule: a layer selected from another keeps its nets however long the chain of selections.
    #[test]
    fn nets_through_a_long_chain() {
        let mut deck = "LAYER G 1\nLAYER D 2\nLAYER P 3\nCONNECT G D\nCONNECT G P\nF0 = NET AREA RATIO G OVER D == 0\n".to_string();
        for i in 1..100 {
            deck += &format!("F{i} = NET AREA RATIO F{} OVER D == 0\n", i - 1);
        }
        deck += "R1 { NET AREA RATIO F99 OVER P == 0 }\nR2 { COPY F99 }\n";
        let mut shapes: Vec<_> = [0, 1000, 2000].iter().map(|&x| ((1, 0), rect(x, 0, x + 100, 100))).collect();
        shapes.extend([((2, 0), rect(0, 0, 50, 50)), ((3, 0), rect(1000, 0, 1050, 50))]);
        let r = go(&deck, &shapes);
        assert_eq!(r.iter().map(|x| (x.1.is_none(), x.2)).collect::<Vec<_>>(), [(true, 1), (true, 2)], "{r:?}");
    }

    /// Rule: DENSITY of several layers with no window compares one value of their total areas, the expression written
    /// on either side of the limit; with nothing to divide by there is no value, and no result.
    #[test]
    fn density_of_several_layers_over_the_layout() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nLAYER E 4\nR1 { DENSITY A B C > 0.33 [ AREA(A) / (AREA(B) + AREA(C)) ] }\n\
                    R2 { DENSITY A B C > 0.24 [ AREA(A) / (AREA(B) + AREA(C)) ] }\nR3 { DENSITY A B C [ AREA(A) / (AREA(B) + AREA(C)) ] > 0.24 }\n\
                    R4 { DENSITY A E > 0.1 [ AREA(A) / AREA(E) ] }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(0, 0, 200, 100)), ((3, 0), rect(500, 0, 700, 100))];
        let r = go(deck, &shapes);
        assert_eq!(r.iter().map(|x| (x.1.is_none(), x.2)).collect::<Vec<_>>(), [(true, 0), (true, 1), (true, 1), (true, 0)], "{r:?}");
    }

    /// Rule: with BY NET, INTERACT counts the nets met and not the polygons: a well with two ties on one net has one,
    /// with ties on two nets two. The same with the well drawn as an angled shape.
    #[test]
    fn interact_counts_nets() {
        let deck = "LAYER W 1\nLAYER D 2\nLAYER M 3\nCONNECT D M\nR1 { W INTERACT D > 1 }\nR2 { W INTERACT D > 1 BY NET }\n\
                    R3 { INTERACT W D == 1 BY NET }\nR4 { W NOT INTERACT D > 0 BY NET }\nR5 { W INTERACT D == 0 BY NET }\n";
        let mut shapes = Vec::new();
        for x in [0, 2000] {
            shapes.push(((2, 0), rect(x + 200, 40, x + 250, 60)));
            shapes.push(((2, 0), rect(x + 800, 40, x + 850, 60)));
        }
        shapes.push(((3, 0), rect(200, 40, 850, 60)));
        for angled in [false, true] {
            let mut all = shapes.clone();
            for x in [0, 2000, 4000] {
                let cut = if angled { vec![(x, 0), (x + 900, 0), (x + 1000, 100), (x, 100)] } else { rect(x, 0, x + 1000, 100) };
                all.push(((1, 0), cut));
            }
            let r = go(deck, &all);
            let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
            assert_eq!(c, [Some(2), Some(1), Some(1), Some(1), Some(1)], "angled {angled}: {r:?}");
        }
    }

    /// Rule: NOT WITH TEXT keeps the polygons WITH TEXT drops.
    #[test]
    fn not_with_text() {
        let deck = "LAYER A 1\nLAYER MAP 1 TEXTTYPE 5 20\nLAYER AT 20\nR1 { A NOT WITH TEXT \"VSS\" AT }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((1, 0), rect(200, 0, 300, 100))];
        let r = go_text(deck, &shapes, &[(1, 5, 250, 50, "VSS")]);
        assert_eq!(r[0], ("R1".into(), None, 1), "{r:?}");
    }

    /// Rule: INT A B < d flags an overlap of A and B narrower than d, measured between an edge of A and an edge
    /// of B; an overlap narrow only between two edges of one layer is not flagged. Layers that touch without
    /// overlapping are not run.
    #[test]
    fn int_two_layers() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nLAYER D 4\nR1 { INT A B < 0.1 ABUT < 90 SINGULAR REGION }\nR2 { INT A B < 0.04 ABUT < 90 SINGULAR }\n\
                    R3 { INT C D < 0.1 ABUT < 90 SINGULAR }\nR4 { INT A D < 0.1 }\n";
        let shapes = vec![
            // A and B overlap 50 wide (x 150..200): flagged under 0.1, not under 0.04
            ((1, 0), rect(0, 0, 200, 300)),
            ((2, 0), rect(150, 0, 400, 300)),
            // C a 50-wide bar wholly inside D: its width is between two C edges, not flagged
            ((3, 0), rect(1000, 0, 1050, 300)),
            ((4, 0), rect(900, -100, 1200, 400)),
            // A touches D along an edge
            ((1, 0), rect(800, 0, 900, 100)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(0), Some(0), None], "{r:?}");
    }

    /// Rule: with OPPOSITE, `<= n` takes in a pair exactly n apart (opposite distances are whole units). Bars
    /// 100 apart.
    /// Rule (`<= d`, HRP_O_1 `INT (SDP_CK) (SAB INTERACT RES_HRP) <= 0.3 ABUT < 90` and DEUPAD_R_7 `EXT V <= 0.51
    /// SINGULAR REGION`): an inclusive limit takes in a pair at exactly d, which `< d` leaves out, in every
    /// measurement: EXT side to side and corner to corner (60, 80 apart: 100), INT one layer and two layers, ENC,
    /// and at any angle (a 3-4-5 bar exactly 100 wide, two of them exactly 100 apart).
    #[test]
    fn at_most_limits() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nLAYER D 4\nLAYER E 5\nLAYER F 6\nLAYER G 7\nLAYER P 8\nLAYER Q 9\n\
                    R1 { EXT A <= 0.1 }\nR2 { EXT A < 0.1 }\nR3 { EXT A <= 0.099 }\nR4 { EXT B <= 0.1 SINGULAR }\nR5 { EXT B < 0.1 SINGULAR }\n\
                    R6 { INT C <= 0.1 }\nR7 { INT C < 0.1 }\nR8 { ENC D E <= 0.1 ABUT < 90 }\nR9 { ENC D E < 0.1 ABUT < 90 }\n\
                    R10 { INT F G <= 0.1 ABUT < 90 }\nR11 { INT F G < 0.1 ABUT < 90 }\nR12 { INT P <= 0.1 }\nR13 { INT P < 0.1 }\n\
                    R14 { EXT Q <= 0.1 }\nR15 { EXT Q < 0.1 }\nR16 { EXT B <= 0.1 SINGULAR REGION }\n";
        let bar = |dx: i32, dy: i32| vec![(dx, dy), (400 + dx, 300 + dy), (340 + dx, 380 + dy), (-60 + dx, 80 + dy)];
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((1, 0), rect(200, 0, 300, 100)),
            ((2, 0), rect(1000, 0, 1100, 100)),
            ((2, 0), rect(1160, 180, 1260, 280)),
            ((3, 0), rect(2000, 0, 2100, 500)),
            ((4, 0), rect(3000, 0, 3100, 100)),
            ((5, 0), rect(2900, -100, 3200, 200)),
            ((6, 0), rect(4000, 0, 4200, 100)),
            ((7, 0), rect(4100, -50, 4400, 150)),
            ((8, 0), bar(10000, 0)),
            ((9, 0), bar(20000, 0)),
            ((9, 0), bar(20000 - 120, 160)),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(
            ran,
            [
                ("R1", 1), ("R2", 0), ("R3", 0), ("R4", 1), ("R5", 0), ("R6", 1), ("R7", 0), ("R8", 4), ("R9", 0),
                ("R10", 1), ("R11", 0), ("R12", 1), ("R13", 0), ("R14", 1), ("R15", 0), ("R16", 1)
            ],
            "{got:?}"
        );
    }

    /// Rule (`== d` with OPPOSITE, SAB_S_4 `ESD_REGION = INT GATE_W SAB == 0.06 OPPOSITE REGION`): exactly d, read
    /// as `<= d` less `< d`. Opposite pairs are measured square across, a whole number of units, so a pair 100
    /// apart is in at 0.1 and out at 0.099 and 0.101, for EXT and for INT of two layers.
    #[test]
    fn exactly_with_opposite() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\n\
                    R1 { EXT A == 0.1 OPPOSITE }\nR2 { EXT A == 0.099 OPPOSITE }\nR3 { EXT A == 0.101 OPPOSITE }\n\
                    R4 { INT B C == 0.1 OPPOSITE }\nR5 { INT B C == 0.099 OPPOSITE }\nR6 { INT B C == 0.15 OPPOSITE }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((1, 0), rect(200, 0, 300, 100)),
            ((1, 0), rect(450, 0, 550, 100)),
            ((2, 0), rect(1000, 0, 1200, 500)),
            ((3, 0), rect(1100, 0, 1300, 500)),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 1), ("R2", 0), ("R3", 0), ("R4", 1), ("R5", 0), ("R6", 0)], "{got:?}");
    }

    /// Rule (SAB_S_4: `ESD_REGION = INT GATE_W SAB == 0.06 OPPOSITE REGION` with `GATE_W = GATE COIN EDGE PO`, then
    /// `SAB NOT INTERACT ESD_REGION`): REGION on an opposite pair is the rectangle between its two parts over their
    /// shared run, also where one operand is an edge layer (its edges directed, the solid on the left). Here the
    /// gate's poly-side edge lies 100 inside SAB's edge: one region, 100 x 500, which the SAB it meets interacts with.
    #[test]
    fn opposite_region_on_an_edge_layer() {
        let deck = "LAYER G 1\nLAYER P 2\nLAYER S 3\nGW = G COIN EDGE P\n\
                    R1 { INT GW S == 0.1 OPPOSITE REGION }\nR2 { INT GW S == 0.09 OPPOSITE REGION }\n\
                    R3 { S NOT INTERACT (INT GW S == 0.1 OPPOSITE REGION) }\nR4 { AREA (INT GW S == 0.1 OPPOSITE REGION) == 0.05 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 300, 500)),
            ((2, 0), rect(0, -200, 300, 700)),
            ((3, 0), rect(200, -100, 600, 600)),
            ((3, 0), rect(2000, 0, 2400, 400)),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 1), ("R2", 0), ("R3", 1), ("R4", 1)], "{got:?}");
    }

    /// Rule (PO_S_5 `EXT (PO_EMPTY AND TG) < 0.24 ABUT<90 SINGULAR REGION CONNECTED` with `CONNECT PO_EMPTY
    /// AA_EMPTY`): a piece of `A AND T` lies inside a polygon of the connected layer A, so it takes that polygon's
    /// net; `A NOT T` the same. Two poly bars joined through C are one net, a third bar is not: CONNECTED keeps
    /// the joined pair, NOT CONNECTED the other. With both AND operands connected no single layer is settled.
    #[test]
    fn connected_on_an_expression() {
        let deck = "LAYER A 1\nLAYER C 2\nLAYER T 3\nCONNECT A C\n\
                    R1 { EXT (A AND T) < 0.06 OPPOSITE CONNECTED }\nR2 { EXT (A AND T) < 0.06 OPPOSITE NOT CONNECTED }\n\
                    R3 { EXT (T AND A) < 0.06 ABUT < 90 SINGULAR REGION CONNECTED }\nR4 { EXT (A NOT T) < 0.06 OPPOSITE NOT CONNECTED }\n\
                    R5 { EXT (A AND C) < 0.06 OPPOSITE CONNECTED }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 1000)),
            ((1, 0), rect(150, 0, 250, 1000)),
            ((1, 0), rect(300, 0, 400, 1000)),
            ((2, 0), rect(50, 900, 200, 950)),
            ((3, 0), rect(-100, 0, 500, 500)),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 1), ("R2", 1), ("R3", 1), ("R4", 1)], "{got:?}");
        let why = |n: &str| got.iter().find(|g| g.0 == n).and_then(|g| g.1.clone()).unwrap_or_default();
        assert!(why("R5").contains("CONNECTED on an expression"), "{got:?}");
    }

    /// Rule (HRP_O_1 `((INT (SDP_CK) (SAB INTERACT RES_HRP) <= 0.3 ABUT < 90) NOT INSIDE EDGE SRINGBLK) NOT INSIDE
    /// EDGE SRAMALL`): a check's result (its edge pairs, no REGION) used as the operand of a layer operation.
    /// Where the check found nothing there is no pair, so the operation's input is empty under any reading of how
    /// a pair becomes edges or area, and so is its output. A result holding pairs stays not run.
    #[test]
    fn empty_check_result_as_a_layer() {
        let deck = "LAYER A 1\nLAYER S 2\nLAYER P 3\nE = ANGLE A == 45\n\
                    R1 { (INT E S <= 0.1 ABUT < 90) NOT INSIDE EDGE S }\nR2 { (EXT A < 0.1) NOT INSIDE EDGE S }\n\
                    R3 { (EXT A < 0.1) AND S }\nR4 { (EXT P < 0.1) NOT INSIDE EDGE S }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((1, 0), rect(500, 0, 600, 100)),
            ((2, 0), rect(-100, -100, 1000, 1000)),
            ((3, 0), rect(2000, 0, 2100, 100)),
            ((3, 0), rect(2150, 0, 2250, 100)),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 0), ("R2", 0), ("R3", 0)], "{got:?}");
        let why = |n: &str| got.iter().find(|g| g.0 == n).and_then(|g| g.1.clone()).unwrap_or_default();
        assert!(why("R4").contains("a check result used as a layer"), "{got:?}");
    }

    /// Rule (PSUB_R_1 `PSUB COINCIDENT OUTSIDE EDGE DNW`, "PSUB inside, overlapping with, or crossing over a DNW
    /// area is not allowed"): COIN OUTSIDE EDGE keeps the parts of A's edges on an edge of B with B on A's outside
    /// (abutting shapes); COIN INSIDE EDGE those with B on A's inside (B over A up to the shared edge). A abuts B
    /// on its right over 300 of 500; C sits inside B with its left edge on B's left edge.
    #[test]
    fn coin_inside_and_outside_edge() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\n\
                    R1 { A COINCIDENT OUTSIDE EDGE B }\nR2 { A COIN INSIDE EDGE B }\nR3 { C COIN INSIDE EDGE B }\n\
                    R4 { C COIN OUTSIDE EDGE B }\nR5 { LENGTH (A COIN OUTSIDE EDGE B) == 0.3 }\nR6 { C NOT COIN INSIDE EDGE B }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 500)),
            ((2, 0), rect(100, 200, 900, 800)),
            ((3, 0), rect(100, 300, 200, 400)),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 1), ("R2", 0), ("R3", 1), ("R4", 0), ("R5", 1), ("R6", 3)], "{got:?}");
    }

    /// Rule (LU_S_2_PTAP / LU_S_2_NTAP `OUTSIDE EDGE X PW_MINUS_PTAP`): the operation written first is the same
    /// operation as `X OUTSIDE EDGE PW_MINUS_PTAP` (as for `NOT INTERACT A B`). A's edges: two lie inside B, one
    /// crosses B's boundary, one lies outside it.
    #[test]
    fn inside_outside_edge_with_the_operation_first() {
        let deck = "LAYER A 1\nLAYER B 2\n\
                    R1 { OUTSIDE EDGE A B }\nR2 { A OUTSIDE EDGE B }\nR3 { INSIDE EDGE A B }\nR4 { A INSIDE EDGE B }\n\
                    R5 { NOT OUTSIDE EDGE A B }\nR6 { A NOT OUTSIDE EDGE B }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(-50, -50, 50, 150))];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        let n = |r: &str| ran.iter().find(|x| x.0 == r).map(|x| x.1);
        assert_eq!(ran.len(), 6, "{got:?}");
        assert!(n("R1").is_some_and(|v| v > 0) && n("R1") == n("R2"), "{got:?}");
        assert!(n("R3").is_some_and(|v| v > 0) && n("R3") == n("R4"), "{got:?}");
        assert!(n("R5").is_some_and(|v| v > 0) && n("R5") == n("R6"), "{got:?}");
    }

    /// Rule (LU_S_2_PTAP `PW_MINUS_PTAP_0 = SIZE PTAP BY 5 INSIDE OF PW STEP 0.38 BEVEL 4`): SIZE of a layer with
    /// no shapes is empty whatever BEVEL does to the corners of a grown shape; with a shape the option stays
    /// not run.
    #[test]
    fn size_with_an_unread_option_of_an_empty_layer() {
        let deck = "LAYER P 1\nLAYER W 2\nLAYER Q 3\n\
                    R1 { SIZE P BY 5 INSIDE OF W STEP 0.38 BEVEL 4 }\nR2 { W NOT (SIZE P BY 5 INSIDE OF W STEP 0.38 BEVEL 4) }\n\
                    R3 { SIZE Q BY 5 INSIDE OF W STEP 0.38 BEVEL 4 }\n";
        let shapes = vec![((2, 0), rect(0, 0, 10000, 10000)), ((3, 0), rect(100, 100, 200, 200))];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 0), ("R2", 1)], "{got:?}");
        let why = |n: &str| got.iter().find(|g| g.0 == n).and_then(|g| g.1.clone()).unwrap_or_default();
        assert!(why("R3").contains("BEVEL"), "{got:?}");
    }

    /// Rule (V1_EN_5a_5b and the other `ENC A B < d ABUT<90 SINGULAR OVERLAP OUTSIDE ALSO` rules, NWresSTI_EN_3 `ENC ...
    /// SINGULAR` without ABUT): every enclosure pair needs an edge of the inner layer A, so with A empty the result
    /// is empty under any reading of the options; with A holding a shape they stay not run. The outer layer empty
    /// is not enough (an inner shape outside it is measured).
    #[test]
    fn enc_with_unread_options_on_an_empty_inner_layer() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\n\
                    R1 { ENC A B < 0.04 ABUT<90 SINGULAR OVERLAP OUTSIDE ALSO REGION }\nR2 { ENC A B < 0.04 SINGULAR }\n\
                    R3 { ENC C B < 0.04 ABUT<90 SINGULAR OVERLAP OUTSIDE ALSO }\nR4 { ENC C A < 0.04 SINGULAR }\nR5 { (ENC A B < 0.04 OPPOSITE) NOT INSIDE C }\n";
        let shapes = vec![((2, 0), rect(0, 0, 1000, 1000)), ((3, 0), rect(100, 100, 200, 200))];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        // R4: C has no A around it, so nothing touches and no pair exists, with or without ABUT
        assert_eq!(ran, [("R1", 0), ("R2", 0), ("R4", 0), ("R5", 0)], "{got:?}");
        let why = |n: &str| got.iter().find(|g| g.0 == n).and_then(|g| g.1.clone()).unwrap_or_default();
        assert!(why("R3").contains("OUTSIDE"), "{got:?}");
    }

    /// Rule (V1_EN_2a_2b_2c `X = RECTANGLE ENC V1 M1 ABUT<90 OUTSIDE ALSO ...`, MET1_S_2 `DFM COPY (DFM SPACE M1 <
    /// 0.1 BY INT) EDGE`, PO_S_9 `INT LINE_SIDE [PO] < 0.09 ABUT == 90 INTERSECTING ONLY`): each result of these
    /// forms is made from shapes or edges of their first layer, so with that layer empty there is none, under
    /// every reading of the form (each stays not run where the layer holds shapes; questions 1-3).
    #[test]
    fn unread_forms_on_an_empty_first_layer() {
        let deck = "LAYER V 1\nLAYER M 2\nLAYER P 3\nLS = V COIN EDGE M\n\
                    R1 { RECTANGLE ENC V M ABUT<90 OUTSIDE ALSO GOOD 0.04 0.06 OPPOSITE 0.04 0.06 OPPOSITE }\n\
                    R2 { DFM COPY (DFM SPACE V < 0.1 BY INT) EDGE }\nR3 { INT LS [P] < 0.09 ABUT == 90 INTERSECTING ONLY }\n\
                    R4 { RECTANGLE ENC M V ABUT<90 OUTSIDE ALSO GOOD 0.04 0.06 OPPOSITE 0.04 0.06 OPPOSITE }\nR5 { DFM SPACE M < 0.1 BY INT }\n";
        let shapes = vec![((2, 0), rect(0, 0, 1000, 100)), ((3, 0), rect(0, 0, 90, 1000))];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 0), ("R2", 0), ("R3", 0)], "{got:?}");
        let why = |n: &str| got.iter().find(|g| g.0 == n).and_then(|g| g.1.clone()).unwrap_or_default();
        assert!(why("R4").contains("RECTANGLE ENC") && why("R5").contains("DFM SPACE"), "{got:?}");
    }

    /// Rule: a macro called at deck level defines the layer its output argument names; a name its body defines that
    /// is no parameter belongs to the call, so a second call does not change the first one's layer.
    #[test]
    fn a_macro_called_at_deck_level_defines_its_output() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\n\
                    DMACRO CUTBY POUT PIN PBY {\n TMP = PIN AND PBY\n POUT = PIN NOT TMP\n}\n\
                    CMACRO CUTBY X A B\nCMACRO CUTBY Y A C\n\
                    R1 { COPY X }\nR2 { COPY Y }\nR3 { X AND B }\n";
        let shapes = vec![((1, 0), rect(0, 0, 300, 100)), ((2, 0), rect(100, 0, 200, 100)), ((3, 0), rect(200, 0, 300, 100))];
        let got = go(deck, &shapes);
        assert_eq!(got.iter().map(|g| (g.0.as_str(), g.1.is_none(), g.2)).collect::<Vec<_>>(), [("R1", true, 2), ("R2", true, 1), ("R3", true, 0)], "{got:?}");
    }

    /// Rule: an edge selection written first (`COIN EDGE A B`) is the same as between its operands (`A COIN EDGE B`),
    /// the edges being A's: here one side of A's 100 x 20 box lies on B.
    #[test]
    fn an_edge_selection_written_first() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { COIN EDGE A B }\nR2 { A COIN EDGE B }\nR3 { NOT COIN EDGE A B }\nR4 { A NOT COIN EDGE B }\n\
                    R5 { (COIN EDGE A B) NOT COIN EDGE (A COIN EDGE B) }\nR6 { TOUCH EDGE A B }\nR7 { A TOUCH EDGE B }\n";
        let got = go(deck, &[((1, 0), rect(0, 0, 100, 20)), ((2, 0), rect(0, 20, 100, 60))]);
        assert_eq!(got.iter().map(|g| (g.1.is_none(), g.2)).collect::<Vec<_>>(), [(true, 1), (true, 1), (true, 3), (true, 3), (true, 0), (true, 1), (true, 1)], "{got:?}");
    }

    /// Rule (interpretation, see `Ctx::measure`): a device carries the properties of the measured polygon under its
    /// seed. Gate length = half the length of the gate's edges on poly beyond it, width = half that of its edges on
    /// active beyond it, fins = the fin polygons inside it. Two gates: 50 and 80 units long (0.05 and 0.08 um at
    /// 1000 per um), both 100 wide; four fins under the first, one under the second. A form not read is refused.
    #[test]
    fn devices_carry_the_measured_properties_of_their_gate() {
        let deck = "LAYER AA 1\nLAYER PO 2\nLAYER FIN 3\nGATE = AA AND PO\nSD = AA NOT PO\nCONNECT PO\nCONNECT SD\n\
                    LE = GATE TOUCH EDGE (PO NOT GATE)\nWE = GATE TOUCH EDGE (AA NOT GATE)\nFI = FIN AND GATE\n\
                    LW = DFM PROPERTY GATE LE WE OVERLAP ABUT ALSO MULTI\n[l = (LENGTH(LE)/2) * 1e-6]\n[w = LENGTH(WE)/2 * 1e-6]\n\
                    NF = DFM PROPERTY GATE FI OVERLAP ABUT ALSO MULTI\n[nfin = COUNT(FI)]\n\
                    BAD = DFM PROPERTY GATE FI OVERLAP\n[nfin = COUNT(FI)]\n\
                    DEVICE MN(nx) GATE PO(G) SD(S) SD(D)\n";
        let dir = std::env::temp_dir().join(format!("deck-meas-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        let mut drawn: Drawn = BTreeMap::new();
        for (l, r) in [
            (1, rect(0, 0, 500, 100)),
            (2, rect(100, -50, 150, 200)),
            (2, rect(300, -50, 380, 200)),
            (3, rect(0, 10, 200, 20)), (3, rect(0, 40, 200, 50)), (3, rect(0, 70, 200, 80)), (3, rect(0, 85, 500, 95)),
        ] {
            drawn.entry((l, 0)).or_default().push(r);
        }
        let m = |x: &[&str]| x.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let d = devices_measured(&st, &drawn, &Texts::new(), 1000.0, &m(&["nx"]), &m(&["LW", "NF"]));
        assert!(d.unsettled.is_empty(), "{d:?}");
        let mut got: Vec<(i32, Vec<(String, f64)>)> = d.found.iter().map(|x| (x.at.x0, x.props.clone())).collect();
        got.sort_by_key(|g| g.0);
        let near = |a: f64, b: f64| (a - b).abs() <= 1e-12 * b.abs().max(1.0);
        let want = [(100, [5e-8, 1e-7, 4.0]), (300, [8e-8, 1e-7, 1.0])];
        assert_eq!(got.len(), 2, "{got:?}");
        for ((x, p), (wx, w)) in got.iter().zip(want) {
            assert_eq!(*x, wx);
            let names: Vec<&str> = p.iter().map(|q| q.0.as_str()).collect();
            assert_eq!(names, ["l", "w", "nfin"]);
            assert!(p.iter().zip(w).all(|(q, v)| near(q.1, v)), "{p:?} vs {w:?}");
        }
        // an option outside the read form: not read, and the run says which
        let d = devices_measured(&st, &drawn, &Texts::new(), 1000.0, &m(&["nx"]), &m(&["BAD"]));
        assert!(d.found.is_empty() && d.unsettled.len() == 1 && d.unsettled[0].contains("options"), "{d:?}");
        // COUNT of an edge layer is not a reading of the form
        let wrong = deck.replace("[nfin = COUNT(FI)]\nBAD", "[nfin = COUNT(LE)]\nBAD").replace("GATE FI OVERLAP ABUT", "GATE LE OVERLAP ABUT");
        std::fs::write(dir.join("w.cal"), wrong).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("w.cal"), &HashMap::new()).unwrap();
        let d = devices_measured(&st, &drawn, &Texts::new(), 1000.0, &m(&["nx"]), &m(&["NF"]));
        assert!(d.unsettled.len() == 1 && d.unsettled[0].contains("COUNT(LE)"), "{d:?}");
    }

    /// Rule: a pin alone on its layer may be drawn as several shapes, the plates of a capacitor with fingers. On one
    /// net they are one pin; on two nets the device is not settled, and is said to be so.
    #[test]
    fn a_pin_of_several_shapes_on_one_net() {
        let deck = "LAYER C 1\nLAYER P 2\nLAYER S 3\nLAYER K 4\nLAYER M 5\nCONNECT M P BY K\nCONNECT S\nDEVICE C(cx) C P S NETLIST\n";
        let dir = std::env::temp_dir().join(format!("deck-dev-fingers-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        let mut drawn: Drawn = BTreeMap::new();
        for (l, r) in [
            (1, rect(0, 0, 500, 100)), (2, rect(100, -50, 150, 200)), (2, rect(300, -50, 350, 200)), (3, rect(0, 0, 500, 100)),
            (4, rect(110, 150, 130, 170)), (4, rect(310, 150, 330, 170)),
        ] {
            drawn.entry((l, 0)).or_default().push(r);
        }
        let d = devices(&st, &drawn, &Texts::new(), 1000.0, &["cx".to_string()]);
        assert!(d.found.is_empty() && d.unsettled.len() == 1 && d.unsettled[0].contains("pin POS: 2 shapes"), "{d:?}");
        drawn.entry((5, 0)).or_default().push(rect(100, 140, 350, 180)); // the strap that joins the fingers
        let d = devices(&st, &drawn, &Texts::new(), 1000.0, &["cx".to_string()]);
        assert!(d.unsettled.is_empty() && d.found.len() == 1 && d.found[0].pins.len() == 2, "{d:?}");
    }

    /// Rule: ENC without ABUT differs from ENC with it only at edges on the outer edge, distance 0, which it leaves
    /// out. A shape across the outer edge is measured where it lies inside; the crossing is no pair.
    #[test]
    fn enclosure_without_abut_runs_where_nothing_touches() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { COPY (ENC A B <= 0.05 OPPOSITE REGION) }\nR2 { COPY (ENC A B < 0.05 ABUT < 90 OPPOSITE REGION) }\n";
        // 40 from the left and right sides, 100 from the others
        let apart = vec![((1, 0), rect(40, 100, 60, 120)), ((2, 0), rect(0, 0, 100, 220))];
        let got = go(deck, &apart);
        assert_eq!(got.iter().map(|g| (g.1.is_none(), g.2)).collect::<Vec<_>>(), [(true, 2), (true, 2)], "{got:?}");
        let touching = vec![((1, 0), rect(0, 100, 60, 120)), ((2, 0), rect(0, 0, 100, 220))];
        let got = go(deck, &touching);
        assert_eq!((got[0].1.clone(), got[0].2), (None, 1), "{got:?}");
        let across = vec![((1, 0), rect(-20, 100, 60, 120)), ((2, 0), rect(0, 0, 100, 220))];
        let got = go(deck, &across);
        assert_eq!(got.iter().map(|g| (g.1.is_none(), g.2)).collect::<Vec<_>>(), [(true, 1), (true, 1)], "{got:?}");
    }

    /// Rule: layer names do not differ by case alone. A word that fits two names is
    /// not guessed.
    #[test]
    fn a_layer_named_in_other_capitals_is_that_layer() {
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(50, 0, 150, 100))];
        let got = go("LAYER RX 1\nLAYER B 2\nR1 { COPY (Rx AND B) }\nR2 { COPY (B NOT rx) }\nR3 { COPY (RX AND B) }\n", &shapes);
        assert_eq!(got.iter().map(|g| (g.1.is_none(), g.2)).collect::<Vec<_>>(), [(true, 1), (true, 1), (true, 1)], "{got:?}");
        let got = go("LAYER RX 1\nLAYER rx 2\nLAYER B 2\nR1 { COPY (Rx AND B) }\n", &shapes);
        assert!(got[0].1.is_some(), "{got:?}");
    }

    /// Rule: HOLES of a hole holding an island of the layer has no settled output. Devices are found under every
    /// reading: one that comes out the same in all is found, one that does not is named as not settled, and a rule
    /// check on such a hole does not run. A hole holding another hole is never an innermost one.
    #[test]
    fn a_device_is_kept_only_when_every_reading_of_an_island_agrees() {
        let read = |deck: &str, shapes: &[Shape]| {
            static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let k = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!("deck-holes-{}-{k}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("d.cal"), deck).unwrap();
            let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
            let mut drawn: Drawn = BTreeMap::new();
            for (k, p) in shapes {
                drawn.entry(*k).or_default().push(p.clone());
            }
            (st, drawn)
        };
        // a ring with an island in its hole, and a plain ring beside it
        let ring = |x: i32| vec![(x, 0), (x + 100, 0), (x + 100, 100), (x, 100), (x, 10), (x + 10, 10), (x + 10, 90), (x + 90, 90), (x + 90, 10), (x, 10)];
        let shapes = vec![
            ((1, 0), ring(0)),
            ((1, 0), rect(40, 40, 60, 60)),
            ((1, 0), ring(200)),
            ((2, 0), rect(20, 20, 30, 30)),
            ((2, 0), rect(220, 20, 230, 30)),
        ];
        let (st, dr) = read(
            "LAYER R 1\nLAYER P 2\nH = HOLES R INNER\nPIN = P NOT (H AND R)\nHD = H INTERACT P\nCONNECT PIN\n\
             DEVICE same P PIN(A)\nDEVICE other HD PIN(A)\nR1 { COPY H }\n",
            &shapes,
        );
        let d = devices(&st, &dr, &Texts::new(), 1000.0, &["same".to_string()]);
        assert_eq!((d.found.len(), d.unsettled.len()), (2, 0), "{d:?}");
        let d = devices(&st, &dr, &Texts::new(), 1000.0, &["other".to_string()]);
        // INNER keeps the hole with the island, and P meets it beside the island: found in both readings
        assert_eq!((d.found.iter().map(|x| x.at.x0).collect::<Vec<_>>(), d.unsettled.len()), (vec![10, 210], 0), "{d:?}");
        // P on the island: in the hole when it is filled, not in it when the island is taken out
        let on: Vec<_> = shapes.iter().cloned().map(|(k, p)| (k, if k == (2, 0) && p == rect(20, 20, 30, 30) { rect(45, 45, 50, 50) } else { p })).collect();
        let (st, dr) = read("LAYER R 1\nLAYER P 2\nH = HOLES R INNER\nHD = H INTERACT P\nCONNECT P\nDEVICE other HD P(A)\nR1 { COPY H }\n", &on);
        let d = devices(&st, &dr, &Texts::new(), 1000.0, &["other".to_string()]);
        assert_eq!(d.found.iter().map(|x| x.at.x0).collect::<Vec<_>>(), [210], "the plain ring's only: {d:?}");
        assert!(d.unsettled.len() == 1 && d.unsettled[0].starts_with("other at (10, 10): depends on how HOLES"), "{d:?}");
        assert!(run(&st, &dr, &Texts::new(), 1000.0, &[]).0[0].not_run.is_some(), "a rule check does not choose");
        // the island is itself a ring: the outer hole holds a hole, so INNER takes the inner one in every reading
        let nested = vec![((1, 0), ring(0)), ((1, 0), vec![(20, 20), (80, 20), (80, 80), (20, 80), (20, 30), (30, 30), (30, 70), (70, 70), (70, 30), (20, 30)]), ((2, 0), rect(40, 40, 50, 50))];
        let (st, dr) = read("LAYER R 1\nLAYER P 2\nH = HOLES R INNER\nHD = H INTERACT P\nCONNECT P\nDEVICE other HD P(A)\n", &nested);
        let d = devices(&st, &dr, &Texts::new(), 1000.0, &["other".to_string()]);
        assert_eq!((d.found.iter().map(|x| x.at.x0).collect::<Vec<_>>(), d.unsettled.len()), (vec![30], 0), "{d:?}");
    }

    /// Rule: the deck's PRECISION is the grid it works on. An edge grown by 0.0004 on a layout of 0.001 steps is there
    /// on the deck's grid of 0.0001; the layout already as fine stays, two different values are refused.
    #[test]
    fn a_layout_is_brought_to_the_decks_grid() {
        use crate::layout::gds::{Cell, Element, Library};
        let read = |deck: &str, n: usize| {
            let dir = std::env::temp_dir().join(format!("deck-grid-{}-{n}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("d.cal"), deck).unwrap();
            crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap().0
        };
        let lib = || Library {
            cells: vec![Cell { name: "T".into(), elements: vec![Element::Boundary { layer: 1, datatype: 0, pts: rect(0, 0, 100, 50) }] }],
            ..Default::default()
        };
        let rule = "LAYER A 1\nR1 { AREA (EXPAND EDGE A INSIDE BY 0.0004) < 0.0002 }\n";
        for (n, (head, k, found)) in [("PRECISION 10000\n", 10, 1), ("PRECISION 1000\n", 1, 0), ("", 1, 0)].into_iter().enumerate() {
            let (st, mut l) = (read(&format!("{head}{rule}"), n), lib());
            assert_eq!(to_deck_grid(&st, &mut l), Ok(k));
            let got = run(&st, &drawn_of(&l.cells[0].elements), &Texts::new(), 1e-6 / l.db_unit, &[]).0;
            assert_eq!((got[0].not_run.clone(), got[0].markers.len()), (None, found), "{head}");
        }
        assert!(to_deck_grid(&read("PRECISION 10000\nPRECISION 2000\n", 9), &mut lib()).is_err());
    }

    /// Rule: a DEVICE pin may be quoted, or have no name; then its place in a built-in element names it. A list of
    /// swappable pins and the auxiliary layers end the pins. A model with no statement to read is reported.
    #[test]
    fn device_statement_forms() {
        let pins = |line: &str| -> Option<(String, Vec<String>)> {
            static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let k = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!("deck-devform-{}-{k}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("d.cal"), format!("LAYER A 1\n{line}\n")).unwrap();
            let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
            let d = st.iter().find_map(|s| if let Stmt::Plain { toks, .. } = s { device_rule(toks) } else { None })?;
            Some((d.model, d.pins.iter().map(|(l, p)| format!("{l}={p}")).collect()))
        };
        let want = |m: &str, p: &[&str]| Some((m.to_string(), p.iter().map(|x| x.to_string()).collect::<Vec<_>>()));
        assert_eq!(pins("DEVICE fz S A(\"in\") B(\"out\") NETLIST ELEMENT \"X\""), want("fz", &["A=in", "B=out"]));
        assert_eq!(pins("DEVICE ln S A('va') B('vb') (va vb) <X1> <X2> NETLIST"), want("ln", &["A=va", "B=vb"]));
        assert_eq!(pins("DEVICE C(cx) S G D W(SUB) <P> NETLIST ELEMENT \"X\""), want("cx", &["G=POS", "D=NEG", "W=SUB"]));
        assert_eq!(pins("DEVICE Q(qx) S K B E <P> CMACRO F P"), want("qx", &["K=C", "B=B", "E=E"]));
        assert_eq!(pins("DEVICE D(dx) S P N NETLIST ELEMENT \"X\""), want("dx", &["P=POS", "N=NEG"]));
        assert_eq!(pins("DEVICE zz S P N <X>"), want("zz", &["P=P", "N=N"]));
        assert_eq!(pins("DEVICE MN(nx) S P(G) D(S) D(D) W(B) [PROPERTY W]"), want("nx", &["P=G", "D=S", "D=D", "W=B"]));
    }

    /// Rule: statements alike but for an auxiliary layer are variants of one device: a seed is the variant whose
    /// auxiliary layers it meets, once; under none of them it is not settled.
    #[test]
    fn an_auxiliary_layer_tells_variants_apart() {
        let deck = "LAYER RES 1\nLAYER SD 2\nLAYER THIN 3\nLAYER THICK 4\nCONNECT SD\n\
                    DEVICE R(rx) RES SD(A) SD(B) (A B) <RES> <THIN> NETLIST ELEMENT \"X\"\nDEVICE R(rx) RES SD(A) SD(B) (A B) <RES> <THICK>\n";
        let dir = std::env::temp_dir().join(format!("deck-aux-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        for (aux, found, unsettled) in [(vec![3], 1, 0), (vec![4], 1, 0), (vec![], 0, 1)] {
            let mut drawn = Drawn::new();
            let mut put = |l: i16, r: Vec<(i32, i32)>| drawn.entry((l, 0)).or_default().push(r);
            put(1, rect(0, 0, 100, 100));
            put(2, rect(-50, 0, 0, 100));
            put(2, rect(100, 0, 150, 100));
            for l in aux {
                put(l, rect(-200, -200, 300, 300));
            }
            let d = devices(&st, &drawn, &Texts::new(), 1000.0, &["rx".to_string()]);
            assert_eq!((d.found.len(), d.unsettled.len()), (found, unsettled), "{d:?}");
        }
    }

    /// Rule (ESD clamps, one DEVICE statement per gate oxide, each with its own gate layer): a seed is the statement
    /// whose pins it has; the others say nothing about it. Having the pins of none, it is listed once.
    #[test]
    fn a_pin_layer_tells_variants_apart() {
        let deck = "LAYER G 1\nLAYER SD 2\nLAYER THIN 3\nLAYER THICK 4\nGT = G INTERACT THIN\nGK = G INTERACT THICK\nCONNECT SD\nCONNECT GT\nCONNECT GK\n\
                    DEVICE esd G GT(g) SD(s) SD(d) <THIN>\nDEVICE esd G GK(g) SD(s) SD(d) <THICK>\n";
        let dir = std::env::temp_dir().join(format!("deck-pinvar-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a temporary folder");
        std::fs::write(dir.join("d.cal"), deck).expect("the deck written");
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).expect("the deck read");
        for (oxide, found, unsettled) in [(Some(3), 1, 0), (Some(4), 1, 0), (None, 0, 1)] {
            let mut drawn = Drawn::new();
            for (l, x0, x1) in [(1, 0, 100), (2, -50, 0), (2, 100, 150)] {
                drawn.entry((l, 0)).or_default().push(rect(x0, 0, x1, 100));
            }
            if let Some(l) = oxide {
                drawn.entry((l, 0)).or_default().push(rect(-200, -200, 300, 300));
            }
            let d = devices(&st, &drawn, &Texts::new(), 1000.0, &["esd".to_string()]);
            assert_eq!((d.found.len(), d.unsettled.len()), (found, unsettled), "{d:?}");
        }
    }

    /// Rule: DFM PROPERTY with OVERLAP ABUT ALSO MULTI and assignments only gives its first layer's polygons, those
    /// meeting no secondary included (ALSO). With a limit, without ALSO, or with a division in a block it is not read.
    #[test]
    fn dfm_property_that_only_annotates_is_its_first_layer() {
        let deck = "LAYER A 1\nLAYER B 2\nP = DFM PROPERTY B A OVERLAP ABUT ALSO MULTI [n = COUNT(A)]\n\
                    R1 { DFM PROPERTY A P OVERLAP ABUT ALSO MULTI [nfin = PROPERTY(P,n)] }\n\
                    R2 { DFM PROPERTY A B OVERLAP ABUT ALSO MULTI [n = COUNT(B)] > 0 }\n\
                    R3 { DFM PROPERTY A B OVERLAP ABUT MULTI [n = COUNT(B)] }\n\
                    R4 { DFM PROPERTY A B OVERLAP ABUT ALSO MULTI [n = AREA(A)/AREA(B)] }\n";
        let got = go(deck, &[((1, 0), rect(0, 0, 100, 100)), ((1, 0), rect(500, 0, 600, 100)), ((2, 0), rect(50, 50, 80, 80))]);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 2)], "{got:?}");
    }

    /// Rule: an auxiliary layer this reader cannot read stops a device only where another statement has the same seed.
    #[test]
    fn an_unread_auxiliary_layer_of_the_only_statement() {
        let one = "LAYER RES 1\nLAYER SD 2\nODD = DFM NOSUCH RES\nCONNECT SD\nDEVICE R(rx) RES SD(A) SD(B) (A B) <ODD>\n";
        let dir = std::env::temp_dir().join(format!("deck-aux1-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (more, found, unsettled) in [("", 1, 0), ("DEVICE R(ry) RES SD(A) SD(B) (A B) <SD>\n", 0, 1)] {
            std::fs::write(dir.join("d.cal"), format!("{one}{more}")).unwrap();
            let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
            let mut drawn = Drawn::new();
            for (l, x0, x1) in [(1, 0, 100), (2, -50, 0), (2, 100, 150)] {
                drawn.entry((l, 0)).or_default().push(rect(x0, 0, x1, 100));
            }
            let d = devices(&st, &drawn, &Texts::new(), 1000.0, &["rx".to_string()]);
            assert_eq!((d.found.len(), d.unsettled.len()), (found, unsettled), "{d:?}");
        }
    }

    /// Rule: each polygon of a DEVICE seed is one device; a pin is the shape of its layer that meets the seed, with that
    /// shape's net; source and drain on one layer are the two shapes beside the gate. Two gates in a row over one
    /// active: the middle shape is on both devices. A seed with one side missing is listed, not given.
    #[test]
    fn devices_and_the_nets_of_their_pins() {
        let deck = "LAYER AA 1\nLAYER PO 2\nLAYER CT 3\nLAYER M 4\nLAYER WELL 5\n\
                    GATE = AA AND PO\nSD = AA NOT PO\nCONNECT M PO SD BY CT\nCONNECT WELL\n\
                    DEVICE MN(nx) GATE PO(G) SD(S) SD(D) WELL(B) [PROPERTY W\n W = AREA(GATE)]\nDEVICE MP(px) GATE PO(G) SD(S)\n";
        let dir = std::env::temp_dir().join(format!("deck-dev-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        let mut drawn: Drawn = BTreeMap::new();
        for (l, r) in [
            (5, rect(-100, -100, 2000, 400)),
            (1, rect(0, 0, 500, 100)), (2, rect(100, -50, 150, 200)), (2, rect(300, -50, 350, 200)),
            // the first gate's poly and the right side: one net through contacts and metal
            (3, rect(110, 150, 130, 170)), (3, rect(400, 40, 420, 60)), (4, rect(100, 150, 450, 170)), (4, rect(400, 30, 450, 170)),
            // a gate at the end of its active: one side only
            (1, rect(1000, 0, 1150, 100)), (2, rect(1100, -50, 1150, 200)),
        ] {
            drawn.entry((l, 0)).or_default().push(r);
        }
        let d = devices(&st, &drawn, &Texts::new(), 1000.0, &["NX".to_string()]);
        assert_eq!(d.found.len(), 3, "{d:?}");
        let net = |i: usize, p: &str| d.found[i].pins.iter().find(|x| x.0 == p).unwrap().1;
        assert_eq!(net(0, "D"), net(1, "S"), "the shape between the gates");
        assert_eq!(net(0, "G"), net(1, "D"), "joined through metal");
        assert_ne!(net(0, "S"), net(0, "D"));
        assert_ne!(net(0, "G"), net(1, "G"));
        assert_eq!(net(0, "B"), net(1, "B"));
        assert_eq!(net(2, "S"), net(2, "D"), "one shape beside the gate is both sides");
        assert!(d.unsettled.is_empty() && d.left_out.is_empty(), "{d:?}");
        let d = devices(&st, &drawn, &Texts::new(), 1000.0, &["nx".to_string(), "absent".to_string()]);
        assert!(d.unsettled.len() == 1 && d.unsettled[0].starts_with("absent: the deck has no DEVICE"), "{d:?}");
        // ATTACH: a label names the net it is on; two names on a net, or a name on two nets, are reported
        let lab = deck.replace("CONNECT WELL\n", "CONNECT WELL\nLAYER MAP 4 TEXTTYPE == 9 40\nLAYER MT 40\nMN = MT\nATTACH MN M\n");
        std::fs::write(dir.join("t.cal"), lab).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("t.cal"), &HashMap::new()).unwrap();
        let on = |v: &[(i32, i32, &str)]| -> Texts { [((4, 9), v.iter().map(|t| (t.0, t.1, t.2.to_string())).collect())].into() };
        let d = devices(&st, &drawn, &on(&[(105, 160, "X")]), 1000.0, &["nx".to_string()]);
        assert_eq!(d.labels.get(&d.found[0].pins[0].1), Some(&"X".to_string()), "{d:?}");
        assert!(d.unsettled.is_empty(), "{d:?}");
        let d = devices(&st, &drawn, &on(&[(105, 160, "X"), (440, 50, "Y")]), 1000.0, &["nx".to_string()]);
        assert!(d.unsettled.len() == 1 && d.unsettled[0].contains("a short"), "{d:?}");
        // every label of the net is kept, and the conflict is also given apart, for a check that labels many pins
        let n = d.found[0].pins[0].1;
        assert_eq!(d.named.get(&n).map(|s| s.iter().map(String::as_str).collect::<Vec<_>>()), Some(vec!["X", "Y"]), "{d:?}");
        assert_eq!(d.label_conflicts, d.unsettled, "{d:?}");
        // no device model asked for: the connectivity and its labels alone
        let d = devices(&st, &drawn, &on(&[(105, 160, "X"), (440, 50, "Y")]), 1000.0, &[]);
        assert!(d.found.is_empty() && d.named.values().any(|s| s.len() == 2), "{d:?}");
        // CONNECT a b joins shapes sharing a length of side, not a corner: the gate and the poly beside it
        let side = "LAYER A 1\nLAYER B 2\nLAYER S 3\nCONNECT A B\nDEVICE D(d) S A(P) B(Q)\n";
        std::fs::write(dir.join("a.cal"), side).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("a.cal"), &HashMap::new()).unwrap();
        for (b, one) in [(rect(10, 0, 20, 10), true), (rect(10, 10, 20, 20), false)] {
            let dr: Drawn = [((1, 0), vec![rect(0, 0, 10, 10)]), ((2, 0), vec![b]), ((3, 0), vec![rect(0, 0, 20, 20)])].into();
            let d = devices(&st, &dr, &Texts::new(), 1000.0, &["d".to_string()]);
            assert_eq!(d.found[0].pins[0].1 == d.found[0].pins[1].1, one, "{d:?}");
        }
        // the well tied by SCONNECT: the body is on the tap's net; two taps on two nets stay two nets and are reported
        let soft = deck.replace("CONNECT WELL\n", "LAYER TAP 6\nCONNECT M TAP BY CT\nSCONNECT TAP WELL\n");
        std::fs::write(dir.join("s.cal"), soft).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("s.cal"), &HashMap::new()).unwrap();
        // a tap under the metal that carries the first gate's net
        drawn.entry((6, 0)).or_default().push(rect(200, 150, 220, 170));
        drawn.entry((3, 0)).or_default().push(rect(205, 155, 215, 165));
        let d = devices(&st, &drawn, &Texts::new(), 1000.0, &["nx".to_string()]);
        assert!(d.unsettled.is_empty(), "{d:?}");
        assert_eq!(d.found[0].pins[3].1, d.found[0].pins[0].1, "the body is on the tap's net: {d:?}");
        drawn.entry((6, 0)).or_default().push(rect(800, 300, 820, 320));
        let d = devices(&st, &drawn, &Texts::new(), 1000.0, &["nx".to_string()]);
        assert!(d.unsettled.len() == 1 && d.unsettled[0].contains("reached by 2 nets"), "{d:?}");
    }

    /// Rule: HOLES INNER before the layer is HOLES after it (an open C has none, a ring one). A box around a label: no
    /// label of that text, none; with one, or any label where the text is a variable not read, the form does not run.
    #[test]
    fn holes_and_boxes_around_labels_where_there_are_none() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER MAP 1 TEXTTYPE 5 20\nLAYER T 20\n\
                    R1 { HOLES INNER A }\nR2 { HOLES INNER B }\nR3 { EXPAND TEXT \"7\" T BY 0.01 }\nR4 { EXPAND TEXT \"vdd\" T BY 0.01 }\n\
                    VARIABLE W \"x\"\nLAYER U 1\nLAYER V 2\nR5 { EXPAND TEXT W U BY 0.01 }\nR6 { EXPAND TEXT W V BY 0.01 }\n";
        let dir = std::env::temp_dir().join(format!("deck-holes-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        let c = [rect(0, 0, 100, 10), rect(0, 90, 100, 100), rect(0, 10, 10, 90)];
        let mut drawn: Drawn = BTreeMap::new();
        drawn.insert((1, 0), c.to_vec());
        drawn.insert((2, 0), c.iter().cloned().chain([rect(90, 10, 100, 90)]).collect());
        let texts: Texts = [((1, 5), vec![(5, 5, "VDD".to_string())])].into();
        let got = run(&st, &drawn, &texts, 1000.0, &[]).0;
        assert_eq!(got.iter().map(|g| (g.not_run.is_none(), g.markers.len())).collect::<Vec<_>>(), [(true, 0), (true, 1), (true, 0), (false, 0), (true, 0), (true, 0)], "{got:?}");
    }

    /// Rule: VERTEX keeps the polygons with that many corners, counted on the merged polygon (two boxes that share a
    /// side are one rectangle); a polygon with a hole does not run.
    #[test]
    fn vertex_counts_the_merged_polygons_corners() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { VERTEX A == 4 }\nR2 { VERTEX A == 6 }\nR3 { VERTEX A > 4 <= 8 }\nR4 { VERTEX B == 4 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 20)), ((1, 0), rect(0, 20, 20, 100)), ((1, 0), rect(300, 0, 350, 50)), ((1, 0), rect(350, 0, 400, 50)),
            ((1, 0), rect(500, 0, 600, 20)), ((1, 0), rect(540, 20, 560, 90)),
            ((2, 0), rect(0, 0, 100, 10)), ((2, 0), rect(0, 90, 100, 100)), ((2, 0), rect(0, 10, 10, 90)), ((2, 0), rect(90, 10, 100, 90)),
        ];
        let got = go(deck, &shapes);
        assert_eq!(got.iter().map(|g| (g.1.is_none(), g.2)).collect::<Vec<_>>(), [(true, 1), (true, 1), (true, 2), (false, 0)], "{got:?}");
    }

    /// Rule: EXTENTS CENTERS puts a square of the given side at the centre of each polygon's box, for any polygon
    /// (here an L and a bar); one that cannot be centred on the grid does not run.
    #[test]
    fn extents_centers_marks_each_polygons_middle() {
        let deck = "LAYER A 1\nLAYER M 2\nLAYER B 3\nR1 { EXTENTS A CENTERS 0.01 }\nR2 { (EXTENTS A CENTERS 0.01) NOT M }\n\
                    R3 { M NOT (EXTENTS A CENTERS 0.01) }\nR4 { EXTENTS B CENTERS 0.01 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 20)), ((1, 0), rect(0, 20, 20, 100)), ((1, 0), rect(300, 0, 400, 50)),
            ((2, 0), rect(45, 45, 55, 55)), ((2, 0), rect(345, 20, 355, 30)), ((3, 0), rect(0, 0, 101, 100)),
        ];
        let got = go(deck, &shapes);
        assert_eq!(got.iter().map(|g| (g.1.is_none(), g.2)).collect::<Vec<_>>(), [(true, 2), (true, 0), (true, 0), (false, 0)], "{got:?}");
    }

    /// Rule (interpretation): MERGE BY a negative distance keeps the merged polygons, narrower than the
    /// distance or not.
    #[test]
    fn merge_by_a_negative_distance_is_the_merged_layer() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { MERGE A BY -1 }\nR2 { (MERGE A BY -1) XOR A }\nR3 { MERGE B BY -1 }\nR4 { (MERGE B BY -1) XOR B }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 21, 100)), ((1, 0), rect(100, 0, 200, 100)), ((2, 0), rect(0, 0, 100, 100)), ((2, 0), rect(100, 0, 200, 50)),
        ];
        let got = go(deck, &shapes);
        assert_eq!(got.iter().map(|g| (g.1.is_none(), g.2)).collect::<Vec<_>>(), [(true, 2), (true, 0), (true, 1), (true, 0)], "{got:?}");
    }

    /// Rule: an expression nested deeply is computed once per level, not once per way its operand is asked for: 24
    /// levels finish at once (three ways each, 3^24 steps, before). It runs on a thread with the stack deck-check
    /// itself has (the main thread's 8 MB: evaluation is single-threaded), not a test thread's 2 MB, on which a
    /// debug build's frames for 24 levels sit at the limit and any new local in the evaluator tips them over.
    #[test]
    fn deep_nesting_is_not_exponential() {
        let run = || {
            let mut e = "A".to_string();
            for k in 0..24 {
                e = format!("({e} {} B)", if k % 2 == 0 { "NOT INTERACT" } else { "OR" });
            }
            let got = go(&format!("LAYER A 1\nLAYER B 2\nR1 {{ {e} }}\n"), &[((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(500, 0, 600, 100))]);
            assert_eq!(got.iter().map(|g| (g.1.is_none(), g.2)).collect::<Vec<_>>(), [(true, 2)], "{got:?}");
        };
        std::thread::Builder::new().stack_size(8 << 20).spawn(run).expect("a thread").join().expect("the check passes");
    }

    /// Rule: PUSH changes where shapes sit in the hierarchy and not the shapes: on a flat layout it is the layer.
    #[test]
    fn push_keeps_the_shapes() {
        let deck = "LAYER A 1\nLAYER B 2\nP = PUSH A\nQ = PUSH A LOCATE B\nR1 { P XOR A }\nR2 { Q XOR A }\nR3 { COPY Q }\n";
        let got = go(deck, &[((1, 0), rect(0, 0, 100, 20)), ((2, 0), rect(0, 0, 10, 10))]);
        assert_eq!(got.iter().map(|g| (g.1.is_none(), g.2)).collect::<Vec<_>>(), [(true, 0), (true, 0), (true, 1)], "{got:?}");
    }

    /// Rule: DFM COPY puts the shapes of all its layers on one layer; EXTENT is the box of the whole layout, a layer
    /// the deck does not name included.
    #[test]
    fn dfm_copy_of_layers_and_the_extent() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\n\
                    R1 { DFM COPY A B }\nR2 { C INTERACT (DFM COPY A B) }\nR3 { C NOT INTERACT (DFM COPY A B) }\n\
                    R4 { EXTENT }\nE = EXTENT\nR5 { C NOT INSIDE E }\nR6 { E NOT INTERACT C }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(500, 0, 600, 100)), ((3, 0), rect(50, 50, 80, 80)),
            ((3, 0), rect(550, 50, 580, 80)), ((3, 0), rect(300, 0, 400, 100)), ((77, 0), rect(5000, 5000, 5100, 5100)),
        ];
        let got = go(deck, &shapes);
        assert_eq!(
            got.iter().map(|g| (g.0.as_str(), g.1.is_none(), g.2)).collect::<Vec<_>>(),
            [("R1", true, 2), ("R2", true, 2), ("R3", true, 1), ("R4", true, 1), ("R5", true, 0), ("R6", true, 0)],
            "{got:?}"
        );
    }

    /// Rule (POLYres_W_1 `(DFM PROPERTY Y1 L1 W1 OVERLAP ABUT ALSO [SQUARES = LENGTH(L1)/LENGTH(W1)] < 1) NOT INSIDE
    /// NODRC`): DFM PROPERTY's output is polygons of its first layer carrying the computed properties, so with
    /// that layer empty there is none whatever the property; with a polygon it stays not run (question 17).
    #[test]
    fn dfm_property_on_an_empty_first_layer() {
        let deck = "LAYER Y 1\nLAYER L 2\nLAYER W 3\nLAYER N 4\n\
                    R1 { (DFM PROPERTY Y L W OVERLAP ABUT ALSO [SQUARES = LENGTH(L)/LENGTH(W)] < 1) NOT INSIDE N }\n\
                    R2 { DFM PROPERTY L Y W OVERLAP ABUT ALSO [SQUARES = LENGTH(Y)/LENGTH(W)] < 1 }\n";
        let shapes = vec![((2, 0), rect(0, 0, 1000, 100)), ((3, 0), rect(0, 0, 90, 1000))];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 0)], "{got:?}");
        let why = |n: &str| got.iter().find(|g| g.0 == n).and_then(|g| g.1.clone()).unwrap_or_default();
        assert!(why("R2").contains("DFM PROPERTY"), "{got:?}");
    }

    /// Rule (`<= d` with OPPOSITE at an angle): an opposite pair of 45-degree edges is not a whole number of units
    /// apart (here 200 / sqrt 2 = 141.42), so `<= d` is not `< d + 1 unit`: at 0.141 the pair is out, at 0.142 in.
    /// (The rewrite to `< d + 1` held only on orthogonal shapes; the inclusive limit holds at any angle.)
    #[test]
    fn at_most_with_opposite_at_an_angle() {
        let deck = "LAYER A 1\nR1 { EXT A <= 0.141 OPPOSITE SINGULAR }\nR2 { EXT A <= 0.142 OPPOSITE SINGULAR }\n";
        let shapes = vec![
            ((1, 0), vec![(0, 0), (1000, 1000), (900, 1100), (-100, 100)]),
            ((1, 0), vec![(-200, 200), (800, 1200), (700, 1300), (-300, 300)]),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 0), ("R2", 1)], "{got:?}");
    }

    /// Rule (PO_S_3 `X = (AA AND PO) COIN EDGE PO`, `EXT X < 0.13 ABUT < 90 REGION`; GATE_W_015 `INT (AA INSIDE EDGE
    /// PO) < 0.15 REGION OPPOSITE`): an edge layer's edges keep the side of the shape they came from (the solid on
    /// their left), so EXT measures from their outside and INT from their inside, as for angled edge layers. Two
    /// gates 50 apart on one AA: one EXT pair; each gate 200 wide: two INT pairs under 0.25, none under 0.15. ENC with
    /// an edge layer runs since (see `enc_of_an_inner_edge_layer`).
    #[test]
    fn checks_on_an_orthogonal_edge_layer() {
        let deck = "LAYER A 1\nLAYER P 2\nX = (A AND P) COIN EDGE P\nGW = A INSIDE EDGE P\n\
                    R1 { EXT X < 0.1 ABUT < 90 REGION }\nR2 { EXT X < 0.05 ABUT < 90 REGION }\nR3 { INT GW < 0.25 REGION OPPOSITE }\n\
                    R4 { INT GW < 0.15 REGION OPPOSITE }\nR5 { AREA (EXT X < 0.1 ABUT < 90 REGION) == 0.01 }\nR6 { ENC X A < 0.1 ABUT < 90 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 1000, 200)),
            ((2, 0), rect(100, -100, 200, 300)),
            ((2, 0), rect(250, -100, 350, 300)),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        // R6 (since ENC of an inner edge layer runs): X's edges lie inside A, the nearest A edge 100 away
        assert_eq!(ran, [("R1", 1), ("R2", 0), ("R3", 2), ("R4", 0), ("R5", 1), ("R6", 0)], "{got:?}");
    }

    /// Rule (NP_EN_1 `X = ((AA NOT SDNNR) NOT COIN EDGE PACT) NOT COIN EDGE SDP`, `ENC X SDN < 0.02 ABUT<90 REGION`):
    /// an inner edge layer keeps the side of the shape it came from, so ENC measures from its outside to the outer
    /// layer's inside, only for the edges the layer still holds. A 1000 x 200 shape 50 inside B on the right, 150
    /// above and below, its left edge removed: one pair under 0.1, three under 0.2. Where an inner edge lies outside
    /// the outer layer it is not run (the polygon reading's distance-0 meeting has no bare-edge counterpart).
    #[test]
    fn enc_of_an_inner_edge_layer() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nLAYER D 4\nLAYER E 5\nX = A NOT COIN EDGE C\nY = D NOT COIN EDGE C\n\
                    R1 { ENC X B < 0.1 ABUT<90 OPPOSITE REGION }\nR2 { ENC X B < 0.2 ABUT<90 }\nR3 { ENC Y E < 0.2 ABUT<90 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 1000, 200)),
            ((2, 0), rect(-50, -150, 1050, 350)),
            ((3, 0), rect(-100, 0, 0, 200)),
            ((4, 0), rect(3000, 0, 3200, 200)),
            ((5, 0), rect(3100, -100, 3500, 300)),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(ran, [("R1", 1), ("R2", 3)], "{got:?}");
        let why = |n: &str| got.iter().find(|g| g.0 == n).and_then(|g| g.1.clone()).unwrap_or_default();
        assert!(why("R3").contains("inner edge outside"), "{got:?}");
    }

    /// Rule (CT_EN_2b `X = RECTANGLE ENC (CT INTERACT AA) AA ...`, `A = ENC [X] AA < 0.03 OPPOSITE`, `D2 = INT A < 0.01
    /// ABUT==90 INTERSECTING ONLY REGION`): the bracketed operand's measured edge parts are the output, so with that
    /// operand empty (no contact in AA) the output is empty and so is everything built on it.
    #[test]
    fn bracket_output_of_an_empty_operand() {
        let deck = "LAYER C 1\nLAYER A 2\n\
                    R1 { X = RECTANGLE ENC (C INTERACT A) A ABUT<90 OUTSIDE ALSO GOOD 0.015 OPPOSITE 0.03 OPPOSITE 0.015 OPPOSITE 0.03 OPPOSITE\n\
                    Y = ENC [X] A < 0.03 OPPOSITE\nINT Y < 0.01 ABUT==90 INTERSECTING ONLY REGION }\n\
                    R2 { ENC [A] A < 0.03 OPPOSITE }\n";
        let shapes = vec![((2, 0), rect(0, 0, 1000, 1000))];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        // R2: A's edges lie on themselves, distance 0, which only ABUT takes in
        assert_eq!(ran, [("R1", 0), ("R2", 0)], "{got:?}");
    }

    #[test]
    fn at_most_with_opposite() {
        let deck = "LAYER A 1\nR1 { EXT A <= 0.1 OPPOSITE REGION }\nR2 { EXT A < 0.1 OPPOSITE REGION }\nR3 { EXT A <= 0.099 OPPOSITE }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((1, 0), rect(200, 0, 300, 100))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(0), Some(0)], "{r:?}");
    }

    /// Rule: SIZE ... UNDEROVER sizes under then over by the amount (a part narrower than twice it goes);
    /// OVERUNDER over then under (a gap narrower than twice it fills). A 100-wide bar with a 30-wide tab, and two
    /// bars 30 apart.
    #[test]
    fn size_underover() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { AREA (SIZE A BY 0.02 UNDEROVER) < 0.0301 }\nR2 { (SIZE A BY 0.02 UNDEROVER) NOT A }\n\
                    R3 { SIZE B BY 0.02 OVERUNDER }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 300)),
            ((1, 0), rect(100, 100, 300, 130)),
            ((2, 0), rect(1000, 0, 1100, 100)),
            ((2, 0), rect(1130, 0, 1230, 100)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        // R1: the tab goes, the bar (0.03 um2) stays; R3: the 30 gap fills, one polygon
        assert_eq!(c, [Some(1), Some(0), Some(1)], "{r:?}");
    }

    /// Rule: a range `> 0 < b` keeps the pairs under b over 0, ABUT > 0 < 90 adding no pair. Run only where
    /// shielding cannot change zero/nonzero: no lower bound over 0, no touching shapes. Bars 50 and 150 apart; a
    /// third pair abutting makes R4 not run.
    #[test]
    fn check_ranges() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nR1 { EXT A B > 0 < 0.2 ABUT > 0 < 90 SINGULAR REGION }\nR2 { EXT A B < 0.2 ABUT < 90 SINGULAR }\n\
                    R3 { EXT A B > 0.1 < 0.2 ABUT > 0 < 90 SINGULAR }\nR4 { EXT A C > 0 < 0.2 ABUT > 0 < 90 SINGULAR }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(150, 0, 250, 100)),
            ((1, 0), rect(0, 1000, 100, 1100)),
            ((2, 0), rect(250, 1000, 350, 1100)),
            ((3, 0), rect(100, 0, 120, 100)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(2), Some(2), None, None], "{r:?}");
    }

    /// Rule (DG_EX_2: DG extension on NW, extension 0 allowed, `ENC NW DG > 0 < 0.47 ABUT>0<90 SINGULAR REGION`):
    /// an inner edge on the outer edge has extension 0, which the range `> 0` drops. Run where measuring through
    /// a shape and not doing so give the same verdict (R1: nothing beyond the touching edge; R2: B's other side
    /// 300 away, past the limit); not run where a pair behind the touching edge decides it (R3: a second B shape
    /// beyond a 10 gap, its far side 50 from A, question 21).
    #[test]
    fn enc_range_with_an_inner_edge_on_the_outer_edge() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nLAYER D 4\nLAYER E 5\n\
                    R1 { ENC A B > 0 < 0.2 ABUT>0<90 SINGULAR REGION }\nR2 { ENC C D > 0 < 0.2 ABUT>0<90 SINGULAR REGION }\n\
                    R3 { ENC A E > 0 < 0.2 ABUT>0<90 SINGULAR REGION }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(-300, -300, 100, 400)),
            ((3, 0), rect(0, 1000, 100, 1100)),
            ((4, 0), rect(-300, 950, 100, 1400)),
            ((5, 0), rect(-300, -300, 100, 400)),
            ((5, 0), rect(110, -300, 150, 400)),
        ];
        let r = go(deck, &shapes);
        assert_eq!(r[0], ("R1".into(), None, 0), "{r:?}");
        // C's bottom edge 50 above D's bottom edge: one pair in range
        assert_eq!(r[1], ("R2".into(), None, 1), "{r:?}");
        assert!(r[2].1.as_deref().is_some_and(|w| w.contains("behind")), "{r:?}");
    }

    /// Rule (ACT_D_2: AA density inside the dummy block area sized up 2.5 um, `DENSITY AA < 0.10 WINDOW 20 STEP 10
    /// BACKUP INSIDE OF LAYER X1`): with no dummy block there is no area to window, so no window and no result.
    #[test]
    fn density_inside_of_an_empty_layer() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { X1 = B SIZE BY 2.5\nDENSITY A < 0.10 WINDOW 20 STEP 10 BACKUP INSIDE OF LAYER X1 PRINT d.log }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100))];
        let r = go(deck, &shapes);
        assert_eq!(r[0], ("R1".into(), None, 0), "{r:?}");
    }

    /// Rule: CMACRO runs the macro's body with its parameters replaced by the arguments; CORNER FILL adds
    /// nothing where no two expanded edges meet, and fills the corners where they do (one ring around A). Invented
    /// macro.
    #[test]
    fn cmacro_and_corner_fill() {
        let deck = "LAYER A 1\nLAYER B 2\nDMACRO M_W LAY_X LAY_Y D_V {\n E1 = LAY_X INSIDE EDGE LAY_Y\n F1 = EXPAND EDGE E1 OUTSIDE BY D_V CORNER FILL\n F1 NOT LAY_Y\n}\n\
                    R1 { CMACRO M_W A B 0.01 }\nR2 { E2 = A INSIDE EDGE A\nEXPAND EDGE (A COIN EDGE A) OUTSIDE BY 0.01 CORNER FILL }\n";
        // A crosses B: two edges of A inside B, apart; expanded out of A they stay inside B, so nothing is left
        let shapes = vec![((1, 0), rect(100, 0, 200, 300)), ((2, 0), rect(0, 100, 300, 200))];
        let r = go(deck, &shapes);
        assert_eq!(r[0], ("R1".into(), None, 0), "{r:?}");
        assert_eq!(r[1], ("R2".into(), None, 1), "{r:?}");
    }

    /// Rule: DENSITY keeps the windows whose share of L meets the constraint. A 1 x 1 layout (a box on B), L
    /// filling its left 0.3: whole-boundary density 0.3; windows of 0.5 stepped 0.25 (BACKUP) start at 0, 0.25,
    /// 0.5 in x, with L shares 0.6, 0.1, 0; INSIDE OF LAYER takes one rectangle; a window past the boundary
    /// without BACKUP is not run.
    #[test]
    fn density_windows() {
        let deck = "LAYER L 1\nLAYER B 2\nR1 { DENSITY L < 0.31 PRINT r1.log }\nR2 { DENSITY L < 0.29 }\n\
                    R3 { DENSITY L < 0.2 WINDOW 0.5 STEP 0.25 BACKUP PRINT r3.log }\n\
                    R4 { DENSITY L > 0.5 WINDOW 0.5 STEP 0.25 BACKUP INSIDE OF LAYER B }\n\
                    R5 { DENSITY L < 0.2 WINDOW 0.4 STEP 0.4 }\nR6 { DENSITY L < 0.2 WINDOW 0.5 STEP 0.5 }\n";
        let shapes = vec![((2, 0), rect(0, 0, 1000, 1000)), ((1, 0), rect(0, 0, 300, 1000))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        // R3: x starts 0.25 and 0.5 fail, merged per row into one region; R6: windows at 0.5 hold none of L
        assert_eq!(c, [Some(1), Some(0), Some(1), Some(1), None, Some(1)], "{r:?}");
    }

    /// Rule: with BY POLYGON each polygon of the boundary layer has its own windows. Two boxes of 1 x 1 on B; L fills the
    /// left 0.3 of the first and nothing of the second, X lies on the second's top right corner.
    #[test]
    fn density_by_polygon() {
        let win = "WINDOW 0.5 STEP 0.25 BACKUP INSIDE OF LAYER B BY POLYGON";
        let deck = format!(
            "LAYER L 1\nLAYER B 2\nLAYER X 3\nLAYER N 4\n\
             R0 {{ DENSITY L > 0.59 {win} }}\nR1 {{ DENSITY L > 0.6 {win} }}\nR2 {{ DENSITY L < 0.05 {win} }}\n\
             R3 {{ DENSITY L > 59/100.0 WINDOW 0.5 STEP 0.5/2.0 INSIDE OF LAYER (B WITH WIDTH >= 0.5) BY POLYGON BACKUP }}\n\
             R4 {{ DENSITY L B X [(AREA(L) / (!AREA(X) * AREA(B))) + ~((AREA(B) / 0.25) - 0.5)] < 0.05 {win} }}\n\
             R5 {{ DENSITY L B X [(AREA(L) * ~(0.5 - (AREA(B) / 0.25))) / (!AREA(X) * AREA(B))] > 0.59 {win} }}\n\
             R6 {{ DENSITY L X [AREA(L) * ~~(AREA()-AREA(X)) / AREA()] > 0.59 {win} }}\n\
             R7 {{ DENSITY L > 0.5 WINDOW 0.5 STEP 0.25 BACKUP INSIDE OF LAYER N BY POLYGON }}\n\
             R8 {{ DENSITY L > 0.5 WINDOW 2 STEP 1 BACKUP INSIDE OF LAYER B BY POLYGON }}\n\
             R9 {{ DENSITY L >= 0 WINDOW 0.5 GRADIENT > 0.4 ABSOLUTE BACKUP INSIDE OF LAYER B BY POLYGON }}\n\
             VARIABLE S (1/10 * 2.5)\nR10 {{ DENSITY L > 0.59 WINDOW 0.5 STEP S BACKUP INSIDE OF LAYER B BY POLYGON }}\n\
             R11 {{ DENSITY L B [AREA(L)/AREA(B)] > 0.59 WINDOW 0.5 STEP S BACKUP INSIDE OF LAYER B }}\n\
             R12 {{ DENSITY L B [AREA(L)/AREA(B)] > 0.59 WINDOW 0.5 STEP S BACKUP INSIDE OF LAYER (B INTERACT L) }}\n"
        );
        let shapes = vec![
            ((2, 0), rect(0, 0, 1000, 1000)),
            ((2, 0), rect(3000, 0, 4000, 1000)),
            ((1, 0), rect(0, 0, 300, 1000)),
            ((3, 0), rect(3900, 900, 4000, 1000)),
            ((4, 0), vec![(0, 0), (1000, 0), (1000, 500), (500, 500), (500, 1000), (0, 1000)]),
        ];
        let r = go(&deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        // R0: the windows at x = 0 hold 0.6. R2: those at 0.5 hold none, and all of the second box. R4: the same, the
        // second box less the one window with X, still one piece each
        assert_eq!(c, [Some(1), Some(0), Some(2), Some(1), Some(2), Some(1), Some(1), None, None, None, Some(1), None, Some(1)], "{r:?}");
        // the window with X is left out, so the second box is not whole: less than its corner
        let l = [rect(0, 0, 500, 500)];
        let x = [rect(400, 400, 500, 500)];
        let rule = "DENSITY A B [AREA(A) / !AREA(B)] cmp WINDOW 0.5 STEP 0.5 BACKUP INSIDE OF LAYER A BY POLYGON";
        for cmp in ["< 0.5", "> 0.1"] {
            assert_eq!(one(&rule.replace("cmp", cmp), &l, &x), Ok(0), "{cmp}: a window with B is under no limit");
        }
        assert_eq!(one(&rule.replace("cmp", "> 0.1"), &l, &[]), Ok(1));
    }

    /// Rule: a variable may be arithmetic on numbers and on variables above it; one that is not has no value.
    #[test]
    fn variables_are_numbers_or_arithmetic() {
        let dir = std::env::temp_dir().join(format!("vyges-deck-variables-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), "VARIABLE A 0.5\nVARIABLE B (1/10 * 25)\nVARIABLE C (A * B)\nVARIABLE D (A * NONE_SUCH)\nVARIABLE E \"text\"\n").unwrap();
        let (stmts, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        let v = variables(&stmts, &crate::deck::symbols(&stmts));
        assert_eq!(["A", "B", "C", "D", "E"].map(|n| v.get(n).copied()), [Some(0.5), Some(2.5), Some(1.25), None, None]);
    }

    /// Rule: a window's area is the same from the summed grid as from the shapes one by one, on steps that do not
    /// divide the boundary.
    #[test]
    fn area_grid_is_the_sum_over_the_shapes() {
        let mut at = 7u32;
        let mut next = |n: u32| {
            at = at.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            ((at >> 16) % n) as i32
        };
        let tiles: Vec<Rect> = (0..200)
            .map(|_| {
                let (x, y) = (next(1100) - 50, next(900) - 50);
                Rect { x0: x, y0: y, x1: x + 1 + next(90), y1: y + 1 + next(400) }
            })
            .collect();
        let m = Merged::from_tiles(&tiles);
        let b = Rect { x0: 0, y0: 0, x1: 1000, y1: 777 };
        let (xs, ys) = ([0, 130, 260, 390, 520, 650, 700], [0, 130, 260, 390, 477]);
        let g = AreaGrid::new(&m, &b, &xs, &ys, 300);
        for x in xs {
            for y in ys {
                let win = Rect { x0: x, y0: y, x1: x + 300, y1: y + 300 };
                let cut = |t: &Rect| (t.x1.min(win.x1) - t.x0.max(win.x0)).max(0) as i64 * (t.y1.min(win.y1) - t.y0.max(win.y0)).max(0) as i64;
                assert_eq!(g.of(&win), m.tiles.iter().map(cut).sum::<i64>(), "{win:?}");
            }
        }
    }

    /// Rule (as on orthogonal shapes): DENSITY on a layer with angled shapes takes L's exact area in each window.
    /// L is the triangle (0, 0) (600, 0) (0, 600) in a 1 x 1 boundary: share 0.18 overall; in 0.5 windows 0.68,
    /// 0.02, 0.02 and 0 (the 0.02 windows hold exactly 5000 of 250000 units).
    #[test]
    fn density_on_angled_shapes() {
        let deck = "LAYER L 1\nLAYER B 2\nR1 { DENSITY L < 0.181 }\nR2 { DENSITY L < 0.179 }\n\
                    R3 { DENSITY L > 0.5 WINDOW 0.5 STEP 0.5 BACKUP INSIDE OF LAYER B }\nH = DENSITY L > 0.5 WINDOW 0.5 STEP 0.5 BACKUP INSIDE OF LAYER B\n\
                    R4 { (DENSITY L >= 0.02 WINDOW 0.5 STEP 0.5 BACKUP INSIDE OF LAYER B) NOT H }\n\
                    R5 { (DENSITY L > 0.02 WINDOW 0.5 STEP 0.5 BACKUP INSIDE OF LAYER B) NOT H }\n";
        let shapes = vec![((2, 0), rect(0, 0, 1000, 1000)), ((1, 0), vec![(0, 0), (600, 0), (0, 600)])];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        // R4: the two 0.02 windows (meeting at a point); R5: none
        assert_eq!(c, [Some(1), Some(0), Some(1), Some(2), Some(0)], "{r:?}");
    }

    /// Rule: INT of one layer is a width, so its two edges bound one polygon, with OPPOSITE as without. Two bars 10 high
    /// and 10 apart are 30 from the bottom of one to the top of the other: no width of 30, nor an area of one. The U
    /// (arms 10, gap 10) is one polygon 30 across, measured through its gap, and the box is 30 wide.
    #[test]
    fn int_opposite_measures_one_polygon() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { INT A == 0.03 OPPOSITE }\nR2 { INT A == 0.03 OPPOSITE REGION }\nR3 { INT A < 0.031 OPPOSITE }\n\
                    R4 { INT [A] == 0.03 OPPOSITE }\nR5 { INT A == 0.01 OPPOSITE }\nR6 { INT B == 0.03 OPPOSITE }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 10)),
            ((1, 0), rect(0, 20, 100, 30)),
            ((2, 0), rect(0, 0, 10, 100)),
            ((2, 0), rect(20, 0, 30, 100)),
            ((2, 0), rect(0, 100, 30, 200)),
        ];
        let c: Vec<(Option<String>, usize)> = go(deck, &shapes).into_iter().map(|x| (x.1, x.2)).collect();
        assert_eq!(c[..5], [(None, 0), (None, 0), (None, 2), (None, 0), (None, 2)], "{c:?}");
        assert!(c[5].0.is_none() && c[5].1 > 0, "{c:?}");
    }

    /// Rule: the same when the layer holds edges picked from a polygon layer. Bars 20 wide, 80 from one to the next: the far
    /// sides of two neighbours are 100 apart, and a rule for widths of 90 to 110 finds the one bar of 100 and no pair of narrow ones, by
    /// whichever steps the edges were picked. Edges of two layers joined say of no one layer where a shape is: as before.
    #[test]
    fn int_of_picked_edges_measures_one_polygon() {
        let deck = "LAYER A 1\nE = ANGLE A == 90\nF = E NOT COINCIDENT EDGE Z\nLAYER Z 3\nR1 { INT E >= 0.09 < 0.11 OPPOSITE }\n\
                    R2 { INT [E] >= 0.09 < 0.11 OPPOSITE }\nR3 { INT F >= 0.09 < 0.11 OPPOSITE }\n\
                    R4 { G = LENGTH A > 0.5\n INT G >= 0.09 < 0.11 OPPOSITE }\nR5 { INT (ANGLE A == 90) >= 0.09 < 0.11 ABUT < 90 OPPOSITE }\n\
                    R6 { A = ANGLE Z == 90\n INT E >= 0.09 < 0.11 OPPOSITE }\nR7 { INT E < 0.021 OPPOSITE }\n";
        let mut shapes: Vec<_> = (0..4).map(|k| ((1, 0), rect(80 * k, 0, 80 * k + 20, 1000))).collect();
        shapes.push(((1, 0), rect(1000, 0, 1100, 1000)));
        let c: Vec<(Option<String>, usize)> = go(deck, &shapes).into_iter().map(|x| (x.1, x.2)).collect();
        let one = (None, 1);
        // R2 gives the two edges of the bar
        assert_eq!(c, [one.clone(), (None, 2), one.clone(), one.clone(), one.clone(), one, (None, 4)], "{c:?}");
    }

    /// Rule (as on orthogonal shapes): HOLES on angled polygons gives each hole filled, kept by its exact area. A
    /// box with a diamond hole of area 20000 (0.02 um2) and a triangular hole of area 4595.5 units; a hole holding
    /// an island of the layer is not run.
    #[test]
    fn holes_of_angled_polygons() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { HOLES A }\nR2 { HOLES A INNER }\nR3 { HOLES A >= 0.02 }\nR4 { HOLES A > 0.02 }\n\
                    R5 { HOLES A < 0.0045955 }\nR6 { HOLES A <= 0.0045955 }\nR7 { HOLES B }\n";
        // each box drawn with its hole through a zero-width cut from the corner (a keyhole)
        let shapes = vec![
            ((1, 0), vec![(0, 0), (1000, 0), (1000, 1000), (0, 1000), (0, 0), (300, 200), (200, 300), (300, 400), (400, 300), (300, 200)]),
            ((1, 0), vec![(2000, 0), (3000, 0), (3000, 1000), (2000, 1000), (2000, 0), (2500, 500), (2550, 591), (2601, 500), (2500, 500)]),
            ((2, 0), vec![(5000, 0), (6000, 0), (6000, 1000), (5000, 1000), (5000, 0), (5300, 200), (5200, 300), (5300, 400), (5400, 300), (5300, 200)]),
            ((2, 0), vec![(5290, 290), (5310, 290), (5300, 310)]),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c[..6], [Some(2), Some(2), Some(1), Some(0), Some(0), Some(1)], "{r:?}");
        assert!(r[6].1.as_deref().unwrap_or("").contains("island"), "{r:?}");
    }

    /// Rule (as on orthogonal shapes): INTERACT cmp n on angled polygons counts the polygons of B sharing area or
    /// a boundary run with each polygon of A; a point contact is not counted. The diamond meets B1 (overlap) and
    /// B2 (a shared 45-degree run) and touches B3 at a point.
    #[test]
    fn interact_count_on_angled_polygons() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { A INTERACT B == 2 }\nR2 { A INTERACT B > 2 }\nR3 { A NOT INTERACT B == 2 }\n";
        let shapes = vec![
            ((1, 0), vec![(100, 0), (200, 100), (100, 200), (0, 100)]),
            ((2, 0), rect(90, 90, 110, 110)),
            ((2, 0), vec![(150, 50), (250, 50), (200, 100)]),
            ((2, 0), rect(100, 200, 120, 220)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(0), Some(0)], "{r:?}");
    }

    /// Rule (interpretation, as on orthogonal shapes): RECTANGLE keeps rectangles at any angle (ORTHOGONAL ONLY
    /// the orthogonal ones); with sizes the sides compare exactly (squared). A 30 x 40 rectangle tilted (sides
    /// (24, 18) and (-24, 32)), a diamond with sides of 50 sqrt(2) (no whole length: a 50 x 50 constraint misses
    /// it), a triangle. `== 30 BY == 40` keeps the tilted one: either pair of sides may be the first.
    #[test]
    fn rectangle_on_angled_polygons() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { RECTANGLE A }\nR2 { RECTANGLE A ORTHOGONAL ONLY }\nR3 { NOT RECTANGLE A }\n\
                    R4 { RECTANGLE A == 0.05 BY == 0.05 }\nR5 { NOT RECTANGLE B == 0.03 BY == 0.03 }\nR6 { RECTANGLE B == 0.03 BY == 0.04 }\n";
        let shapes = vec![
            ((1, 0), vec![(0, 0), (24, 18), (0, 50), (-24, 32)]),
            ((1, 0), vec![(1100, 0), (1150, 50), (1100, 100), (1050, 50)]),
            ((1, 0), vec![(2000, 0), (2100, 0), (2000, 100)]),
            ((2, 0), vec![(0, 0), (24, 18), (0, 50), (-24, 32)]),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(2), Some(0), Some(1), Some(0), Some(1), Some(1)], "{r:?}");
    }

    /// Rule (as on orthogonal shapes): ENCLOSE RECTANGLE on angled polygons. An octagon 300 across holds a 100 x
    /// 200 rectangle (placed on its vertices' coordinates); a diamond 100 across cannot hold one at any angle;
    /// a diamond 400 across may (a placement off the vertex coordinates): not decided, not run.
    #[test]
    fn enclose_rectangle_on_angled_polygons() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { ENCLOSE RECTANGLE A 0.1 0.2 }\nR2 { NOT ENCLOSE RECTANGLE A 0.1 0.2 }\nR3 { ENCLOSE RECTANGLE B 0.1 0.2 }\n";
        let shapes = vec![
            ((1, 0), vec![(100, 0), (200, 0), (300, 100), (300, 200), (200, 300), (100, 300), (0, 200), (0, 100)]),
            ((1, 0), vec![(1050, 0), (1100, 50), (1050, 100), (1000, 50)]),
            ((2, 0), vec![(2200, 0), (2400, 200), (2200, 400), (2000, 200)]),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c[..2], [Some(1), Some(1)], "{r:?}");
        assert!(r[2].1.as_deref().unwrap_or("").contains("not decided"), "{r:?}");
    }

    /// Rule (as on orthogonal shapes): INT A B measures the overlap of A and B, keeping the pairs with one edge on
    /// A's boundary and the other on B's. Two 45-degree bars overlapping over a strip 40 / sqrt(2) = 28.3 wide;
    /// C abuts A from outside: touching without overlap is not run.
    #[test]
    fn int_on_two_angled_layers() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nR1 { INT A B < 0.029 }\nR2 { INT A B < 0.028 }\nR3 { INT A < 0.029 }\nR4 { INT A C < 0.029 }\n";
        let bar = |x: i32| vec![(x, 0), (x + 100, 0), (x + 600, 500), (x + 500, 500)];
        let shapes = vec![((1, 0), bar(0)), ((2, 0), bar(60)), ((3, 0), bar(100))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c[..3], [Some(1), Some(0), Some(0)], "{r:?}");
        assert!(r[3].1.as_deref().unwrap_or("").contains("touch without overlapping"), "{r:?}");
    }

    /// Rule: ABUT > 0 < 90 keeps touching pairs at an angle above 0 and under 90. Orthogonal shapes touch at 0 or
    /// 90 only, so it is the check without ABUT: A abutting B along an edge is no pair (ABUT < 90 counts it,
    /// angle 0), the 50-apart pair is one. On angled shapes a triangle of T touches the diamond D's edge with
    /// a vertex (its horizontal edge meets D's at 45 degrees: kept), another lies along D's edge (angle 0, left
    /// out).
    #[test]
    fn abut_over_zero_range() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER D 3\nLAYER T 4\nR1 { EXT A B < 0.06 ABUT>0<90 }\nR2 { EXT A B < 0.06 ABUT<90 }\nR3 { EXT A B < 0.06 }\n\
                    R4 { EXT D T < 0.01 ABUT>0<90 }\nR5 { EXT D T < 0.01 ABUT<90 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(100, 0, 200, 100)),
            ((2, 0), rect(0, 150, 100, 250)),
            ((3, 0), vec![(1100, 0), (1200, 100), (1100, 200), (1000, 100)]),
            ((4, 0), vec![(1150, 50), (1250, 50), (1250, -20)]),
            ((4, 0), vec![(1050, 50), (1000, 0), (1100, 0)]),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(2), Some(1), Some(1), Some(2)], "{r:?}");
    }

    /// Rule: INT A B is measured across an overlap of the two layers, to the far edge of the outer one where one lies
    /// inside the other: A 40 wide, 20 inside B, is 60 from B's edge. A and B apart, their corners 28 from each other, have no
    /// overlap to measure: that is for a spacing rule, which may allow less than the overlap limit. At any angle likewise.
    #[test]
    fn int_two_layers_measures_across_an_overlap() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER P 3\nLAYER Q 4\nR1 { INT A B < 0.061 ABUT < 90 }\nR2 { INT A B < 0.06 ABUT < 90 }\n\
                    R3 { INT A B < 0.06 ABUT < 90 OPPOSITE }\nR4 { INT P Q < 0.061 ABUT < 90 }\nR5 { INT P Q < 0.06 ABUT < 90 }\n";
        // a slanted shape far away, so that P and Q take the any-angle path
        let far = |l: i16| ((l, 0), vec![(9000, 0), (9900, 0), (9900, 900)]);
        let mut shapes = vec![far(3)];
        for (a, b) in [(1, 2), (3, 4)] {
            shapes.push(((a, 0), rect(20, 20, 60, 400)));
            shapes.push(((b, 0), rect(0, -200, 200, 600)));
            // apart, corner to corner 20 and 20
            shapes.push(((a, 0), rect(1000, 0, 1100, 100)));
            shapes.push(((b, 0), rect(1120, 120, 1300, 300)));
        }
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(0), Some(0), Some(1), Some(0)], "{r:?}");
    }

    /// Rule: INT A B > 0 < b keeps the overlap pairs under b and over 0 (an overlap of 0, A and B touching, is
    /// allowed: DG_O_1 "Overlap = 0 is allowed"). B overlaps A by 30 (a pair); C abuts A (distance 0, none).
    #[test]
    fn int_two_layers_range() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nR1 { INT A B > 0 < 0.047 ABUT>0<90 SINGULAR REGION }\nR2 { INT A C > 0 < 0.047 ABUT>0<90 SINGULAR }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(70, 0, 200, 100)), ((1, 0), rect(1000, 0, 1100, 100)), ((3, 0), rect(1100, 0, 1200, 100))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(0)], "{r:?}");
    }

    /// Rule (the deck language's CONVEX EDGE count form): `CONVEX EDGE L cmp n` keeps the boundary edges with that
    /// many convex ends (the angle inside the solid under 180 degrees); `L CONVEX EDGE cmp n` is the same; WITH
    /// LENGTH filters on the edge's own length. An L of 6 edges has one concave corner: the two edges meeting it
    /// (50 long) have one convex end, the other four two.
    #[test]
    fn convex_edge_counts() {
        let deck = "LAYER A 1\nR1 { CONVEX EDGE A == 2 }\nR2 { CONVEX EDGE A == 1 }\nR3 { A CONVEX EDGE < 2 }\nR4 { CONVEX EDGE A == 0 }\n\
                    R5 { CONVEX EDGE A == 1 WITH LENGTH < 0.06 }\n";
        let shapes = vec![((1, 0), vec![(0, 0), (100, 0), (100, 50), (50, 50), (50, 100), (0, 100)])];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(4), Some(2), Some(2), Some(0), Some(2)], "{r:?}");
    }

    /// Rule: an EXT or INT with an option not read here (CORNER TO EDGE) on an operand holding no shapes has no
    /// pair to keep or drop: empty under every reading. On a non-empty operand it is not run.
    #[test]
    fn unread_option_on_an_empty_operand() {
        let deck = "LAYER A 1\nLAYER B 2\nX = ANGLE A == 45\nR1 { EXT A X < 0.19 REGION corner to edge }\nR2 { EXT A B < 0.19 REGION corner to edge }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(150, 0, 250, 100))];
        let r = go(deck, &shapes);
        assert_eq!((r[0].1.clone(), r[0].2), (None, 0), "{r:?}");
        assert!(r[1].1.as_deref().unwrap_or("").contains("CORNER, TO, EDGE"), "{r:?}");
    }

    /// Rule: `L SIZE BY n` (the layer first, as ACT_D_2 writes it) is SIZE L BY n.
    #[test]
    fn size_with_the_layer_first() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { (A SIZE BY 0.01) XOR B }\nR2 { A SIZE BY 0.01 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(-10, -10, 110, 110))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(0), Some(1)], "{r:?}");
    }

    /// Rule (the deck language's SIZE ... INSIDE OF ... STEP): the growth is cut back to B after every step, so
    /// it follows B's inside: from a contact at one end of a U-shaped B it reaches round the bend in steps, where
    /// a plain SIZE AND B would jump the gap between the arms. A contact reaching outside B is not run.
    #[test]
    fn size_inside_of_step() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nR1 { (SIZE A BY 0.25 INSIDE OF B STEP 0.02) AND C }\nR2 { (SIZE A BY 0.1 INSIDE OF B STEP 0.02) AND C }\n\
                    R3 { ((SIZE A BY 0.1) AND B) AND C }\nR4 { SIZE C BY 0.1 INSIDE OF B STEP 0.02 }\n";
        // B: a U, arms x 0..20 and x 60..80, joined at the bottom y 0..20, 200 tall; A a contact at the top of
        // the left arm; C a marker at the top of the right arm
        let shapes = vec![
            ((2, 0), rect(0, 0, 20, 200)),
            ((2, 0), rect(60, 0, 80, 200)),
            ((2, 0), rect(0, 0, 80, 20)),
            ((1, 0), rect(5, 185, 15, 195)),
            ((3, 0), rect(65, 185, 90, 195)),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        // round the bend is about 165 down, 45 across, 165 up: 0.25 and 0.1 fall short (R1, R2 none); a plain
        // SIZE by 0.1 jumps the 45 gap between the arms (R3 one)
        assert_eq!(c[..3], [Some(0), Some(0), Some(1)], "{r:?}");
        assert!(r[3].1.as_deref().unwrap_or("").contains("outside the INSIDE OF layer"), "{r:?}");
    }

    /// Rule: LENGTH L >= a <= b keeps the edges whose length meets both bounds. A 100 x 300 rectangle: two edges
    /// 100 long, two 300 long.
    #[test]
    fn length_range() {
        let deck = "LAYER A 1\nR1 { LENGTH A >= 0.1 <= 0.2 }\nR2 { LENGTH A > 0.1 < 0.4 }\nR3 { LENGTH A >= 0.05 <= 0.4 }\n";
        let r = go(deck, &[((1, 0), rect(0, 0, 100, 300))]);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(2), Some(2), Some(4)], "{r:?}");
    }

    /// Rule: INT A B measures the overlap of A and B (edges of the two layers with their insides facing), not how
    /// far A reaches past B. NP_O_1 `INT SDN AA < 0.12 ABUT>0<90 SINGULAR REGION` on an AA wholly inside NP by
    /// 0.11 has an overlap the AA's full width: no pair. An NP crossing the AA with 0.1 of overlap is one.
    #[test]
    fn int_two_layers_is_the_overlap_not_the_enclosure() {
        let deck = "LAYER SDN 52\nLAYER AA 2\nR1 { INT SDN AA < 0.12 ABUT>0<90 SINGULAR REGION }\n";
        let r = go(deck, &[((2, 0), rect(0, 0, 300, 300)), ((52, 0), rect(-110, -110, 410, 410))]);
        assert_eq!((r[0].1.clone(), r[0].2), (None, 0), "{r:?}");
        let r = go(deck, &[((2, 0), rect(0, 0, 300, 300)), ((52, 0), rect(200, -110, 600, 410))]);
        assert_eq!((r[0].1.clone(), r[0].2), (None, 1), "{r:?}");
    }

    /// Rule: RECTANGLE L ASPECT == 1 keeps the squares; ASPECT > 1 the other rectangles; a non-rectangle never.
    #[test]
    fn rectangle_aspect() {
        let deck = "LAYER A 1\nR1 { RECTANGLE A ASPECT == 1 }\nR2 { RECTANGLE A ASPECT > 1 }\nR3 { NOT RECTANGLE A ASPECT == 1 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 90, 90)),
            ((1, 0), rect(200, 0, 290, 180)),
            ((1, 0), vec![(500, 0), (600, 0), (600, 50), (550, 50), (550, 100), (500, 100)]),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), Some(2)], "{r:?}");
    }

    /// Rule: DONUT L keeps the polygons with a hole (a ring), NOT DONUT the others, on orthogonal and angled shapes.
    #[test]
    fn donut() {
        let deck = "LAYER A 1\nR1 { DONUT A }\nR2 { NOT DONUT A }\n";
        let ring = vec![(0, 0), (300, 0), (300, 300), (0, 300), (0, 0), (100, 100), (100, 200), (200, 200), (200, 100), (100, 100)];
        let shapes = vec![((1, 0), ring), ((1, 0), rect(1000, 0, 1100, 100)), ((1, 0), vec![(2000, 0), (2100, 100), (2000, 200), (1900, 100)])];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(2)], "{r:?}");
        let r = go(deck, &shapes[..2]);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1)], "orthogonal only: {r:?}");
    }

    /// Rule: NOT RECTANGLE L >= a BY >= b keeps every shape that is not a rectangle at least a by b,
    /// whichever way it lies: a 2 x 5 standing up and a 5 x 3 lying down are kept out, a 1 x 5 and an L are kept.
    #[test]
    fn not_rectangle_lower_bounds() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { NOT RECTANGLE A >= 2 BY >= 4.5 }\nR2 { NOT RECTANGLE B >= 2 BY >= 4.5 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 2000, 5000)),
            ((1, 0), rect(10000, 0, 11000, 5000)),
            ((1, 0), vec![(20000, 0), (30000, 0), (30000, 5000), (25000, 5000), (25000, 10000), (20000, 10000)]),
            ((2, 0), rect(0, 0, 5000, 3000)),
        ];
        let r = go(deck, &shapes);
        assert_eq!((r[0].1.clone(), r[0].2), (None, 2), "{r:?}");
        assert_eq!((r[1].1.clone(), r[1].2), (None, 0), "{r:?}");
    }

    /// Rule: HOLES L EMPTY (no INNER; EMPTY read as a word, not a layer) is the holes holding no shape of L: a ring's
    /// hole is one.
    #[test]
    fn holes_empty_without_inner() {
        let deck = "LAYER A 1\nR1 { HOLES A EMPTY }\n";
        let ring = vec![(0, 0), (300, 0), (300, 300), (0, 300), (0, 0), (100, 100), (100, 200), (200, 200), (200, 100), (100, 100)];
        let r = go(deck, &[((1, 0), ring)]);
        assert_eq!((r[0].1.clone(), r[0].2), (None, 1), "{r:?}");
    }

    /// Rule: `NOT INTERACT A B` (the operation first, as AAR_NS writes it) is `A NOT INTERACT B`; `INTERACT A B`
    /// likewise.
    #[test]
    fn interact_with_the_operation_first() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { NOT INTERACT A B }\nR2 { INTERACT A B }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((1, 0), rect(500, 0, 600, 100)), ((2, 0), rect(50, 50, 150, 150))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1)], "{r:?}");
    }

    /// Rule: DRAWN SKEW is the drawn edges neither orthogonal nor at 45 degrees: none on a rectilinear layout;
    /// a layout with one is not run. NOT ANGLE keeps what ANGLE drops (the two horizontal edges of a box).
    #[test]
    fn drawn_skew_and_not_angle() {
        let deck = "LAYER A 1\nR1 { X = DFM COPY ( DRAWN SKEW ) EDGE\nX NOT COIN EDGE ( ANGLE X >= 44.9 <= 45.1 ) }\n\
                    R2 { NOT ANGLE A > 10 }\nR3 { ANGLE A > 10 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 200))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(0), Some(2), Some(2)], "{r:?}");
    }

    /// Rule: a parenthesised constant is its value: EXPAND EDGE ... OUTSIDE BY ( 0.01 + 0.01 ) is BY 0.02.
    #[test]
    fn parenthesised_constant() {
        let deck = "LAYER A 1\nLAYER B 2\nE = A COIN EDGE B\nR1 { AREA (EXPAND EDGE E OUTSIDE BY ( 0.01 + 0.01 )) < 0.00201 }\n\
                    R2 { AREA (EXPAND EDGE E OUTSIDE BY ( 0.01 + 0.01 )) < 0.002 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((2, 0), rect(100, 0, 300, 100))];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(0)], "{r:?}");
    }

    /// Rule: FLOOR, CEIL and SQRT in a parenthesised constant: (floor(70/sqrt(2))/1000) is 0.049 and
    /// (ceil(48.1)/1000) too. A 10 square grown by 49 inside a wide box: 108 on a side, area 0.011664. An unknown function
    /// is no constant.
    #[test]
    fn functions_in_a_constant() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { AREA (SIZE A BY 0.049 INSIDE OF B STEP (floor(70/sqrt(2))/1000)) == 0.011664 }\n\
                    R2 { AREA (SIZE A BY (ceil(48.1)/1000)) == 0.011664 }\nR3 { SIZE A BY (tan(1)/1000) }\n";
        let r = go(deck, &[((1, 0), rect(100, 100, 110, 110)), ((2, 0), rect(0, 0, 500, 500))]);
        assert_eq!([(&r[0].1, r[0].2), (&r[1].1, r[1].2)], [(&None, 1), (&None, 1)], "{r:?}");
        assert!(r[2].1.is_some(), "{r:?}");
    }

    /// Rule: GROW and SHRINK move only the sides named, each by its own distance. On an L (arm along the bottom 100 x 20,
    /// arm up the left 20 x 100): SHRINK LEFT BY 5 RIGHT BY 5 takes 5 off both sides of the upright arm (10 wide) and both
    /// ends of the lower one, so 90 x 20 + 10 x 80 = 2600; SHRINK BOTTOM BY 5 leaves 100 x 15 + 20 x 80 = 3100;
    /// SHRINK LEFT BY 20 loses the upright arm: 80 x 20 = 1600. GROW LEFT BY 5 TOP BY 10: 105 x 30 + 25 x 80 = 5150. Two
    /// boxes 30 apart join under GROW RIGHT BY 30, not under GROW LEFT BY 29.
    #[test]
    fn grow_and_shrink_by_side() {
        let deck = "LAYER A 1\nLAYER B 2\nR1 { AREA (SHRINK A LEFT BY 0.005 RIGHT BY 0.005) == 0.0026 }\nR2 { AREA (A SHRINK BOTTOM BY 0.005) == 0.0031 }\n\
                    R3 { AREA (SHRINK A LEFT BY 0.02) == 0.0016 }\nR4 { AREA (GROW A LEFT BY 0.005 TOP BY 0.01) == 0.00515 }\n\
                    R5 { GROW B RIGHT BY 0.03 }\nR6 { B GROW LEFT BY 0.029 }\nR7 { GROW C LEFT BY 0.01 }\nLAYER C 3\n";
        let shapes = vec![
            ((1, 0), vec![(0, 0), (100, 0), (100, 20), (20, 20), (20, 100), (0, 100)]),
            ((2, 0), rect(0, 0, 50, 50)),
            ((2, 0), rect(80, 0, 130, 50)),
            ((3, 0), vec![(0, 0), (100, 0), (0, 100)]),
        ];
        let r = go(deck, &shapes);
        let c: Vec<Option<usize>> = r.iter().map(|x| if x.1.is_none() { Some(x.2) } else { None }).collect();
        assert_eq!(c, [Some(1), Some(1), Some(1), Some(1), Some(1), Some(2), None], "{r:?}");
    }

    /// Rule: PARA ONLY (parallel pairs only) adds nothing to OPPOSITE, whose pairs project and so are parallel;
    /// without OPPOSITE it is not run.
    #[test]
    fn para_only_with_opposite() {
        let deck = "LAYER A 1\nR1 { EXT A < 0.1 OPPOSITE PARA ONLY }\nR2 { EXT A < 0.1 OPPOSITE }\nR3 { EXT A < 0.1 PARA ONLY }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 100)), ((1, 0), rect(150, 0, 250, 100)), ((1, 0), rect(300, 150, 400, 250))];
        let r = go(deck, &shapes);
        assert_eq!((&r[0].1, r[0].2), (&None, r[1].2), "{r:?}");
        assert!(r[2].1.is_some(), "{r:?}");
    }

    /// Rule (interpretation): INTERACT counts overlap and a shared edge; a corner point only with SINGULAR
    /// ALSO; NOT INTERACT is the rest; INSIDE counts a shared edge as inside; LAYER MAP picks one datatype.
    #[test]
    fn selections_and_layer_map() {
        let deck = "LAYER MAP 1 DATATYPE 0 101\nLAYER MAP 1 DATATYPE 7 102\nLAYER A 101\nLAYER B 102\nLAYER C 2\n\
                    R1 { A INTERACT B }\nR2 { A INTERACT B SINGULAR ALSO }\nR3 { A NOT INTERACT B }\nR4 { A INSIDE C }\nR5 { A NOT INSIDE C }\n";
        // a1 overlaps b; a2 meets b at a corner only; a3 apart from b
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((1, 0), rect(300, 0, 400, 100)),
            ((1, 0), rect(600, 0, 700, 100)),
            ((1, 7), rect(50, 50, 150, 60)),
            ((1, 7), rect(200, 100, 300, 200)),
            ((2, 0), rect(600, 0, 800, 300)),
            ((2, 3), rect(0, 0, 1000, 1000)), // another datatype of C's layer: LAYER C 2 reads every datatype
            ((1, 0), rect(950, 0, 1100, 100)), // a4: partly outside C
        ];
        let r = go(deck, &shapes);
        let n = |i: usize| (r[i].1.clone(), r[i].2);
        assert_eq!(n(0), (None, 1), "a1 overlaps b; a2 meets b at a corner point only");
        // b's second shape (200..300, 100..200) meets a2 (300..400, 0..100) at the point (300, 100) only
        assert_eq!(n(1), (None, 2), "with SINGULAR ALSO the corner point counts");
        assert_eq!(n(2), (None, 3), "a2, a3 and a4");
        assert_eq!(n(3), (None, 3), "C reads datatypes 0 and 3 (no LAYER MAP for 2): a1-a3 inside the big one");
        assert_eq!(n(4), (None, 1), "a4 is partly outside C: not inside");
    }

    /// Rule: a source of a LAYER statement may be another layer's name, before or after its own statement and
    /// mixed with numbers; the layer is the union of them. A source that cannot be read (an undeclared name, a
    /// range, a layer reaching itself) leaves the layer unread and is reported: a rule on it does not run. It
    /// was an empty layer once, so every rule on it passed.
    #[test]
    fn a_layer_made_of_named_layers_is_their_union() {
        let deck = "LAYER LAST M3\nLAYER MAP 3 DATATYPE 5 35\nLAYER M3 35\nLAYER ANY LAST M4 7\nLAYER M4 4\n\
                    R1 { COPY LAST }\nR2 { COPY ANY }\nR3 { INT LAST < 0.05 }\n";
        let shapes =
            vec![((3, 5), rect(0, 0, 10, 500)), ((3, 6), rect(50, 0, 60, 500)), ((4, 0), rect(100, 0, 110, 500)), ((7, 1), rect(200, 0, 210, 500))];
        let r = go(deck, &shapes);
        let n = |i: usize| (r[i].1.clone(), r[i].2);
        assert_eq!((n(0), n(1)), ((None, 1), (None, 3)), "{r:?}");
        assert!(r[2].1.is_none() && r[2].2 > 0, "a narrow wire of the named layer is found: {r:?}");
        for bad in ["LAYER X NOSUCH\n", "LAYER X M4 NOSUCH\n", "LAYER X 4 > 5\n", "LAYER X Y\nLAYER Y X\n"] {
            let d = format!("LAYER M4 4\n{bad}R1 {{ COPY X }}\nR2 {{ COPY M4 }}\n");
            let r = go(&d, &shapes);
            assert!(r[0].1.is_some() && r[1].1.is_none(), "{bad} {r:?}");
        }
    }

    /// Rule (interpretation, see the module docs): `X INSIDE CELL "p" WITH LAYER W` runs only where no cell
    /// can qualify under any reading of the hierarchy, W drawn and absent: INSIDE CELL is then empty and NOT
    /// INSIDE CELL is all of X, so the SRAM / non-SRAM split the deck builds from them gives no SRAM part and
    /// all of the layer as non-SRAM. With W present, or W derived, the form does not run, and says why.
    #[test]
    fn inside_cell_only_where_no_cell_can_qualify() {
        let deck = "LAYER A 1\nLAYER W 5\nWD = W NOT W\n\
                    R1 { A INSIDE CELL \"*\" WITH LAYER W }\nR2 { A NOT INSIDE CELL \"*\" WITH LAYER W }\n\
                    R3 { A AND ((A NOT INSIDE CELL \"*\" WITH LAYER W) NOT INSIDE ((A INSIDE CELL \"*\" WITH LAYER W) INTERACT W)) }\n\
                    R4 { (A INSIDE CELL \"*\" WITH LAYER W) INTERACT W }\n\
                    R5 { A NOT INSIDE CELL \"*\" WITH LAYER WD }\n\
                    R6 {\n  W = A NOT A\n  A NOT INSIDE CELL \"*\" WITH LAYER W\n}\n";
        let a = vec![((1, 0), rect(0, 0, 100, 100)), ((1, 0), rect(300, 0, 400, 100))];
        let r = go(deck, &a);
        let n = |i: usize| (r[i].1.clone(), r[i].2);
        assert_eq!(n(0), (None, 0), "W absent: nothing of A is inside a qualifying cell");
        assert_eq!(n(1), (None, 2), "W absent: all of A is outside every qualifying cell");
        assert_eq!(n(2), (None, 2), "the deck's non-SRAM part is all of A");
        assert_eq!(n(3), (None, 0), "and its SRAM part is empty");
        assert!(r[4].1.as_deref().is_some_and(|w| w.contains("WD not a drawn layer")), "{:?}", r[4]);
        assert!(r[5].1.as_deref().is_some_and(|w| w.contains("W not a drawn layer")), "a rule's local W shadows the drawn one: {:?}", r[5]);
        let mut with_w = a.clone();
        with_w.push(((5, 0), rect(0, 0, 50, 50)));
        let r = go(deck, &with_w);
        for x in &r[..4] {
            assert!(x.1.as_deref().is_some_and(|w| w.contains("W in the layout (1 shape(s))")), "{x:?}");
        }
    }

    /// Rule: SIZE BY d moves every edge out by d with square corners (a 100 square becomes 120 at d = 10) and
    /// merges shapes closer than 2d; SIZE BY -d moves edges in (a 100 square becomes 80) and drops parts
    /// narrower than 2d. Areas are pinned exactly by a pair of AREA limits either side of the expected value.
    #[test]
    fn size_grows_and_shrinks_edges() {
        let deck = "LAYER A 1\nLAYER B 2\n\
                    G1 { AREA (SIZE A BY 0.01) < 0.0144 }\nG2 { AREA (SIZE A BY 0.01) < 0.01441 }\n\
                    S1 { AREA (SIZE A BY - 0.01) < 0.0064 }\nS2 { AREA (SIZE A BY - 0.01) < 0.00641 }\n\
                    M { SIZE B BY 0.01 }\nV { SIZE B BY -0.01 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(115, 0, 215, 100)),
            ((2, 0), rect(0, 300, 400, 315)),
        ];
        let got: Vec<(String, usize)> = go(deck, &shapes).into_iter().map(|(n, nr, c)| {
            assert!(nr.is_none(), "{n} did not run: {nr:?}");
            (n, c)
        }).collect();
        let want = [("G1", 0), ("G2", 1), ("S1", 0), ("S2", 1), ("M", 2), ("V", 2)];
        assert_eq!(got, want.map(|(n, c)| (n.to_string(), c)), "M: the two squares 15 apart merge, the strip stays; \
            V: the 15-wide strip vanishes, the two squares remain");
    }

    /// Rule: RECTANGLE keeps the polygons that fill their bounding box, NOT RECTANGLE the rest; NOT RECTANGLE
    /// == s BY == s keeps all but the s x s squares; two different sides are met whichever way the rectangle
    /// lies, so ND and NR2 agree; EXTENTS is each polygon's
    /// bounding box (an L of 100 x 100 becomes the 100 x 100 square: AREA pinned either side of 0.01).
    #[test]
    fn rectangles_and_extents() {
        let deck = "LAYER A 1\n\
                    RX { RECTANGLE A }\nNR { NOT RECTANGLE A }\nNS { NOT RECTANGLE A == 0.05 BY == 0.05 }\n\
                    ND { NOT RECTANGLE A == 0.05 BY == 0.1 }\nE1 { AREA (EXTENTS A) < 0.01 }\nE2 { AREA (EXTENTS A) < 0.01001 }\n\
                    EX { EXTENTS A }\nNR2 { NOT RECTANGLE A == 0.1 BY == 0.05 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 50, 50)),
            ((1, 0), rect(200, 0, 250, 100)),
            ((1, 0), vec![(400, 0), (500, 0), (500, 20), (420, 20), (420, 100), (400, 100)]),
        ];
        let got = go(deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        assert_eq!(
            simple,
            [("RX", Some(2)), ("NR", Some(1)), ("NS", Some(2)), ("ND", Some(2)), ("E1", Some(2)), ("E2", Some(3)), ("EX", Some(3)), ("NR2", Some(2))],
            "E1: the 50 square and 50 x 100 are under 0.01, the L's extent (0.01) is not; {got:?}"
        );
    }

    /// Rule: against B, a1 overlaps, a2 meets it at one corner point, a3 is apart, a4 shares an edge.
    /// NOT INTERACT SINGULAR ALSO keeps only a3 (a corner point is contact); NOT INTERACT keeps a2 and a3;
    /// INTERACT SINGULAR ONLY keeps only a2; `NOT A B` is A NOT B (a1's remainder, a2, a3, a4); RECTANGLE
    /// == 0.05 BY == 0.05 keeps the three 50 squares, not the 50 x 100 a4.
    #[test]
    fn singular_selections_prefix_not_and_sized_rectangles() {
        let deck = "LAYER A 1\nLAYER B 2\n\
                    NS { A NOT INTERACT B SINGULAR ALSO }\nNI { A NOT INTERACT B }\nSO { A INTERACT B SINGULAR ONLY }\n\
                    PN { NOT A B }\nRS { RECTANGLE A == 0.05 BY == 0.05 }\n";
        let shapes = vec![
            ((2, 0), rect(0, 0, 100, 100)),
            ((1, 0), rect(-30, -30, 20, 20)),
            ((1, 0), rect(100, 100, 150, 150)),
            ((1, 0), rect(500, 500, 550, 550)),
            ((1, 0), rect(-50, 40, 0, 140)),
        ];
        let got = go(deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        assert_eq!(simple, [("NS", Some(1)), ("NI", Some(2)), ("SO", Some(1)), ("PN", Some(4)), ("RS", Some(3))], "{got:?}");
    }

    /// Rule (reading D3): `WITH WIDTH > w` is the PART of the union wider than w (an opening by a w square), so a
    /// strip exactly w wide is not wider and one unit wider is; `>= w` takes the strip exactly w; `<=` / `<` are
    /// the rest of the union. On A: a 100 square, strips 40 and 41 wide. On B, a T: the 100 square with a 40
    /// arm; `> 0.05` keeps the square alone (area 0.01, not the T's 0.018), `< 0.05` the arm alone. Both operand
    /// orders run; `==` does not.
    #[test]
    fn with_width_keeps_the_wide_or_narrow_part() {
        let deck = "LAYER A 1\nLAYER B 2\nG { A WITH WIDTH > 0.04 }\nGE { A WITH WIDTH >= 0.04 }\n\
                    LT { A WITH WIDTH < 0.041 }\nLE { A WITH WIDTH <= 0.041 }\nALL { A WITH WIDTH <= 0.1 }\n\
                    NONE { A WITH WIDTH > 0.1 }\nPRE { WITH WIDTH A >= 0.04 }\nEQ { A WITH WIDTH == 0.04 }\nEQB { B WITH WIDTH == 0.04 }\nEQN { B WITH WIDTH == 0.2 }\n\
                    PART { AREA (B WITH WIDTH > 0.05) < 0.0101 }\nARM { B WITH WIDTH < 0.05 }\n\
                    ARMA { AREA (B WITH WIDTH < 0.05) < 0.0081 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((1, 0), rect(200, 0, 240, 300)),
            ((1, 0), rect(400, 0, 441, 300)),
            ((2, 0), rect(0, 1000, 100, 1100)),
            ((2, 0), rect(100, 1030, 300, 1070)),
        ];
        let got = go(deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        assert_eq!(
            simple,
            [
                ("G", Some(2)),
                ("GE", Some(3)),
                ("LT", Some(1)),
                ("LE", Some(2)),
                ("ALL", Some(3)),
                ("NONE", Some(0)),
                ("PRE", Some(3)),
                ("EQ", Some(1)),
                ("EQB", None),
                ("EQN", Some(0)),
                ("PART", Some(1)),
                ("ARM", Some(1)),
                ("ARMA", Some(1)),
            ],
            "{got:?}"
        );
    }

    /// Rule (readings D2/D5): OPPOSITE EXTENDED SYMMETRIC v widens both edges by v/2 at each end before the facing
    /// test, and the widened runs must overlap (touching is not facing). A's right edge (x 100, y 0..20) and C's
    /// left edge (x 130, y 30..50) are 30 apart across and 10 apart along: they face at 0.012 (6 per end, overlap
    /// 2) and 0.018, not at 0.010 (overlap 0) or 0.008, nor without EXTENDED. A measured part is clipped to its own edge, so a next step (CH) sees no metal past A's
    /// corner. ABUT < 90 and SYMMETRIC alone change
    /// nothing for an OPPOSITE pair; EXTENDED without SYMMETRIC does not run.
    #[test]
    fn opposite_extended_symmetric_widens_each_end_by_half() {
        let deck = "LAYER A 1\nX16 { EXT A < 0.04 ABUT < 90 OPPOSITE EXTENDED SYMMETRIC 0.018 }\n\
                    X12 { EXT A < 0.04 OPPOSITE EXTENDED SYMMETRIC 0.012 }\nX10 { EXT A < 0.04 OPPOSITE EXTENDED SYMMETRIC 0.010 }\n\
                    X8 { EXT A < 0.04 ABUT < 90 OPPOSITE EXTENDED SYMMETRIC 0.008 }\nPL { EXT A < 0.04 ABUT < 90 OPPOSITE SYMMETRIC }\n\
                    ES { EXT A < 0.04 OPPOSITE EXTENDED 0.018 }\nNEAR { EXT A < 0.03 OPPOSITE EXTENDED SYMMETRIC 0.018 }\n\
                    LAYER B 2\nCH { EXT (EXT [A] < 0.04 OPPOSITE EXTENDED SYMMETRIC 0.018) B < 0.02 OPPOSITE }\n";
        // B faces only where A's right edge would be if the widened run (y 21..29) were not clipped to it
        let shapes = vec![((1, 0), rect(0, 0, 100, 20)), ((1, 0), rect(130, 30, 230, 50)), ((2, 0), rect(110, 22, 120, 28))];
        let got = go(deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        assert_eq!(
            simple,
            [("X16", Some(1)), ("X12", Some(1)), ("X10", Some(0)), ("X8", Some(0)), ("PL", Some(0)), ("ES", None), ("NEAR", Some(0)), ("CH", Some(0))],
            "{got:?}"
        );
    }

    /// Rule (interpretation, gated against the hand line-end rules): CONVEX EDGE keeps whole boundary edges by
    /// the corner angle inside the solid at each end (90 convex, 270 concave), the length of the neighbouring
    /// edge at each end, and the edge's own length; the result is an edge layer the OPPOSITE checks read.
    /// Two wires 40 high, 60 apart end to end; a 40 square; a U (270 x 200, a 90 x 90 notch from the top; values off the 5 nm grid round to it).
    /// LE: the four wire ends (the square's sides have 40-long neighbours). NOTCH / N3: the notch floor, its
    /// two corners concave (N2: strictly under 90, so none). MIX: the U's prong tops only (each inner side has
    /// a concave corner). RANGE: wire ends and square sides. SP: the facing ends, measured. Different
    /// constraints at the two ends, or an unknown comparison, do not run. GE: an angle bound is inclusive.
    #[test]
    fn convex_edge_by_corner_angles_and_lengths() {
        let le = "CONVEX EDGE A ANGLE1 < 180 LENGTH1 >= 0.0713 ANGLE2 < 180 LENGTH2 >= 0.0713 WITH LENGTH <= 0.0437";
        let deck = format!(
            "LAYER A 1\nLE {{ {le} }}\nNOTCH {{ CONVEX EDGE A ANGLE1 == 270 ANGLE2 == 270 }}\n\
             N2 {{ CONVEX EDGE A ANGLE1 > 180 ANGLE2 > 180 WITH LENGTH < 0.0899 }}\n\
             N3 {{ CONVEX EDGE A ANGLE1 > 180 ANGLE2 > 180 WITH LENGTH <= 0.0901 }}\n\
             MIX {{ CONVEX EDGE A ANGLE1 < 180 ANGLE2 < 180 WITH LENGTH == 0.0901 }}\n\
             RANGE {{ CONVEX EDGE A ANGLE1 < 180 ANGLE2 < 180 WITH LENGTH > 0.0371 <= 0.0437 }}\n\
             SP {{ X = {le}\n EXT X < 0.0767 OPPOSITE }}\n\
             ASYM {{ CONVEX EDGE A ANGLE1 < 180 ANGLE2 > 0 }}\nL1 {{ CONVEX EDGE A ANGLE1 == 270 ANGLE2 == 270 LENGTH1 < 0.1137 }}\n\
             NE {{ CONVEX EDGE A ANGLE1 != 90 ANGLE2 != 90 }}\nGE {{ CONVEX EDGE A ANGLE1 >= 270 ANGLE2 >= 270 }}\n"
        );
        let u = vec![(2000, 0), (2270, 0), (2270, 200), (2180, 200), (2180, 110), (2090, 110), (2090, 200), (2000, 200)];
        let shapes = vec![((1, 0), rect(0, 0, 500, 40)), ((1, 0), rect(560, 0, 1000, 40)), ((1, 0), rect(0, 300, 40, 340)), ((1, 0), u)];
        let got = go(&deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        assert_eq!(
            simple,
            [("LE", Some(4)), ("NOTCH", Some(1)), ("N2", Some(0)), ("N3", Some(1)), ("MIX", Some(2)), ("RANGE", Some(8)), ("SP", Some(1)),
             ("ASYM", None), ("L1", Some(1)), ("NE", None), ("GE", Some(1))],
            "L1: the notch's sides are equal, so either end may be end 1; {got:?}"
        );
    }

    /// Rule (interpretation): COIN EDGE keeps the parts of A's edges lying on B's edges, whichever side of the
    /// edge B is and whichever way it runs; NOT COIN EDGE keeps the rest; the operand may be a polygon layer or
    /// an edge layer. A 100 x 40 bar; B abuts its right half from above (shared run 50 on the top edge) and
    /// sits in its bottom-left corner from inside (30 x 10, overlapping A: 30 of the bottom edge and 10 of the
    /// left edge in common); C meets A at a corner point only. CO: three parts (50, 30, 10). NC: one part per
    /// side (top 50, bottom 70, left 30, right 40). CP: nothing. Chained on an edge layer: (A NOT COIN EDGE B)
    /// COIN EDGE A is the same four parts.
    #[test]
    fn coin_edge_keeps_coincident_edge_parts() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nCO { A COIN EDGE B }\nNC { A NOT COIN EDGE B }\nCP { A COIN EDGE C }\n\
                    CH { (A NOT COIN EDGE B) COIN EDGE A }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 40)),
            ((2, 0), rect(50, 40, 100, 90)),
            ((2, 0), rect(0, 0, 30, 10)),
            ((3, 0), rect(100, 40, 130, 70)),
        ];
        let got = go(deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        assert_eq!(simple, [("CO", Some(3)), ("NC", Some(4)), ("CP", Some(0)), ("CH", Some(4))], "{got:?}");
    }

    /// Rules (interpretation): `a INT b ...` is `INT a b ...`; with OPPOSITE, MEASURE ALL changes nothing (every
    /// pair is measured already) and MEASURE without ALL does not run. A (100 wide, 140 tall) and B overlap 40
    /// across in x and fully in y: one internal pair 40 apart (the y extents are 140 and 40 apart, never < 43.7).
    #[test]
    fn infix_int_and_measure_all() {
        let deck = "LAYER A 1\nLAYER B 2\nIX { A INT B < 0.0437 ABUT < 90 OPPOSITE SYMMETRIC MEASURE ALL }\n\
                    PX { INT A B < 0.0437 ABUT < 90 OPPOSITE SYMMETRIC }\nHM { A INT B < 0.0437 OPPOSITE MEASURE }\n\
                    WX { A INT B < 0.0399 OPPOSITE MEASURE ALL }\n";
        let shapes = vec![((1, 0), rect(0, -50, 100, 90)), ((2, 0), rect(60, 0, 200, 40))];
        let got = go(deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        assert_eq!(simple, [("IX", Some(1)), ("PX", Some(1)), ("HM", None), ("WX", Some(0))], "{got:?}");
    }

    /// Rules (interpretation): ANGLE keeps edges by their angle to the x axis, 0 horizontal and 90 vertical on
    /// rectilinear shapes, on a polygon layer's boundary or on an edge layer; HOLES L cmp area keeps each hole
    /// (inner ring) filled, by its area, and a hole with an island of L inside does not run. F: a 300 square
    /// frame with a 100 x 100 hole (0.01 um2) and a 200 x 50 bar; G: the same frame with an island in the hole.
    #[test]
    fn angle_and_holes() {
        let deck = "LAYER F 1\nLAYER G 2\nLAYER B 3\n\
                    A0 { ANGLE F == 0 }\nA9 { ANGLE F == 90 }\nAX { ANGLE F > 0 < 90 }\nAE { ANGLE (F COIN EDGE B) == 90 }\n\
                    AN { ANGLE F }\nH1 { HOLES F <= 0.0101 }\nH0 { HOLES F < 0.0099 }\nHA { AREA (HOLES F >= 0.0099) < 0.0101 }\n\
                    HI { HOLES G <= 0.0101 }\n";
        let shapes = vec![
            // frame as four bars around the 100..200 hole
            ((1, 0), rect(0, 0, 300, 100)),
            ((1, 0), rect(0, 200, 300, 300)),
            ((1, 0), rect(0, 100, 100, 200)),
            ((1, 0), rect(200, 100, 300, 200)),
            ((1, 0), rect(500, 0, 700, 50)),
            ((2, 0), rect(0, 0, 300, 100)),
            ((2, 0), rect(0, 200, 300, 300)),
            ((2, 0), rect(0, 100, 100, 200)),
            ((2, 0), rect(200, 100, 300, 200)),
            ((2, 0), rect(140, 140, 160, 160)),
            ((3, 0), rect(300, 0, 400, 300)), // abuts F's right side: one vertical coincident edge
        ];
        let got = go(deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        assert_eq!(
            simple,
            [("A0", Some(6)), ("A9", Some(6)), ("AX", Some(0)), ("AE", Some(1)), ("AN", None), ("H1", Some(1)), ("H0", Some(0)), ("HA", Some(1)), ("HI", None)],
            "frame: 4 + 4 edges, bar 2 + 2; {got:?}"
        );
    }

    /// Rule: LENGTH selects boundary edges by length, a straight side counting once even when the polygon is
    /// drawn as two rectangles. The L here has sides 100, 20, 80, 80, 20, 100.
    #[test]
    fn length_selects_whole_edges() {
        let deck = "LAYER A 1\nG { LENGTH A > 0.09 }\nGE { LENGTH A >= 0.08 }\nEQ { LENGTH A == 0.02 }\nLT { LENGTH A < 0.08 }\n\
                    LE { LENGTH A <= 0.08 }\n";
        let shapes = vec![((1, 0), rect(0, 0, 100, 20)), ((1, 0), rect(0, 20, 20, 100))];
        let got = go(deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        assert_eq!(simple, [("G", Some(2)), ("GE", Some(4)), ("EQ", Some(2)), ("LT", Some(2)), ("LE", Some(4))], "{got:?}");
    }

    /// Rule (interpretation): LENGTH's result is an edge layer, and its operand may be an edge layer, each edge
    /// measured as that layer holds it. So `EXT (LENGTH E < l) A < d ... OPPOSITE` checks only the line ends E
    /// shorter than l against all of A (the line-end spacing rules split by end width). Two rows of wire pairs end
    /// to end: 30 wide ends 60 apart, 50 wide ends 65 apart. SHORT (ends < 0.044, space < 0.07): the 30 wide pair,
    /// each end against the other wire (2). LONG (ends >= 0.044, space < 0.068): the 50 wide pair (2). A wire's
    /// long sides are not ends (WITH LENGTH), and the far ends face nothing. An edge layer is still not a polygon
    /// layer: CONVEX EDGE of a LENGTH does not run.
    #[test]
    fn length_of_an_edge_layer_feeds_a_check() {
        let deck = "LAYER A 1\nE = CONVEX EDGE A ANGLE1 == 90 ANGLE2 == 90 WITH LENGTH <= 0.06\n\
                    SHORT { EXT (LENGTH E < 0.044) A < 0.07 ABUT < 90 OPPOSITE EXTENDED SYMMETRIC 0.018 }\n\
                    LONG { EXT (LENGTH E >= 0.044) A < 0.068 ABUT < 90 OPPOSITE EXTENDED SYMMETRIC 0.018 }\n\
                    ENDS { LENGTH E < 0.044 }\nNR { CONVEX EDGE (LENGTH A < 0.044) ANGLE1 == 90 ANGLE2 == 90 }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 200, 30)),
            ((1, 0), rect(260, 0, 360, 30)),
            ((1, 0), rect(0, 200, 200, 250)),
            ((1, 0), rect(265, 200, 365, 250)),
        ];
        let got = go(deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        assert_eq!(simple, [("SHORT", Some(2)), ("LONG", Some(2)), ("ENDS", Some(4)), ("NR", None)], "{got:?}");
    }

    /// Rule (measured on the reference tool, public translator notes): SINGULAR adds a corner point-touch to EXT
    /// (one and two layers) and INT. Two A squares meeting at a corner: one result each for EXT A and INT A; A
    /// and B meeting at a corner: one for EXT A B; an A that also shares an edge there (B in an off-diagonal
    /// quadrant) is an edge contact, not a corner touch; an L (three quadrants filled) is no touch.
    #[test]
    fn singular_adds_corner_point_touches() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nLAYER D 4\nLAYER E 5\n\
                    EA { EXT A < 0.05 ABUT < 90 SINGULAR }\nIA { INT A < 0.05 ABUT < 90 SINGULAR }\n\
                    EAB { EXT C B < 0.05 ABUT < 90 SINGULAR }\nED { EXT D E < 0.05 ABUT < 90 SINGULAR }\n\
                    EL { EXT E < 0.05 ABUT < 90 SINGULAR }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((1, 0), rect(100, 100, 200, 200)),
            ((3, 0), rect(1000, 0, 1100, 100)),
            ((2, 0), rect(1100, 100, 1200, 200)),
            // D meets E at (2100, 100) at a corner, but E also runs down beside D: an edge contact
            ((4, 0), rect(2000, 0, 2100, 100)),
            ((5, 0), rect(2100, 100, 2200, 200)),
            ((5, 0), rect(2100, 0, 2200, 100)),
            // E's L: (2100..2200, 0..200) plus (2000..2100, 100..200) would fill three quadrants of (2100, 100)
            ((5, 0), rect(3000, 0, 3100, 200)),
            ((5, 0), rect(3100, 100, 3200, 200)),
        ];
        let got = go(deck, &shapes);
        let simple: Vec<(&str, Option<usize>)> =
            got.iter().map(|(n, nr, c)| (n.as_str(), if nr.is_none() { Some(*c) } else { None })).collect();
        // ED: D and E share the side x = 2100, which ABUT < 90 takes in (one result); the corner there adds none
        assert_eq!(simple, [("EA", Some(1)), ("IA", Some(1)), ("EAB", Some(1)), ("ED", Some(1)), ("EL", Some(0))], "{got:?}");
    }

    /// The pairs of a limited range are those of the same range without its upper limit that keep it: the
    /// index that limit allows leaves none out, at any widening, for one layer and for two.
    #[test]
    fn the_indexed_opposite_pairs_are_all_of_them() {
        let mut seed = 7u32;
        let mut next = |n: u32| {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            ((seed >> 16) % n) as i32
        };
        let mut layer = |k: usize| -> Vec<Edge> {
            let tiles: Vec<Rect> = (0..k)
                .map(|_| {
                    let (x, y) = (next(400), next(400));
                    Rect { x0: x, y0: y, x1: x + 5 + next(60), y1: y + 5 + next(60) }
                })
                .collect();
            Merged::from_tiles(&tiles).edges()
        };
        let (a, b) = (layer(40), layer(40));
        let mut found = 0;
        for (hi, incl) in [(1, true), (7, false), (30, true), (90, false)] {
            for ext in [0, 4, 60] {
                for internal in [false, true] {
                    for eb in [None, Some(&b[..])] {
                        let all = Range { ext, ..Range::default() };
                        let r = Range { hi: Some((hi, incl)), ext, ..Range::default() };
                        let key = |v: Vec<Pair>| v.into_iter().map(|p| (p.a, p.b, p.lo, p.hi, p.dist)).collect::<Vec<_>>();
                        let want: Vec<_> = key(opposite_pairs(&a, eb, internal, &all)).into_iter().filter(|p| r.holds(p.4)).collect();
                        found += want.len();
                        assert_eq!(key(opposite_pairs(&a, eb, internal, &r)), want, "< {hi} ({incl}), ext {ext}");
                    }
                }
            }
        }
        assert!(found > 1000, "{found} pairs looked at");
    }

    /// Rule (sandwich, the deck's three steps): the edges of A facing B within 37 across (OPPOSITE, run >= 100)
    /// are kept as an edge layer; of those, the pairs 32..33 apart across A (INT) are kept; each of those faces
    /// A again 100..140 away, measured through the B between (the reference measures through a shielding shape).
    /// The wire 32 wide with B 30 away on both sides and A 120 beyond: 2 results, one per side. Each condition
    /// broken in turn gives 0: wire 40 wide, B on one side only, A 150 beyond.
    #[test]
    fn sandwich_edges_and_opposite_ranges() {
        let deck = "LAYER A 1\nLAYER B 2\nR {\n\
                    s = EXT [A] B <= 0.037 OPPOSITE PROJ >= 0.1\n\
                    w = INT [s] >= 0.032 <= 0.033 OPPOSITE PROJ >= 0.1\n\
                    EXT w A >= 0.1 <= 0.14 OPPOSITE PROJ >= 0.1\n}\n";
        let case_b = |width: i32, b_above: bool, beyond: i32, b_len: i32| {
            let mut sh = vec![
                ((1, 0), rect(0, 0, 1000, width)),
                ((2, 0), rect(0, -60, b_len, -30)),
                ((1, 0), rect(0, -beyond - 32, 1000, -beyond)),
                ((1, 0), rect(0, width + beyond, 1000, width + beyond + 32)),
            ];
            if b_above {
                sh.push(((2, 0), rect(0, width + 30, 1000, width + 60)));
            }
            let r = go(deck, &sh);
            assert!(r[0].1.is_none(), "did not run: {:?}", r[0].1);
            r[0].2
        };
        let case = |width: i32, b_above: bool, beyond: i32| case_b(width, b_above, beyond, 1000);
        assert_eq!(case(32, true, 120), 2, "the sandwich, both sides");
        assert_eq!(case(33, true, 120), 2, "33 wide: the range is inclusive");
        assert_eq!(case(32, true, 140), 2, "140 beyond: inclusive");
        assert_eq!(case(32, true, 141), 0, "141 beyond");
        assert_eq!(case_b(32, true, 120, 90), 0, "B below runs only 90 along the wire: under PROJ >= 0.1");
        assert_eq!(case(31, true, 120), 0, "31 wide: under the range");
        assert_eq!(case(32, true, 99), 0, "99 beyond: under the range");
        // B below the wire in two steps, 30 then 20 away, meeting at x = 500: the measured runs 0..500 and
        // 500..1000 of the wire's bottom edge are one part, not two
        let parts = go(
            "LAYER A 1\nLAYER B 2\nP { EXT [A] B <= 0.037 OPPOSITE PROJ >= 0.1 }\n",
            &[((1, 0), rect(0, 0, 1000, 32)), ((2, 0), rect(0, -60, 500, -30)), ((2, 0), rect(500, -50, 1000, -20))],
        );
        assert_eq!((parts[0].1.clone(), parts[0].2), (None, 1), "one merged part of the bottom edge");
        assert_eq!(case(40, true, 120), 0, "wire too wide");
        assert_eq!(case(32, false, 120), 0, "B on one side only");
        assert_eq!(case(32, true, 150), 0, "A too far beyond");
    }

    /// Rule: external spacing is measured across space. The end of B lies inside A's foot (a stitch); A's riser
    /// starts 6 past that end, level with its top. Widened at its ends the two edges face, but the end of B
    /// faces A's own metal. One unit of the end showing is enough for the pair, and for the widened form the
    /// whole end then counts.
    #[test]
    fn a_line_end_inside_the_other_layer_faces_no_space() {
        let deck = "LAYER A 1\nLAYER B 2\nE = CONVEX EDGE B ANGLE1 == 90 ANGLE2 == 90 WITH LENGTH < 0.08\n\
                    LE { EXT E A < 0.04 ABUT < 90 OPPOSITE EXTENDED SYMMETRIC 0.032 }\n\
                    MA { EXT E A < 0.04 ABUT < 90 OPPOSITE EXTENDED SYMMETRIC 0.032 MEASURE ALL }\n\
                    AB { EXT A B < 0.04 ABUT < 90 OPPOSITE }\n";
        let case = |top: i32| {
            let r = go(deck, &[((1, 0), rect(0, 0, 98, 32)), ((1, 0), rect(66, 32, 98, 149)), ((2, 0), rect(-140, 0, 60, top))]);
            r.iter().map(|x| (x.1.clone(), x.2)).collect::<Vec<_>>()
        };
        assert_eq!(case(32), [(None, 0), (None, 1), (None, 0)], "buried; MEASURE ALL still measures it");
        assert_eq!(case(33), [(None, 1), (None, 1), (None, 1)], "one unit shows");
    }

    /// A form the reader does not know is that rule's result, never the end of the run: here the operand is
    /// missing. The rule after it still runs.
    #[test]
    fn a_check_with_no_layer_is_not_run_and_stops_nothing() {
        let r = go("LAYER A 1\nBAD { EXT < 0.04 OPPOSITE }\nGOOD { INT A < 0.04 }\n", &[((1, 0), rect(0, 0, 100, 30))]);
        assert!(r[0].1.as_deref().is_some_and(|w| w.starts_with("form not run")), "{:?}", r[0].1);
        assert_eq!((r[1].1.clone(), r[1].2), (None, 1));
    }

    /// Rule (rule-local layers): a layer defined inside a rule check belongs to that rule. Rules that reuse a
    /// local name (`v`) each see their own definition, whichever rule comes last in the deck; a local that
    /// spells a deck-level name shadows it in that rule only; a deck-level layer that reads that name reads
    /// the deck-level one, even when first evaluated inside the shadowing rule. Found on a real deck where a
    /// pair of mirrored rules (colour 1 / colour 2) define the same three local names: the later rule's
    /// definitions were used for both, and one of them never reported.
    #[test]
    fn layers_defined_in_a_rule_are_local_to_it() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nW = C\nU = COPY W\n\
                    RA { v = COPY A\n v }\n\
                    RB { v = COPY B\n v }\n\
                    RW { W = COPY A\n U }\n\
                    RV { W = COPY A\n W }\n\
                    RG { W }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 100, 100)),
            ((2, 0), rect(300, 0, 400, 100)),
            ((2, 0), rect(600, 0, 700, 100)),
            ((3, 0), rect(900, 0, 1000, 100)),
            ((3, 0), rect(1200, 0, 1300, 100)),
            ((3, 0), rect(1500, 0, 1600, 100)),
        ];
        let got: Vec<(String, usize)> = go(deck, &shapes)
            .into_iter()
            .map(|(n, nr, c)| {
                assert!(nr.is_none(), "{n} did not run: {nr:?}");
                (n, c)
            })
            .collect();
        let want = [("RA", 1), ("RB", 2), ("RW", 3), ("RV", 1), ("RG", 3)];
        assert_eq!(got, want.map(|(n, c)| (n.to_string(), c)), "RA: its v is A (1), not RB's B (2); RW: U is the \
            deck-level W = C (3) though RW shadows W; RV: its own W is A; RG: W is C again after RV");
    }

    /// Rule: the comparison is on zero vs nonzero per rule; a rule we did not run is `not-run`, whatever the
    /// other side found; names on one side only are reported as such.
    #[test]
    fn compare_counts_by_rule() {
        let theirs = vyges_loom::deck_results::parse(
            "TOP 1000\nA\n3 3 0 d\nB\n0 0 0 d\nC\n2 2 0 d\nD\n0 0 0 d\nT\n1 1 0 d\n",
        )
        .0;
        let ours = "A\tran\t5\nB\tran\t1\nC\tNOT RUN\t0\tform not run: X\nD\tran\t0\nO\tran\t0\n";
        let rows = compare_counts(&theirs, ours);
        let v: Vec<(&str, &str)> = rows.iter().map(|r| (r.name.as_str(), r.verdict)).collect();
        assert_eq!(v, [("A", "agree"), ("B", "differ"), ("C", "not-run"), ("D", "agree"), ("O", "only-ours"), ("T", "only-theirs")]);
        assert_eq!((rows[2].theirs, rows[2].ours), (Some(2), None), "a rule we did not run keeps their count");
    }

    /// Rule: each result is written with what it measured and the value in microns: an edge pair is a distance,
    /// a lone edge a length, a measured polygon an area (square microns), a window a density fraction; a region
    /// with no measured value and an odd cycle carry `-`.
    #[test]
    fn result_lines_carry_the_measured_value() {
        let e = Marker::Edges { a: [0, 0, 100, 0], b: [0, 40, 100, 40], value: 40 };
        assert_eq!(marker_line("S", &e, false, 1000.0), "S\tkept\tdistance\t0\t0\t0.1\t0.04\t0.04");
        let l = Marker::Edges { a: [0, 0, 250, 0], b: [0, 0, 250, 0], value: 250 };
        assert_eq!(marker_line("L", &l, true, 1000.0), "L\twaived\tlength\t0\t0\t0.25\t0\t0.25");
        let s = Marker::Shape { rect: Rect { x0: 0, y0: 0, x1: 2000, y1: 1000 }, value: 2_000_000 };
        assert!(marker_line("A", &s, false, 1000.0).ends_with("\tarea\t0\t0\t2\t1\t2"));
        let r = Marker::Shape { rect: Rect { x0: 0, y0: 0, x1: 1, y1: 1 }, value: 0 };
        assert!(marker_line("R", &r, false, 1000.0).ends_with("\tregion\t0\t0\t0.001\t0.001\t-"));
        let d = Marker::Window { rect: Rect { x0: 0, y0: 0, x1: 1000, y1: 1000 }, ppm: 250_000 };
        assert!(marker_line("D", &d, false, 1000.0).ends_with("\tdensity\t0\t0\t1\t1\t0.25"));
        // a scale that is not exact in binary (1e-6 / 1e-9) prints as the decimal it stands for
        let per_um = 1e-6 / 1e-9;
        assert_eq!(marker_line("S", &e, false, per_um), "S\tkept\tdistance\t0\t0\t0.1\t0.04\t0.04");
    }

    /// Rule (robustness): a layer with an angled polygon is not read as rectilinear; a rule reading it in a form
    /// with no any-angle reading is NOT RUN, naming the angled shapes, while a rule on another layer still runs.
    /// A drawn layer the exact kernel cannot merge (two edges crossing between grid points) names the layer, the
    /// count and the point.
    #[test]
    fn angled_polygons_make_the_rule_not_run() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER E 3\nRA { A INTERACT B SINGULAR ONLY }\nRB { AREA B < 1 }\nRE { COPY E }\n";
        let shapes = vec![
            ((1, 0), vec![(0, 0), (100, 0), (0, 100)]),
            ((2, 0), rect(0, 0, 10, 10)),
            ((3, 0), vec![(0, 0), (10, 10), (0, 10)]),
            ((3, 0), vec![(0, 3), (10, -7), (10, 3)]),
        ];
        let got = go(deck, &shapes);
        assert!(got[0].1.as_deref().is_some_and(|w| w.contains("1 angled polygon")), "{got:?}");
        assert_eq!((got[1].1.clone(), got[1].2), (None, 1));
        let e = got[2].1.as_deref().unwrap_or_default();
        assert!(e.contains("layer E has 2 polygon(s) with an angled edge: off-grid intersection at (3/2, 3/2)"), "{got:?}");
    }

    /// Rule: booleans, selections and AREA run exactly on angled shapes. A is a 45-degree diamond (half-diagonals
    /// 100), B a box over its right half, C a box clear of it, D a triangle meeting A at one vertex only, S a box
    /// holding A. A result with no angled edge is a rectilinear layer again, so a check runs on it.
    #[test]
    fn angled_booleans_selections_and_area() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nLAYER D 4\nLAYER S 5\n\
                    R1 { A AND B }\nR2 { A NOT B }\nR3 { A INTERACT C }\nR4 { A NOT INTERACT C }\n\
                    R5 { A INTERACT D }\nR6 { A INTERACT D SINGULAR ALSO }\nR7 { A INSIDE B }\nR8 { (A AND B) INSIDE B }\n\
                    R9 { A OUTSIDE C }\nR10 { AREA A < 0.02 }\nR11 { AREA A <= 0.02 }\nR12 { B INTERACT A }\n\
                    R13 { EXT (A OR S) < 0.05 }\nR14 { A XOR (A AND B) }\nR15 { OR A C D }\nR16 { C NOT INSIDE A }\n";
        let shapes = vec![
            ((1, 0), vec![(100, 0), (200, 100), (100, 200), (0, 100)]),
            ((2, 0), rect(100, -10, 300, 210)),
            ((3, 0), rect(400, 0, 500, 100)),
            ((4, 0), vec![(200, 100), (300, 50), (300, 150)]),
            ((5, 0), rect(-10, -10, 390, 300)),
        ];
        let got = go(deck, &shapes);
        let want: Vec<(&str, usize)> = vec![
            ("R1", 1),
            ("R2", 1),
            ("R3", 0),
            ("R4", 1),
            ("R5", 0),
            ("R6", 1),
            ("R7", 0),
            ("R8", 1),
            ("R9", 1),
            ("R10", 0), // 20000 square units is not < 0.02 um^2
            ("R11", 1),
            ("R12", 1),
            ("R13", 0), // A OR S is the box S: rectilinear, so EXT runs
            ("R14", 1), // the left half
            ("R15", 3), // A and D meet at a point only: two polygons, and C a third
            ("R16", 1),
        ];
        for (g, (n, c)) in got.iter().zip(&want) {
            assert_eq!((g.0.as_str(), g.1.as_deref(), g.2), (*n, None, *c), "{got:?}");
        }
    }

    /// Rule: edge forms on angled shapes. A is the 45-degree diamond (half-diagonals 100), B a box over its right
    /// half, C a triangle sharing half of A's lower-right edge, F a triangle whose 1:3 edge crosses G's side
    /// between grid points. ANGLE is exact at 0, 45 and 90 and not run at any other angle on an angled edge.
    #[test]
    fn angled_edge_forms() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER C 3\nLAYER F 4\nLAYER G 5\n\
                    R1 { ANGLE A == 45 }\nR2 { ANGLE A == 0 }\nR3 { ANGLE A > 0 < 90 }\nR4 { ANGLE A == 30 }\n\
                    R5 { A COIN EDGE C }\nR6 { A NOT COIN EDGE C }\nR7 { A TOUCH EDGE C }\nR8 { A NOT TOUCH EDGE C }\n\
                    R9 { A INSIDE EDGE B }\nR10 { A OUTSIDE EDGE B }\nR11 { A NOT INSIDE EDGE B }\nR12 { B COIN EDGE A }\n\
                    R13 { F INSIDE EDGE G }\nR14 { EXT (ANGLE A == 45) < 0.01 }\nR15 { ANGLE C < 45 }\n";
        let shapes = vec![
            ((1, 0), vec![(100, 0), (200, 100), (100, 200), (0, 100)]),
            ((2, 0), rect(100, -10, 300, 210)),
            ((3, 0), vec![(150, 50), (250, 50), (200, 100)]),
            ((4, 0), vec![(1000, 0), (1003, 0), (1000, 1)]),
            ((5, 0), rect(1001, -5, 1002, 5)),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(
            ran,
            [("R1", 4), ("R2", 0), ("R3", 4), ("R5", 1), ("R6", 4), ("R7", 1), ("R8", 3), ("R9", 2), ("R10", 2), ("R11", 2), ("R12", 0), ("R14", 0), ("R15", 1)],
            "{got:?}"
        );
        let why = |n: &str| got.iter().find(|g| g.0 == n).and_then(|g| g.1.clone()).unwrap_or_default();
        assert!(why("R4").contains("exact at 0, 45 and 90 only"), "{got:?}");
        // F's edge x + 3y = 1003 crosses G's right side x = 1002 at y = 1/3
        assert!(why("R13").contains("off-grid intersection at (3006/3, 1/3)"), "{got:?}");
        // an angled edge layer is measured at any angle: the diamond's edges face away from each other
        assert!(why("R14").is_empty(), "{got:?}");
    }

    /// Rule (interpretation, see `any_measure`): EXT / INT / ENC run on angled shapes with a Euclidean measurement
    /// decided exactly. A and the second A bar are two parallel 45-degree bars 170 / sqrt(2) = 120.2 apart;
    /// D is a diamond 500 sqrt(2) = 707.1 across; T a triangle with two 45-degree corners; P a diamond inside
    /// the larger diamond Q by 50 / sqrt(2) = 35.4; X a box outside Q meeting it at one
    /// corner (nothing is around it: no result). With REGION the area between a pair is
    /// output where it is exact with its vertices on the grid; a touching pair, a pair whose edges run past
    /// each other (outside OPPOSITE), and a vertex off the grid are not run by name. The four OPPOSITE bands
    /// around P meet at points only: four polygons. E45, the 45-degree edges of A, is an edge layer measured with
    /// the solid on the left of each edge, as the decks' `EXT (ANGLE M1 == 45) M1` and `INT (ANGLE M1 == 45)`:
    /// each bar is 135 sqrt(2) = 190.9 wide, measured 191 as the reference rounds a parallel pair (KLayout 0.30.4
    /// width: none under 191, both under 192): two bars give two width regions under 0.192, none under 0.191.
    #[test]
    fn angled_ext_int_enc() {
        let deck = "LAYER A 1\nLAYER D 2\nLAYER T 3\nLAYER P 4\nLAYER Q 5\nLAYER X 6\nLAYER N 7\n\
                    R1 { EXT A < 0.121 ABUT < 89 SINGULAR REGION }\nR2 { EXT A < 0.120 ABUT < 90 SINGULAR REGION }\n\
                    R3 { (EXT A < 0.121 ABUT < 90 SINGULAR REGION) NOT INSIDE N }\nR4 { INT D < 0.708 ABUT < 90 SINGULAR REGION }\n\
                    R5 { INT D < 0.707 ABUT < 90 SINGULAR REGION }\nR6 { INT T < 0.01 ABUT < 90 SINGULAR }\nR7 { INT T < 0.01 ABUT < 45 SINGULAR }\n\
                    R8 { INT T < 0.01 ABUT < 90 SINGULAR REGION }\nR9 { ENC P Q < 0.036 ABUT < 90 SINGULAR }\nR10 { ENC P Q < 0.035 ABUT < 90 SINGULAR }\n\
                    R11 { ENC P Q < 0.036 ABUT < 90 SINGULAR REGION }\nR12 { ENC P Q < 0.036 ABUT < 90 OPPOSITE REGION }\n\
                    R13 { ENC X Q < 0.036 ABUT < 90 SINGULAR }\nR14 { EXT A < 0.121 ABUT < 90 CONNECTED REGION }\nR15 { EXT A < 0.121 }\n\
                    E45 = ANGLE A == 45\nR16 { (EXT E45 A < 0.121 REGION) NOT INSIDE N }\nR17 { EXT E45 A < 0.120 REGION }\n\
                    R18 { INT E45 < 0.192 REGION }\nR19 { INT E45 < 0.191 REGION }\nR20 { ENC E45 D < 0.1 ABUT < 90 }\n";
        let shapes = vec![
            ((1, 0), vec![(5000, 5000), (4865, 5135), (6865, 7135), (7000, 7000)]),
            ((1, 0), vec![(4780, 5220), (4645, 5355), (6645, 7355), (6780, 7220)]),
            ((2, 0), vec![(20000, 19500), (20500, 20000), (20000, 20500), (19500, 20000)]),
            ((3, 0), vec![(30000, 0), (31000, 0), (31000, 1000)]),
            ((4, 0), vec![(40000, 40100), (40100, 40000), (40200, 40100), (40100, 40200)]),
            ((5, 0), vec![(39950, 40100), (40100, 39950), (40250, 40100), (40100, 40250)]),
            ((6, 0), rect(40200, 40000, 40400, 40050)),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(
            ran,
            [("R1", 1), ("R2", 0), ("R3", 1), ("R4", 1), ("R5", 0), ("R6", 2), ("R7", 0), ("R9", 4), ("R10", 0), ("R12", 4), ("R13", 0), ("R15", 1), ("R16", 1), ("R17", 0), ("R18", 2), ("R19", 0)],
            "{got:?}"
        );
        let why = |n: &str| got.iter().find(|g| g.0 == n).and_then(|g| g.1.clone()).unwrap_or_default();
        assert!(why("R8").contains("REGION of a touching pair"), "{got:?}");
        assert!(why("R11").contains("run past each other"), "{got:?}");
        assert!(why("R14").contains("A not in the connectivity"), "{got:?}");
        assert!(why("R20").contains("inner edge outside the outer layer"), "{got:?}");
    }

    /// Rule: WITH EDGE needs part of an edge, not a whole one: the corner piece (REGION of INTERSECTING ONLY, legs 25)
    /// has only part of the line's end on its boundary, and `NOT WITH EDGE end` must take it out. The bar's two ends
    /// are 60 long; the square, 100 a side, keeps its four corners.
    #[test]
    fn with_edge_takes_part_of_an_edge() {
        let a = [rect(0, 0, 400, 60), rect(1000, 0, 1100, 100)];
        let near = [rect(10, 5, 12, 7), rect(1005, 5, 1007, 7)];
        for (region, left) in [("REGION", 4), ("REGION EXTENTS", 4)] {
            let k = format!("END = LENGTH A <= 0.08\nK = (INT A <= 0.025 ABUT == 90 INTERSECTING ONLY {region}) NOT WITH EDGE END\n");
            assert_eq!(one(&format!("{k}COPY K"), &a, &near), Ok(left), "{region}");
            assert_eq!(one(&format!("{k}B AND K"), &a, &near), Ok(1), "{region}");
        }
    }

    /// Rule (interpretation, as on orthogonal shapes): TOUCH, ENCLOSE and WITH EDGE select angled polygons exactly.
    /// A holds a diamond D1 (half-diagonals 100) and a second diamond D2 apart; B a triangle sharing half of D1's
    /// lower-right edge from outside; S a triangle inside D1; E the 45-degree edges of B, one on D1's boundary.
    /// TOUCH needs a boundary run of positive length and no area in common; a polygon both overlapping and
    /// touching (P with Q), or meeting the other layer at a point only (P2 with Q3), is not run. WITH WIDTH runs on
    /// an angled polygon only where its box is no wider than the limit (every reading of width at an angle then
    /// agrees: no part is wider).
    #[test]
    fn angled_touch_enclose_with_edge_width() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER S 3\nLAYER P 4\nLAYER Q 5\nLAYER P2 6\nLAYER Q3 7\nE = ANGLE B == 45\n\
                    R1 { A TOUCH B }\nR2 { A NOT TOUCH B }\nR3 { A TOUCH B == 1 }\nR4 { TOUCH A B }\nR5 { A ENCLOSE S }\n\
                    R6 { A NOT ENCLOSE S }\nR7 { A WITH EDGE E }\nR8 { A NOT WITH EDGE E }\nR9 { A WITH WIDTH > 0.5 }\n\
                    R10 { A WITH WIDTH < 0.5 }\nR11 { A WITH WIDTH > 0.1 }\nR12 { P TOUCH Q }\nR13 { P2 TOUCH Q3 }\nR14 { A TOUCH B == 2 }\n";
        let shapes = vec![
            ((1, 0), vec![(100, 0), (200, 100), (100, 200), (0, 100)]),
            ((1, 0), vec![(1100, 0), (1200, 100), (1100, 200), (1000, 100)]),
            ((2, 0), vec![(150, 50), (250, 50), (200, 100)]),
            ((3, 0), vec![(90, 90), (110, 90), (100, 110)]),
            ((4, 0), vec![(3100, 0), (3200, 100), (3100, 200), (3000, 100)]),
            ((5, 0), vec![(3100, 100), (3300, 100), (3300, 300)]),
            ((5, 0), vec![(3050, 0), (3100, 0), (3050, 50)]),
            ((6, 0), vec![(5100, 0), (5200, 100), (5100, 200), (5000, 100)]),
            ((7, 0), vec![(5200, 100), (5300, 50), (5300, 150)]),
        ];
        let got = go(deck, &shapes);
        let ran: Vec<(&str, usize)> = got.iter().filter(|g| g.1.is_none()).map(|g| (g.0.as_str(), g.2)).collect();
        assert_eq!(
            ran,
            [("R1", 1), ("R2", 1), ("R3", 1), ("R4", 1), ("R5", 1), ("R6", 1), ("R7", 1), ("R8", 1), ("R9", 0), ("R10", 2), ("R14", 0)],
            "{got:?}"
        );
        let why = |n: &str| got.iter().find(|g| g.0 == n).and_then(|g| g.1.clone()).unwrap_or_default();
        assert!(why("R11").contains("width at an angle not settled"), "{got:?}");
        assert!(why("R12").contains("both overlapping and touching"), "{got:?}");
        assert!(why("R13").contains("at a point only"), "{got:?}");
    }

    /// Rule: SIZE on angled shapes as the reference flow's checker (KLayout `sized`) gives it, each result below
    /// taken from KLayout 0.30.4 on the same shape. A pentagon whose slanted edge is (-40, 30), length 50, grown by
    /// 30: every corner lands on the grid, the pentagon B. A diamond (45-degree edges) grown by 10: each edge moves
    /// round(10 / sqrt 2) = 7 units on each axis, so (1100, -14) (1214, 100) (1100, 214) (986, 100). A triangle
    /// with a 37-degree corner grown by 10: the corner is cut off 10 beyond each moved edge, (1990, -10)
    /// (1986, 2) (2042, 44) (2050, 40) (2050, -10). Not run, by name, until the reference's snap-rounding merge is
    /// ported: the pentagon, 60 tall, under-over by 30 (KLayout: nothing left), whose shrink pieces cross between
    /// grid points; and a chamfered box shrunk by 6, where KLayout's merge snaps the moved chamfer onto the corner
    /// (53, 27) beside it and squares the corner.
    #[test]
    fn angled_size() {
        let deck = "LAYER A 1\nLAYER B 2\nLAYER D 3\nLAYER T 4\nLAYER E 5\nLAYER F 6\nLAYER C 7\n\
                    R1 { (SIZE A BY 0.03) XOR B }\nR2 { SIZE A BY 0.03 }\nR3 { (SIZE D BY 0.01) XOR E }\n\
                    R4 { (SIZE T BY 0.01) XOR F }\nR5 { SIZE A BY 0.03 UNDEROVER }\nR6 { SIZE C BY -0.006 }\n";
        let shapes = vec![
            ((1, 0), vec![(0, 0), (80, 0), (80, 30), (40, 60), (0, 60)]),
            ((2, 0), vec![(-30, -30), (110, -30), (110, 45), (50, 90), (-30, 90)]),
            ((3, 0), vec![(1100, 0), (1200, 100), (1100, 200), (1000, 100)]),
            ((5, 0), vec![(1100, -14), (1214, 100), (1100, 214), (986, 100)]),
            ((4, 0), vec![(2000, 0), (2040, 0), (2040, 30)]),
            ((6, 0), vec![(1990, -10), (2050, -10), (2050, 40), (2042, 44), (1986, 2)]),
            ((7, 0), vec![(52, 21), (67, 21), (67, 39), (47, 39), (47, 26)]),
        ];
        let got = go(deck, &shapes);
        let c: Vec<(Option<String>, usize)> = got.iter().map(|g| (g.1.clone(), g.2)).collect();
        assert_eq!(c[..4], [(None, 0), (None, 1), (None, 0), (None, 0)], "{got:?}");
        assert!(c[4].0.as_deref().is_some_and(|w| w.contains("off-grid intersection")), "{got:?}");
        assert!(c[5].0.as_deref().is_some_and(|w| w.contains("snap rounding") && w.contains("(53, 27)")), "{got:?}");
    }

    /// Oracle (KLayout, not run by default): SIZE on angled shapes against the reference flow's checker. The cases
    /// come from `tests/data/size_oracle_klayout.py` (KLayout `Region.sized`, default corner mode, on random merged shapes with
    /// 45-degree chamfers, diamonds and other slants); each must give the same region, XOR empty. Run with
    /// `SIZE_ORACLE=cases.txt cargo test -- --ignored size_matches_the_klayout_oracle --nocapture`.
    #[test]
    #[ignore]
    fn size_matches_the_klayout_oracle() {
        let path = std::env::var("SIZE_ORACLE").expect("SIZE_ORACLE names a cases file");
        let text = std::fs::read_to_string(path).unwrap();
        let ring = |l: &str| -> Vec<(i32, i32)> {
            let v: Vec<i32> = l.split_whitespace().skip(1).map(|t| t.parse().unwrap()).collect();
            let mut r: Vec<(i32, i32)> = v.chunks(2).map(|c| (c[0], c[1])).collect();
            r.push(r[0]);
            r
        };
        // KLayout writes hulls clockwise, holes counter-clockwise; ours run the other way round. Each hole goes with
        // the hull around it (the hull its first point lies inside).
        let polys = |hulls: &[Vec<(i32, i32)>], holes: &[Vec<(i32, i32)>]| -> Vec<Polygon> {
            let mut ps: Vec<Polygon> = hulls.iter().map(|h| Polygon { hull: h.iter().rev().copied().collect(), holes: Vec::new() }).collect();
            for h in holes {
                let k = ps.iter().position(|p| point_in_polygon(p, h[0]) == Some(true)).expect("a hole lies in a hull");
                ps[k].holes.push(h.iter().rev().copied().collect());
            }
            ps
        };
        let (mut same, mut differ, mut not_run, mut cases) = (0, 0, 0, 0);
        let mut first_bad: Vec<String> = Vec::new();
        for block in text.split("case ").skip(1) {
            let mut lines = block.lines();
            let head: Vec<i64> = lines.next().unwrap().split_whitespace().map(|t| t.parse().unwrap()).collect();
            let (id, d) = (head[0], head[1] as i32);
            let (mut ih, mut io, mut oh, mut oo) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
            for l in lines {
                match l.split_whitespace().next() {
                    Some("in") => ih.push(ring(l)),
                    Some("inhole") => io.push(ring(l)),
                    Some("out") => oh.push(ring(l)),
                    Some("outhole") => oo.push(ring(l)),
                    _ => {}
                }
            }
            cases += 1;
            let input = polys(&ih, &io);
            let want = polys(&oh, &oo);
            match size_angled(&input, d) {
                Err(e) => {
                    not_run += 1;
                    if std::env::var("SIZE_ORACLE_SHOW_NOT_RUN").is_ok() && first_bad.len() < 12 {
                        first_bad.push(format!("case {id} d {d}: not run: {e}"));
                    }
                }
                Ok(got) => match ba::boolean_polygons(&got, &want, Op::Xor) {
                    Ok(x) if x.is_empty() => same += 1,
                    // KLayout's output crossing itself between grid points: compare the point sets instead
                    Err(crate::layout::boolean_any::Refusal::OffGrid { .. }) if {
                        let key = |ps: &[Polygon]| -> std::collections::BTreeSet<(i32, i32)> { ps.iter().flat_map(|p| p.hull.iter().chain(p.holes.iter().flatten()).copied()).collect() };
                        key(&got) == key(&want)
                    } => same += 1,
                    x => {
                        differ += 1;
                        if first_bad.len() < 12 {
                            first_bad.push(format!("case {id} d {d}: xor {x:?}\n  ours {got:?}\n  klayout {want:?}"));
                        }
                    }
                },
            }
        }
        eprintln!("SIZE oracle: {cases} cases, {same} same, {differ} differ, {not_run} not run");
        for b in &first_bad {
            eprintln!("{b}");
        }
        assert_eq!(differ, 0, "{first_bad:#?}");
    }

    /// Rule: an angled polygon's area is compared exactly, half units included: the triangle (0,0) (1,0) (0,1)
    /// has area 0.5 square units, which is > 0 and < 1 at 1000 units per micron.
    #[test]
    fn angled_area_half_units() {
        let deck = "LAYER A 1\nR1 { AREA A < 0.000001 }\nR2 { AREA A > 0.0000005 }\nR3 { AREA A >= 0.0000005 }\n";
        let got = go(deck, &[((1, 0), vec![(0, 0), (1, 0), (0, 1)])]);
        let c: Vec<usize> = got.iter().map(|g| g.2).collect();
        assert!(got.iter().all(|g| g.1.is_none()), "{got:?}");
        // 0.0000005 um^2 is 0.5 square units: rounds to a limit of 1 (whole units), so > is false and >= true
        assert_eq!(c, [1, 0, 0], "{got:?}");
    }

    /// Rule: option values are written as the deck writes them (90, 0.018), so a not-run reason names them.
    #[test]
    fn option_values_written_plainly() {
        let sy = Symbols { layers: ["A".to_string()].into_iter().collect(), variables: Default::default() };
        let toks = crate::deck::tokens("EXT A < 0.1 OPPOSITE EXTENDED 0.018 ABUT < 90");
        let (h, o) = check_head(&items(&toks, &sy)).unwrap();
        assert_eq!(h, "EXT L < n");
        assert_eq!(o, ["OPPOSITE", "EXTENDED", "0.018", "ABUT < 90"]);
    }

    /// Rule (interpretation): EXT/INT/ENC compare strictly in microns (0.1 = 100 units); a form or option set
    /// not proven yet makes the rule NOT RUN with the form named. ABUT < a for 0 < a <= 90 is ABUT < 90 on
    /// orthogonal shapes (their touching edges meet at 0 or 90 degrees only).
    #[test]
    fn checks_strict_and_unknown_forms_not_run() {
        let deck = "LAYER A 1\nLAYER B 2\nVARIABLE S 0.1\n\
                    E { EXT A < S SINGULAR ABUT < 90 }\nW { INT A < 0.06 ABUT < 90 SINGULAR }\nV { INT A < 0.05 ABUT < 90 SINGULAR }\n\
                    N { A ENC B < 0.02 ABUT < 90 SINGULAR }\nX { EXT A < 0.1 ABUT < 80 SINGULAR }\nY { DFM SPACE A < 0.1 BY INT }\n\
                    RG { EXT A > 0.0437 < 0.0911 ABUT < 90 SINGULAR }\n";
        let shapes = vec![
            ((1, 0), rect(0, 0, 50, 500)),
            ((1, 0), rect(150, 0, 200, 500)),   // 100 from the first: not < 0.1
            ((1, 0), rect(299, 0, 349, 500)),   // 99 from the second: flagged
            ((2, 0), rect(-20, -20, 70, 520)),  // encloses the first by 20: not < 0.02
            ((2, 0), rect(140, -19, 210, 519)), // encloses the second by 10 on x: flagged
        ];
        let r = go(deck, &shapes);
        assert_eq!((r[0].1.clone(), r[0].2), (None, 1), "only the 99 gap");
        assert_eq!((r[1].1.clone(), r[1].2), (None, 3), "all three are 50 wide, 50 < 60");
        assert_eq!((r[2].1.clone(), r[2].2), (None, 0), "50 is not < 50");
        assert!(r[3].1.is_none() && r[3].2 >= 1, "the 10 enclosure: {:?}", r[3]);
        // ABUT < 80 on orthogonal shapes keeps what ABUT < 90 keeps: touching edges meet at 0 or 90 degrees
        assert_eq!((r[4].1.clone(), r[4].2), (None, 1), "as E");
        assert!(r[5].1.as_deref().is_some_and(|w| w.contains("DFM SPACE")), "{:?}", r[5].1);
        // Shielding (decided 2026-12-06): a pair with a shape between them is measured through it. A RANGE still runs only
        // in the OPPOSITE form, never here.
        assert!(r[6].1.as_deref().is_some_and(|w| w.contains("form not run")), "{:?}", r[6]);
    }

    /// Oracle cases (KLayout, not run by default): random rectilinear layouts, an edge layer derived from them, and
    /// the EXT / INT / ENC verdicts on it. `edge_layer_oracle_klayout.py` reads the file and runs KLayout's Edges
    /// space / width / separation / enclosed checks on the same edges. Write with
    /// `EDGE_ORACLE_OUT=cases.txt EDGE_ORACLE_SEED=1 cargo test --release -- --ignored write_edge_layer_klayout_cases`.
    #[test]
    #[ignore]
    fn write_edge_layer_klayout_cases() {
        use std::io::Write;
        let out = std::env::var("EDGE_ORACLE_OUT").unwrap_or_else(|_| "edge_cases.txt".into());
        let seed: u64 = std::env::var("EDGE_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
        let count: usize = std::env::var("EDGE_ORACLE_COUNT").ok().and_then(|s| s.parse().ok()).unwrap_or(1000);
        let mut x = seed.wrapping_mul(0x9e3779b97f4a7c15) | 1;
        let mut rnd = |lo: i32, hi: i32| -> i32 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            lo + ((x >> 33) % (hi - lo + 1) as u64) as i32
        };
        let derive = ["A INSIDE EDGE B", "A OUTSIDE EDGE B", "A NOT COIN EDGE B", "ANGLE A == 0", "A COIN EDGE B"];
        let mut f = std::io::BufWriter::new(std::fs::File::create(&out).unwrap());
        for case in 0..count {
            let span = [40, 120, 400][case % 3];
            let mut shapes: Vec<Shape> = Vec::new();
            let (na, nb) = (rnd(1, 5), rnd(1, 3));
            for layer in std::iter::repeat_n(1i16, na as usize).chain(std::iter::repeat_n(2i16, nb as usize)) {
                let (x0, y0) = (rnd(0, span), rnd(0, span));
                let (w, h) = (rnd(1, span / 3), rnd(1, span / 3));
                shapes.push(((layer, 0), rect(x0, y0, x0 + w, y0 + h)));
            }
            let dv = rnd(1, span / 4);
            let du = f64::from(dv) / 1000.0;
            let der = derive[case % derive.len()];
            let deck = format!(
                "LAYER A 1\nLAYER B 2\nX = {der}\nRX {{ X }}\nEXT {{ EXT X < {du} }}\nINT {{ INT X < {du} }}\n\
                 EXTP {{ EXT X < {du} OPPOSITE }}\nINTP {{ INT X < {du} OPPOSITE }}\nSEP {{ EXT X B < {du} }}\nENC {{ ENC X B < {du} ABUT < 90 }}\n"
            );
            let k = case;
            let dir = std::env::temp_dir().join(format!("edge-oracle-{}-{k}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("d.cal"), &deck).unwrap();
            let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
            let _ = std::fs::remove_dir_all(&dir);
            let mut drawn: Drawn = BTreeMap::new();
            for (k, p) in &shapes {
                drawn.entry(*k).or_default().push(p.clone());
            }
            let runs = run(&st, &drawn, &Texts::new(), 1000.0, &[]).0;
            let get = |n: &str| runs.iter().find(|r| r.name == n).expect("rule");
            let rx = get("RX");
            let Some(_) = rx.not_run.is_none().then_some(()) else { continue };
            writeln!(f, "case {case} {dv} {der}").unwrap();
            for (k, p) in &shapes {
                let (x0, y0, x1, y1) = (p[0].0, p[0].1, p[2].0, p[2].1);
                writeln!(f, "{} {x0} {y0} {x1} {y1}", if k.0 == 1 { "A" } else { "B" }).unwrap();
            }
            for m in &rx.markers {
                if let Marker::Edges { a, .. } = m {
                    writeln!(f, "X {} {} {} {}", a[0], a[1], a[2], a[3]).unwrap();
                }
            }
            for n in ["EXT", "INT", "EXTP", "INTP", "SEP", "ENC"] {
                let r = get(n);
                match &r.not_run {
                    Some(_) => writeln!(f, "check {n} refused").unwrap(),
                    None => {
                        let zero = r.markers.iter().filter(|m| matches!(m, Marker::Edges { value: 0, .. })).count();
                        writeln!(f, "check {n} {} {zero}", r.markers.len()).unwrap();
                    }
                }
            }
        }
    }

    /// Rule (interpretation): with OPPOSITE, SINGULAR and ABUT > 0 < 90 add no pair, with MEASURE ALL as without it: a corner
    /// touch is not opposite. A and B 30 apart side by side; the other two meet at a corner only.
    #[test]
    fn opposite_measure_all_with_singular() {
        let (a, b) = ([rect(0, 0, 100, 100), rect(500, 0, 600, 100)], [rect(130, 0, 230, 100), rect(600, 100, 700, 200)]);
        for o in ["", "SINGULAR ", "ABUT > 0 < 90 ", "ABUT > 0 < 90 SINGULAR ", "ABUT < 90 SINGULAR "] {
            assert_eq!(one(&format!("EXT A B < 0.05 {o}OPPOSITE MEASURE ALL"), &a, &b), Ok(1), "{o}");
            assert_eq!(one(&format!("EXT A B < 0.03 {o}OPPOSITE MEASURE ALL"), &a, &b), Ok(0), "{o}");
        }
    }

    /// EXT with INSIDE ALSO: the check without it where the layers share no area; where they do, a pair found stands, and
    /// with none found, or with REGION, the rule is not run.
    #[test]
    fn spacing_with_inside_also() {
        let a = [rect(0, 0, 100, 100)];
        for o in ["ABUT < 90 SINGULAR INSIDE ALSO", "ABUT < 90 OPPOSITE INSIDE ALSO SINGULAR"] {
            let f = |b: &[Vec<(i32, i32)>]| one(&format!("EXT A B < 0.03 {o}"), &a, b);
            assert_eq!(f(&[rect(120, 0, 200, 100)]), Ok(1), "near");
            assert_eq!(f(&[rect(150, 0, 200, 100)]), Ok(0), "far");
            assert_eq!(f(&[rect(100, 0, 200, 100)]), Ok(1), "abutting");
            assert_eq!(f(&[rect(50, 0, 200, 100), rect(-50, 0, -10, 100)]), Ok(1), "overlapping, and a pair elsewhere");
            assert!(f(&[rect(50, 0, 200, 100)]).is_err(), "overlapping, no pair");
        }
        let region = |b: &[Vec<(i32, i32)>]| one("EXT A B < 0.03 OPPOSITE REGION INSIDE ALSO", &a, b);
        assert_eq!(region(&[rect(120, 0, 200, 100)]), Ok(1));
        assert!(region(&[rect(50, 0, 200, 100), rect(-50, 0, -10, 100)]).is_err());
    }
}
