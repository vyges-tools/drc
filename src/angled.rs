//! Width and space on layers that hold angled (non-Manhattan) polygons.
//!
//! The rectilinear kernel cannot represent a 45-degree or curved edge, so a layer with such a shape
//! is measured here instead, on its true outline. The method follows KLayout's region `width` and
//! `space` checks (0.30.4), which is what photonic decks such as SiEPIC's are written against:
//!
//! 1. **Merge** the layer's polygons (`merge`): split every edge where it meets another, rounding
//!    each crossing to the grid and moving every edge that passes within half a unit of it onto
//!    that point (snap rounding, as KLayout's edge processor does), keep the pieces with material
//!    on exactly one side, orient them with the material on the right (KLayout stores hulls
//!    clockwise), join collinear pieces, and group them into polygons. Outlines that touch at a
//!    corner are one polygon, and each starts at its lowest point.
//! 2. **Pair** edges closer than the limit (`edge_pairs`). `width` pairs edges of the same polygon
//!    only; `space` pairs every edge of the layer, so a notch inside one polygon counts.
//! 3. **Test** each pair (`check`): drop pairs whose edges meet at the angle limit or more, then keep
//!    only the part of each edge that lies on the inner side of the other and within the limit,
//!    measured as a Euclidean distance.
//! 4. **Shield** (`shields`): drop a found pair when another edge cuts straight across the gap
//!    between it, as KLayout does by default.
//!
//! Rounding follows KLayout too: the near part of an edge is rounded half away from zero, a crossing
//! to the nearest grid point with an exact half rounding down, so the parts reported here land on
//! the same integers.
//!
//! Checked against KLayout 0.30.4 on random angled layouts and on the SiEPIC library cells: the
//! merged outlines and the reported edge pairs are identical, with two known exceptions:
//!
//! - `space` on overlapping shapes. KLayout merges such shapes only locally, around each shape and
//!   its neighbours, and its result can differ from the one on the fully merged layer. This module
//!   always measures the fully merged layer, which is KLayout's answer for a merged input and the
//!   more conservative of the two.
//! - Shielding ties above 100 edges. Whether an edge that touches a pair's corner shields it can
//!   depend on which edge of the pair comes first. Below 100 edges the order is the polygon's edge
//!   order, as here; above, KLayout's order follows its scanner's sort, which is not reproduced.

use std::collections::{BTreeMap, BTreeSet};

/// A point in database units.
pub type Pt = (i64, i64);

/// A directed edge. On a merged polygon the material is on the right of `p1 -> p2`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Seg {
    pub p1: Pt,
    pub p2: Pt,
}

/// One found violation: the near part of each edge, and the distance between those parts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Pair {
    pub first: Seg,
    pub second: Seg,
    pub distance: i64,
}

/// Which relation a check measures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Relation {
    /// Material lies between the two edges.
    Width,
    /// Empty space lies between the two edges.
    Space,
}

const EPS: f64 = 1e-10;

/// Rounds half away from zero, as KLayout's coordinate type does.
fn round(v: f64) -> i64 {
    if v > 0.0 {
        (v + 0.5) as i64
    } else {
        (v - 0.5) as i64
    }
}

impl Seg {
    pub fn new(p1: Pt, p2: Pt) -> Seg {
        Seg { p1, p2 }
    }
    fn dx(&self) -> i64 {
        self.p2.0 - self.p1.0
    }
    fn dy(&self) -> i64 {
        self.p2.1 - self.p1.1
    }
    fn is_degenerate(&self) -> bool {
        self.p1 == self.p2
    }
    fn swapped(&self) -> Seg {
        Seg::new(self.p2, self.p1)
    }
    fn sq_len(&self) -> f64 {
        let (x, y) = (self.dx() as f64, self.dy() as f64);
        x * x + y * y
    }
    fn len(&self) -> f64 {
        self.sq_len().sqrt()
    }
    /// The side of `p`: 1 left, 0 on the line, -1 right.
    fn side_of(&self, p: Pt) -> i32 {
        if self.is_degenerate() {
            return 0;
        }
        let v = self.dx() as i128 * (p.1 - self.p1.1) as i128 - self.dy() as i128 * (p.0 - self.p1.0) as i128;
        v.signum() as i32
    }
    fn parallel(&self, o: &Seg) -> bool {
        self.dx() as i128 * o.dy() as i128 == self.dy() as i128 * o.dx() as i128
    }
    /// Signed distance of `p` from the line (positive left), rounded to the grid.
    fn distance(&self, p: Pt) -> i64 {
        if self.is_degenerate() {
            return 0;
        }
        let v = self.dx() as i128 * (p.1 - self.p1.1) as i128 - self.dy() as i128 * (p.0 - self.p1.0) as i128;
        round(v as f64 / round(self.len()) as f64)
    }
    /// Where the line through `other` meets this edge's line, rounded to the grid.
    fn cut_point(&self, other: &Seg) -> Option<Pt> {
        let den = other.dx() as i128 * self.dy() as i128 - other.dy() as i128 * self.dx() as i128;
        if den == 0 {
            return None;
        }
        let num = (other.p1.0 - self.p1.0) as i128 * self.dy() as i128
            - (other.p1.1 - self.p1.1) as i128 * self.dx() as i128;
        let f = num as f64 / den as f64;
        Some((other.p1.0 - round(other.dx() as f64 * f), other.p1.1 - round(other.dy() as f64 * f)))
    }
    fn contains(&self, p: Pt) -> bool {
        if self.is_degenerate() {
            return self.p1 == p;
        }
        self.distance(p).abs() < 1 && dot(sub(p, self.p1), sub(self.p2, self.p1)) >= 0 && dot(sub(p, self.p2), sub(self.p1, self.p2)) >= 0
    }
    fn bbox(&self) -> (i64, i64, i64, i64) {
        (self.p1.0.min(self.p2.0), self.p1.1.min(self.p2.1), self.p1.0.max(self.p2.0), self.p1.1.max(self.p2.1))
    }
}

fn sub(a: Pt, b: Pt) -> Pt {
    (a.0 - b.0, a.1 - b.1)
}
fn dot(a: Pt, b: Pt) -> i128 {
    a.0 as i128 * b.0 as i128 + a.1 as i128 * b.1 as i128
}
fn dist(a: Pt, b: Pt) -> f64 {
    ((a.0 - b.0) as f64).hypot((a.1 - b.1) as f64)
}
fn seg_dot(a: &Seg, b: &Seg) -> i128 {
    a.dx() as i128 * b.dx() as i128 + a.dy() as i128 * b.dy() as i128
}

// ------------------------------------------------------------------------------------------ test

/// The part of `other` on the inner side of `e` and within `d` of it (Euclidean). Both edges are in
/// "width" orientation: the inner side of each is its right. Touching edges count (zero distance is
/// included when the edges touch), as in KLayout's default.
fn euclidian_near_part_of_edge(d: i64, e: &Seg, other: &Seg) -> Option<Seg> {
    let mut g = *other;
    let (s1, s2) = if e.is_degenerate() {
        if g.contains(e.p1) {
            (0, 0)
        } else {
            (-1, -1)
        }
    } else {
        (e.side_of(g.p1), e.side_of(g.p2))
    };
    let thr = if include_zero_when_touching(e, &g) { 0 } else { -1 };

    // the part of `other` on the inner (right) side of e
    if s1 > thr && s2 > thr {
        return None;
    } else if s2 > thr {
        g = Seg::new(g.p1, g.cut_point(e)?);
    } else if s1 > thr {
        g = Seg::new(g.cut_point(e)?, g.p2);
    }

    let dd = d as f64;
    if g.is_degenerate() {
        if e.is_degenerate() {
            return (dist(e.p1, g.p1) < dd).then_some(g);
        }
        let o = g.p1;
        if e.side_of(o) > thr {
            return None;
        }
        let a = e.sq_len();
        let b = dot(sub(e.p1, o), (e.dx(), e.dy())) as f64 / a;
        let c = (dist(e.p1, o).powi(2) - dd * dd) / a;
        let s = b * b - c;
        if s >= -EPS {
            let l1 = (-b - s.sqrt()).max(0.0);
            let l2 = (-b + s.sqrt()).min(1.0);
            if l1 <= l2 {
                return Some(g);
            }
        }
        return None;
    }

    // body interaction (the band of width d inside e)
    let (mut l1, mut l2) = (f64::MAX, -f64::MAX);
    if e.parallel(&g) {
        if (e.distance(g.p1) as f64).abs() >= dd {
            return None;
        }
    } else {
        let ef = 1.0 / e.len();
        let en = (ef * e.dy() as f64, -ef * e.dx() as f64);
        let e1d = (e.p1.0 as f64 + en.0 * dd, e.p1.1 as f64 + en.1 * dd);
        let (gdx, gdy, edx, edy) = (g.dx() as f64, g.dy() as f64, e.dx() as f64, e.dy() as f64);
        let det = gdx * edy - gdy * edx;
        let vp = |ax: f64, ay: f64, bx: f64, by: f64| ax * by - ay * bx;
        let mut lp1 = vp(e1d.0 - g.p1.0 as f64, e1d.1 - g.p1.1 as f64, edx, edy) / det;
        let mut lp2 = vp((e.p1.0 - g.p1.0) as f64, (e.p1.1 - g.p1.1) as f64, edx, edy) / det;
        if lp1 > lp2 {
            std::mem::swap(&mut lp1, &mut lp2);
        }
        if seg_dot(e, &g) == 0 {
            if g.side_of(e.p1) * g.side_of(e.p2) <= 0 {
                l1 = lp1;
                l2 = lp2;
            }
        } else {
            let det2 = vp(gdx, gdy, en.0, en.1);
            let mut lt1 = vp((e.p1.0 - g.p1.0) as f64, (e.p1.1 - g.p1.1) as f64, en.0, en.1) / det2;
            let mut lt2 = vp((e.p2.0 - g.p1.0) as f64, (e.p2.1 - g.p1.1) as f64, en.0, en.1) / det2;
            if lt1 > lt2 {
                std::mem::swap(&mut lt1, &mut lt2);
            }
            let (ll1, ll2) = (lp1.max(lt1), lp2.min(lt2));
            if ll1 <= ll2 {
                l1 = ll1;
                l2 = ll2;
            }
        }
    }

    // the circles of radius d around e's end points
    for o in [e.p1, e.p2] {
        let a = g.sq_len();
        let b = dot(sub(g.p1, o), (g.dx(), g.dy())) as f64 / a;
        let c = (dist(g.p1, o).powi(2) - dd * dd) / a;
        let s = b * b - c;
        if s >= -EPS {
            l1 = l1.min(-b - s.sqrt());
            l2 = l2.max(-b + s.sqrt());
        }
    }
    let (l1, l2) = (l1.max(0.0), l2.min(1.0));
    if l1 > l2 - EPS {
        return None;
    }
    let at = |l: f64| (g.p1.0 + round(g.dx() as f64 * l), g.p1.1 + round(g.dy() as f64 * l));
    Some(Seg::new(at(l1), at(l2)))
}

/// Zero distance counts only when the edges touch (KLayout's default mode).
fn include_zero_when_touching(a: &Seg, b: &Seg) -> bool {
    // collinear edges that overlap, or an end of `b` on `a`'s line where the two do not simply
    // continue one another
    let (s1, s2) = (a.side_of(b.p1), a.side_of(b.p2));
    let collinear = s1 == 0 && s2 == 0;
    let end_on_line = (s1 == 0 || s2 == 0) && a.p1 != b.p2 && a.p2 != b.p1;
    (collinear || end_on_line) && intersect(a, b)
}

fn crossed_by(a: &Seg, b: &Seg) -> bool {
    let (s1, s2) = (a.side_of(b.p1), a.side_of(b.p2));
    s1 * s2 <= 0
}

fn intersect(a: &Seg, b: &Seg) -> bool {
    if a.is_degenerate() {
        return b.contains(a.p1);
    }
    if b.is_degenerate() {
        return a.contains(b.p1);
    }
    let (ba, bb) = (a.bbox(), b.bbox());
    if ba.2 < bb.0 || bb.2 < ba.0 || ba.3 < bb.1 || bb.3 < ba.1 {
        return false;
    }
    let ortho = |s: &Seg| s.dx() == 0 || s.dy() == 0;
    if ortho(a) && ortho(b) {
        return true;
    }
    crossed_by(a, b) && crossed_by(b, a)
}

/// Tests one pair of polygon edges (material on the right) for `rel` at distance `d`, skipping
/// pairs whose edges meet at `ignore_angle` degrees or more. Returns the near parts, oriented as the
/// input edges are.
pub fn check(rel: Relation, d: i64, ignore_angle: f64, a: &Seg, b: &Seg) -> Option<(Seg, Seg)> {
    if a.is_degenerate() || b.is_degenerate() {
        // points always take part (identical points are dropped only in zero-distance modes other
        // than the default one used here)
    } else if ignore_angle == 90.0 {
        if seg_dot(a, b) >= 0 {
            return None;
        }
    } else {
        let c = -(seg_dot(a, b) as f64) / (a.len() * b.len());
        if c < (ignore_angle * std::f64::consts::PI / 180.0).cos() + 1e-10 {
            return None;
        }
    }
    // to "width" orientation: for space, the outer side is the one that must face the other edge
    let (an, bn) = match rel {
        Relation::Width => (*a, *b),
        Relation::Space => (a.swapped(), b.swapped()),
    };
    let second = euclidian_near_part_of_edge(d, &an, &bn)?;
    let first = euclidian_near_part_of_edge(d, &bn, &an)?;
    Some(match rel {
        Relation::Width => (first, second),
        Relation::Space => (first.swapped(), second.swapped()),
    })
}

/// Does edge `q` cut straight across the gap of the found pair `(f, s)`? Both connecting edges of
/// the pair (first's start to second's end, second's start to first's end) must be crossed.
fn shields(f: &Seg, s: &Seg, q: &Seg) -> bool {
    let pe1 = Seg::new(f.p1, s.p2);
    let pe2 = Seg::new(s.p1, f.p2);
    match (intersect_point(&pe1, q), intersect_point(&pe2, q)) {
        (Some(i1), Some(i2)) => i1 != i2 || (pe1.side_of(q.p1) != 0 && pe2.side_of(q.p2) != 0),
        _ => false,
    }
}

/// The point where two edges meet, if they do, as KLayout's edge intersection gives it: an end of
/// one edge lying on the other (within half a grid unit) is that end point, and a true crossing is
/// rounded to the nearest grid point, an exact half rounding down (`div_exact`).
fn intersect_point(a: &Seg, b: &Seg) -> Option<Pt> {
    if a.is_degenerate() {
        return b.contains(a.p1).then_some(a.p1);
    }
    if b.is_degenerate() {
        return a.contains(b.p1).then_some(b.p1);
    }
    let (ba, bb) = (a.bbox(), b.bbox());
    if ba.2 < bb.0 || bb.2 < ba.0 || ba.3 < bb.1 || bb.3 < ba.1 {
        return None;
    }
    let ortho = |s: &Seg| s.dx() == 0 || s.dy() == 0;
    if ortho(a) && ortho(b) {
        return Some((ba.0.max(bb.0), ba.1.max(bb.1)));
    }
    if !line_crosses(a, b) {
        return None;
    }
    // where a's ends lie against b's line
    let vp = |p: Pt| (b.p2.0 - b.p1.0) as i128 * (p.1 - b.p1.1) as i128 - (b.p2.1 - b.p1.1) as i128 * (p.0 - b.p1.0) as i128;
    let (va, vb) = (vp(a.p1), vp(a.p2));
    let mut res = true;
    let mut ends_on_edge = false;
    if va < 0 {
        res = false;
    } else if va == 0 {
        ends_on_edge = true;
    }
    if vb > 0 {
        res = !res;
    } else if vb == 0 {
        ends_on_edge = true;
    }
    if ends_on_edge {
        return [(a, b.p1), (a, b.p2), (b, a.p1), (b, a.p2)].into_iter().find(|(s, p)| s.contains(*p)).map(|(_, p)| p);
    }
    if !res {
        return None;
    }
    let (xa, xb) = (va.abs(), vb.abs());
    Some((a.p1.0 + div_exact(a.dx(), xa, xa + xb), a.p1.1 + div_exact(a.dy(), xa, xa + xb)))
}

/// `a * b / d` rounded to the nearest integer, an exact half rounding down (`b`, `d` > 0).
fn div_exact(a: i64, b: i128, d: i128) -> i64 {
    if a < 0 {
        -(((-a) as i128 * b + d / 2) / d) as i64
    } else {
        ((a as i128 * b + (d - 1) / 2) / d) as i64
    }
}

/// Does the line through `a` separate `b`'s ends, or pass through one of them? (KLayout's
/// `crossed_by`, which tests the line, not the segment.)
fn line_crosses(a: &Seg, b: &Seg) -> bool {
    let (s1, s2) = (a.side_of(b.p1), a.side_of(b.p2));
    s1 == 0 || s2 == 0 || s1 != s2
}

/// KLayout's edge order: by start point, then end point, a point by y then x.
fn edge_lt(a: &Seg, b: &Seg) -> bool {
    let k = |s: &Seg| (s.p1.1, s.p1.0, s.p2.1, s.p2.0);
    k(a) < k(b)
}

/// Is `p` within the edge's box and exactly on its line (any point of the box, for an
/// axis-parallel edge)?
fn on_exact(e: &Seg, p: Pt) -> bool {
    let b = e.bbox();
    if p.0 < b.0 || p.0 > b.2 || p.1 < b.1 || p.1 > b.3 {
        return false;
    }
    e.dx() == 0 || e.dy() == 0 || e.side_of(p) == 0
}

/// Is `p` (not an end point) within half a unit of the edge, inside its box? An exact half counts
/// on one side only, so that a point is never claimed by two parallel neighbours.
fn on_fuzzy(e: &Seg, p: Pt) -> bool {
    if p == e.p1 || p == e.p2 {
        return false;
    }
    let b = e.bbox();
    if p.0 < b.0 || p.0 > b.2 || p.1 < b.1 || p.1 > b.3 {
        return false;
    }
    if e.dx() == 0 || e.dy() == 0 {
        return true;
    }
    let falling = (e.dx() < 0 && e.dy() > 0) || (e.dx() > 0 && e.dy() < 0);
    let off: Pt = if falling { (1, 1) } else { (-1, 1) };
    let vp = |a: Pt, b: Pt| a.0 as i128 * b.1 as i128 - a.1 as i128 * b.0 as i128;
    let d = (e.dx(), e.dy());
    let a1 = 2 * vp(sub(p, e.p1), d);
    let a2 = vp(off, d);
    let with_equal = falling && (a1 < 0) != (a2 < 0);
    let (a1, a2) = (a1.abs(), a2.abs());
    a1 < a2 || (a1 == a2 && with_equal)
}

/// A pair is "normalized" before the shielding test: the edges are made antiparallel (by turning
/// the first round when that gives the larger quadrangle), and both are turned when needed so the
/// four points run clockwise. A pair with no area falls back to direction and side tests.
fn normalized(f: &Seg, s: &Seg) -> (Seg, Seg) {
    let vp = |a: Pt, b: Pt| a.0 as i128 * b.1 as i128 - a.1 as i128 * b.0 as i128;
    let (mut f, mut s) = (*f, *s);
    let mut a1 = vp(sub(f.p2, s.p2), sub(f.p1, s.p1));
    let a2 = vp(sub(f.p1, s.p2), sub(f.p2, s.p1));
    if a2.abs() > a1.abs() {
        f = f.swapped();
        a1 = a2;
    }
    if a1 < 0 {
        f = f.swapped();
        s = s.swapped();
    } else if a1 == 0 {
        if seg_dot(&f, &s) > 0 {
            f = f.swapped();
        }
        // both tests, to cover degenerate edges
        if f.side_of(s.p1) > 0 || s.side_of(f.p1) > 0 {
            f = f.swapped();
            s = s.swapped();
        }
    }
    (f, s)
}

fn near(a: &Seg, b: &Seg, d: i64) -> bool {
    let (x, y) = (a.bbox(), b.bbox());
    x.0 - d <= y.2 && y.0 <= x.2 + d && x.1 - d <= y.3 && y.1 <= x.3 + d
}

/// The shortest distance between two segments, rounded to the grid.
fn seg_distance(a: &Seg, b: &Seg) -> i64 {
    if intersect(a, b) {
        return 0;
    }
    let pd = |p: Pt, s: &Seg| -> f64 {
        if s.is_degenerate() {
            return dist(p, s.p1);
        }
        let t = (dot(sub(p, s.p1), (s.dx(), s.dy())) as f64 / s.sq_len()).clamp(0.0, 1.0);
        let q = (s.p1.0 as f64 + t * s.dx() as f64, s.p1.1 as f64 + t * s.dy() as f64);
        (p.0 as f64 - q.0).hypot(p.1 as f64 - q.1)
    };
    round(pd(a.p1, b).min(pd(a.p2, b)).min(pd(b.p1, a)).min(pd(b.p2, a)))
}

/// Every violation of `rel` at `d` among `polys` (merged, material on the right). `Width` pairs
/// edges of one polygon only; `Space` pairs all edges. Found pairs that another edge shields are
/// dropped.
pub fn edge_pairs(rel: Relation, d: i64, ignore_angle: f64, polys: &[Vec<Seg>]) -> Vec<Pair> {
    let groups: Vec<Vec<Seg>> = match rel {
        Relation::Width => polys.to_vec(),
        Relation::Space => vec![polys.iter().flatten().copied().collect()],
    };
    let mut out = Vec::new();
    for edges in &groups {
        out.extend(group_pairs(rel, d, ignore_angle, edges));
    }
    out
}

fn group_pairs(rel: Relation, d: i64, ignore_angle: f64, edges: &[Seg]) -> Vec<Pair> {
    // candidate pairs: bounding boxes within d, found with a sweep over x
    let mut order: Vec<usize> = (0..edges.len()).collect();
    order.sort_by_key(|&i| edges[i].bbox().0);
    let mut cand: Vec<(usize, usize)> = Vec::new();
    for (k, &i) in order.iter().enumerate() {
        let xi = edges[i].bbox().2 + d;
        for &j in &order[k + 1..] {
            if edges[j].bbox().0 > xi {
                break;
            }
            if near(&edges[i], &edges[j], d) {
                cand.push((i.min(j), i.max(j)));
            }
        }
    }
    // pass 0: test every candidate pair
    let mut found: Vec<(usize, usize, Seg, Seg)> = Vec::new();
    for &(i, j) in &cand {
        if let Some((f, s)) = check(rel, d, ignore_angle, &edges[i], &edges[j]) {
            found.push((i, j, f, s));
        }
    }
    // pass 1: shielding. A pair found on edge i is dropped when another edge near i (not its own
    // partner) cuts across its gap.
    let mut by_edge: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (n, &(i, j, _, _)) in found.iter().enumerate() {
        by_edge.entry(i).or_default().push(n);
        by_edge.entry(j).or_default().push(n);
    }
    let mut discarded = vec![false; found.len()];
    for &(o1, o2) in &cand {
        for (a, b) in [(o1, o2), (o2, o1)] {
            let Some(ns) = by_edge.get(&a) else { continue };
            let theirs: BTreeSet<usize> = by_edge.get(&b).map(|v| v.iter().copied().collect()).unwrap_or_default();
            for &n in ns {
                if discarded[n] || theirs.contains(&n) {
                    continue;
                }
                let (f, s) = normalized(&found[n].2, &found[n].3);
                if shields(&f, &s, &edges[b]) {
                    discarded[n] = true;
                }
            }
        }
    }
    found
        .into_iter()
        .zip(discarded)
        .filter(|(_, x)| !x)
        .map(|((_, _, f, s), _)| Pair { first: f, second: s, distance: seg_distance(&f, &s) })
        .collect()
}

// ----------------------------------------------------------------------------------------- merge

/// Is `p` (a point that may lie between grid points) inside the closed ring `r`? Even-odd.
fn inside_ring(p: (f64, f64), r: &[Pt]) -> bool {
    let mut c = false;
    let n = r.len();
    for k in 0..n {
        let (a, b) = (r[k], r[(k + 1) % n]);
        let (ay, by) = (a.1 as f64, b.1 as f64);
        if (ay > p.1) != (by > p.1) {
            let x = a.0 as f64 + (p.1 - ay) / (by - ay) * (b.0 - a.0) as f64;
            if p.0 < x {
                c = !c;
            }
        }
    }
    c
}

fn ring_area2(r: &[Pt]) -> i128 {
    let n = r.len();
    (0..n)
        .map(|k| {
            let (a, b) = (r[k], r[(k + 1) % n]);
            a.0 as i128 * b.1 as i128 - b.0 as i128 * a.1 as i128
        })
        .sum()
}

/// The merged polygons of `polys` (each a closed ring, either orientation, the closing point
/// optional). A point is material when any input ring contains it. Each result polygon is its edge
/// list, material on the right, hull and holes together.
pub fn merge(polys: &[Vec<(i32, i32)>]) -> Vec<Vec<Seg>> {
    let rings: Vec<Vec<Pt>> = polys
        .iter()
        .map(|p| {
            let mut r: Vec<Pt> = p.iter().map(|&(x, y)| (x as i64, y as i64)).collect();
            if r.len() > 1 && r.first() == r.last() {
                r.pop();
            }
            r.dedup();
            r
        })
        .filter(|r| r.len() >= 3 && ring_area2(r) != 0)
        .collect();
    let mut edges: Vec<Seg> = Vec::new();
    let mut edge_ring: Vec<usize> = Vec::new();
    for (ri, r) in rings.iter().enumerate() {
        for k in 0..r.len() {
            let s = Seg::new(r[k], r[(k + 1) % r.len()]);
            if !s.is_degenerate() {
                edges.push(s);
                edge_ring.push(ri);
            }
        }
    }
    // split points: where edges cross or touch, and the ends of collinear overlaps. Each keeps its
    // exact position along its edge (0..1) next to the grid point it rounds to: the side tests below
    // use the exact one, on the original edge, since a rounded point can sit off that edge's line.
    let mut cuts: Vec<Vec<(f64, Pt)>> = edges.iter().map(|e| vec![(0.0, e.p1), (1.0, e.p2)]).collect();
    let along = |e: &Seg, p: (f64, f64)| ((p.0 - e.p1.0 as f64) * e.dx() as f64 + (p.1 - e.p1.1 as f64) * e.dy() as f64) / e.sq_len();
    let mut weak: BTreeSet<Pt> = BTreeSet::new();
    let mut order: Vec<usize> = (0..edges.len()).collect();
    order.sort_by_key(|&i| edges[i].bbox().0);
    for (k, &i) in order.iter().enumerate() {
        let xi = edges[i].bbox().2;
        for &j in &order[k + 1..] {
            if edges[j].bbox().0 > xi {
                break;
            }
            let (a, b) = (edges[i], edges[j]);
            if !intersect(&a, &b) {
                continue;
            }
            if a.parallel(&b) {
                for p in [b.p1, b.p2] {
                    if a.contains(p) {
                        cuts[i].push((along(&a, (p.0 as f64, p.1 as f64)), p));
                    }
                }
                for p in [a.p1, a.p2] {
                    if b.contains(p) {
                        cuts[j].push((along(&b, (p.0 as f64, p.1 as f64)), p));
                    }
                }
            } else if a.p1 != b.p1 && a.p2 != b.p1 && a.p1 != b.p2 && a.p2 != b.p2 {
                // a crossing, rounded the same way whichever edge comes first
                let (e1, e2) = if edge_lt(&a, &b) { (a, b) } else { (b, a) };
                if let Some(p) = intersect_point(&e1, &e2) {
                    weak.insert(p);
                }
            }
        }
    }
    // snap rounding, as KLayout's edge processor does it: a rounded crossing goes into every edge
    // that passes within half a unit of it ("strong" when that moves the edge off its line; for a
    // horizontal edge only a point exactly on it qualifies, which is how KLayout's scanline rebuilds
    // horizontals). A vertex near (not on) another edge is an attractor: it is taken by every edge
    // of its group once any of them has a strong cut, since the edge then moves anyway.
    let mut strong = vec![false; edges.len()];
    for &wp in &weak {
        for (k, e) in edges.iter().enumerate() {
            if on_fuzzy(e, wp) {
                cuts[k].push((along(e, (wp.0 as f64, wp.1 as f64)).clamp(0.0, 1.0), wp));
                strong[k] |= !on_exact(e, wp);
            }
        }
    }
    let mut groups: Vec<(Pt, Vec<usize>)> = Vec::new();
    for (i, c1) in edges.iter().enumerate() {
        let mut group = Vec::new();
        for (k, c2) in edges.iter().enumerate() {
            if k == i || (c1.parallel(c2) && c1.side_of(c2.p1) == 0) || !on_fuzzy(c2, c1.p1) {
                continue;
            }
            if on_exact(c2, c1.p1) {
                cuts[k].push((along(c2, (c1.p1.0 as f64, c1.p1.1 as f64)).clamp(0.0, 1.0), c1.p1));
                strong[k] = true;
            } else if c2.dy() != 0 {
                group.push(k);
            }
        }
        if !group.is_empty() {
            groups.push((c1.p1, group));
        }
    }
    let mut taken = vec![false; groups.len()];
    loop {
        let mut changed = false;
        for (g, (p, ks)) in groups.iter().enumerate() {
            if taken[g] || !ks.iter().any(|&k| strong[k]) {
                continue;
            }
            taken[g] = true;
            changed = true;
            for &k in ks {
                cuts[k].push((along(&edges[k], (p.0 as f64, p.1 as f64)).clamp(0.0, 1.0), *p));
                strong[k] = true;
            }
        }
        if !changed {
            break;
        }
    }
    for cs in &mut cuts {
        cs.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
        cs.dedup_by(|a, b| a.1 == b.1);
    }
    // the input rings as snapped, each edge replaced by its chain of pieces. Which side of a piece
    // is material is decided against these, as KLayout's scanline works on the snapped edges: the
    // pieces then close into rings even where snapping moved an edge across a nearby point.
    let mut snapped: Vec<Vec<Pt>> = vec![Vec::new(); rings.len()];
    for (k, cs) in cuts.iter().enumerate() {
        let r = &mut snapped[edge_ring[k]];
        for &(_, p) in &cs[..cs.len() - 1] {
            if r.last() != Some(&p) {
                r.push(p);
            }
        }
    }
    let rbox: Vec<(i64, i64, i64, i64)> = snapped
        .iter()
        .map(|r| {
            let xs = r.iter().map(|p| p.0);
            let ys = r.iter().map(|p| p.1);
            (xs.clone().min().unwrap_or(0), ys.clone().min().unwrap_or(0), xs.max().unwrap_or(0), ys.max().unwrap_or(0))
        })
        .collect();
    let material = |p: (f64, f64)| {
        snapped.iter().zip(&rbox).any(|(r, b)| {
            p.0 >= b.0 as f64 && p.0 <= b.2 as f64 && p.1 >= b.1 as f64 && p.1 <= b.3 as f64 && inside_ring(p, r)
        })
    };
    let mut pieces: BTreeSet<Seg> = BTreeSet::new();
    for cs in &cuts {
        for w in cs.windows(2) {
            let s = Seg::new(w[0].1, w[1].1);
            if s.is_degenerate() {
                continue;
            }
            let l = s.len();
            let n = (-(s.dy() as f64) / l * 1e-3, s.dx() as f64 / l * 1e-3); // left normal
            let m = ((s.p1.0 + s.p2.0) as f64 / 2.0, (s.p1.1 + s.p2.1) as f64 / 2.0);
            let left = material((m.0 + n.0, m.1 + n.1));
            let right = material((m.0 - n.0, m.1 - n.1));
            match (left, right) {
                (false, true) => {
                    pieces.insert(s);
                }
                (true, false) => {
                    pieces.insert(s.swapped());
                }
                _ => {}
            }
        }
    }
    // a piece met by its own reverse is a zero-width spike left by snapping: no boundary
    let spikes: Vec<Seg> = pieces.iter().filter(|s| pieces.contains(&s.swapped())).copied().collect();
    for s in &spikes {
        pieces.remove(s);
    }
    group(pieces.into_iter().collect())
}

/// Joins collinear pieces and groups the edges into polygons: rings that share a point are one
/// polygon, and a hole joins the smallest hull around it.
fn group(pieces: Vec<Seg>) -> Vec<Vec<Seg>> {
    // walk rings: at each point take the outgoing piece that turns most to the right, which keeps
    // the material on the right and closes the smallest loop
    let mut out_of: BTreeMap<Pt, Vec<usize>> = BTreeMap::new();
    for (k, s) in pieces.iter().enumerate() {
        out_of.entry(s.p1).or_default().push(k);
    }
    let mut used = vec![false; pieces.len()];
    let mut rings: Vec<Vec<Pt>> = Vec::new();
    for start in 0..pieces.len() {
        if used[start] {
            continue;
        }
        let mut ring = vec![pieces[start].p1];
        let mut cur = start;
        used[cur] = true;
        loop {
            let at = pieces[cur].p2;
            if at == pieces[start].p1 {
                break;
            }
            ring.push(at);
            let din = (pieces[cur].dx() as f64, pieces[cur].dy() as f64);
            let next = out_of.get(&at).into_iter().flatten().copied().filter(|&k| !used[k]).min_by(|&a, &b| {
                let turn = |k: usize| {
                    let (x, y) = (pieces[k].dx() as f64, pieces[k].dy() as f64);
                    // angle from the incoming direction, counter-clockwise; smallest = rightmost
                    let a = (din.0 * y - din.1 * x).atan2(din.0 * x + din.1 * y);
                    if a <= -std::f64::consts::PI + 1e-12 { std::f64::consts::PI } else { a }
                };
                turn(a).partial_cmp(&turn(b)).unwrap_or(std::cmp::Ordering::Equal)
            });
            let Some(n) = next else { break };
            used[n] = true;
            cur = n;
        }
        // drop collinear points
        let mut r: Vec<Pt> = Vec::new();
        let m = ring.len();
        for k in 0..m {
            let (p, c, n) = (ring[(k + m - 1) % m], ring[k], ring[(k + 1) % m]);
            let cr = (c.0 - p.0) as i128 * (n.1 - c.1) as i128 - (c.1 - p.1) as i128 * (n.0 - c.0) as i128;
            if cr != 0 || dot(sub(c, p), sub(n, c)) < 0 {
                r.push(c);
            }
        }
        if r.len() >= 3 {
            // start at the lowest point (y, then x), as KLayout's polygons do: below 100 edges its
            // scanner offers pairs in this edge order, and the first edge of a pair decides one side
            // of the shielding test
            let lo = (0..r.len()).min_by_key(|&k| (r[k].1, r[k].0)).expect("ring has points");
            r.rotate_left(lo);
            rings.push(r);
        }
    }
    // hulls are clockwise (negative area), holes counter-clockwise
    let (hulls, holes): (Vec<usize>, Vec<usize>) = (0..rings.len()).partition(|&k| ring_area2(&rings[k]) < 0);
    let mut members: Vec<Vec<usize>> = hulls.iter().map(|&h| vec![h]).collect();
    for &h in &holes {
        let p = rings[h][0];
        // a point just inside the hole's own material side is the hull's material
        let probe = (p.0 as f64, p.1 as f64);
        let best = hulls
            .iter()
            .enumerate()
            .filter(|(_, &k)| inside_ring(probe, &rings[k]) || rings[k].contains(&p))
            .min_by_key(|(_, &k)| -ring_area2(&rings[k]));
        if let Some((slot, _)) = best {
            members[slot].push(h);
        }
    }
    // outlines that touch at a point are one polygon (KLayout merges with corners joined)
    let mut root: Vec<usize> = (0..members.len()).collect();
    fn find(root: &mut [usize], mut k: usize) -> usize {
        while root[k] != k {
            root[k] = root[root[k]];
            k = root[k];
        }
        k
    }
    let mut owner: BTreeMap<Pt, usize> = BTreeMap::new();
    for (slot, ks) in members.iter().enumerate() {
        for &k in ks {
            for &p in &rings[k] {
                if let Some(&o) = owner.get(&p) {
                    let (a, b) = (find(&mut root, o), find(&mut root, slot));
                    root[a.max(b)] = a.min(b);
                } else {
                    owner.insert(p, slot);
                }
            }
        }
    }
    let mut joined: Vec<Vec<usize>> = vec![Vec::new(); members.len()];
    for (slot, ks) in members.into_iter().enumerate() {
        let r = find(&mut root, slot);
        joined[r].extend(ks);
    }
    joined
        .into_iter()
        .filter(|ks| !ks.is_empty())
        .map(|ks| {
            ks.into_iter()
                .flat_map(|k| {
                    let r = &rings[k];
                    (0..r.len()).map(move |i| Seg::new(r[i], r[(i + 1) % r.len()]))
                })
                .collect()
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rect(x0: i32, y0: i32, x1: i32, y1: i32) -> Vec<(i32, i32)> {
        vec![(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
    }

    // A 30-wide neck in a 100-wide wire, drawn with 45-degree shoulders: width 69 must find it.
    fn neck() -> Vec<(i32, i32)> {
        vec![(0, 0), (200, 0), (235, 35), (265, 35), (300, 0), (500, 0), (500, 100), (300, 100), (265, 65), (235, 65), (200, 100), (0, 100)]
    }

    #[test]
    fn merged_rectangle_is_clockwise_with_four_edges() {
        let m = merge(&[rect(0, 0, 100, 50)]);
        assert_eq!(m.len(), 1);
        assert_eq!(m[0].len(), 4, "{:?}", m[0]);
        let r: Vec<Pt> = m[0].iter().map(|s| s.p1).collect();
        assert!(ring_area2(&r) < 0, "material must be on the right: {r:?}");
    }

    #[test]
    fn overlapping_and_abutting_shapes_merge_to_one_outline() {
        // two overlapping rectangles and a third abutting edge to edge: one L-shaped polygon
        let m = merge(&[rect(0, 0, 100, 50), rect(50, 0, 150, 50), rect(150, 0, 200, 200)]);
        assert_eq!(m.len(), 1, "{m:?}");
        assert_eq!(m[0].len(), 6, "{:?}", m[0]);
    }

    #[test]
    fn hole_joins_its_hull() {
        // a ring drawn as one outer and one inner polygon is not how GDS draws holes, so draw it as
        // four bars around a gap
        let m = merge(&[rect(0, 0, 300, 100), rect(0, 200, 300, 300), rect(0, 0, 100, 300), rect(200, 0, 300, 300)]);
        assert_eq!(m.len(), 1, "{m:?}");
        assert_eq!(m[0].len(), 8, "hull and hole: {:?}", m[0]);
    }

    #[test]
    fn angled_neck_is_a_width_violation() {
        let m = merge(&[neck()]);
        let v = edge_pairs(Relation::Width, 69, 90.0, &m);
        assert!(!v.is_empty(), "the 30-wide neck must be found");
        assert!(v.iter().all(|p| p.distance < 69), "{v:?}");
        assert!(v.iter().any(|p| p.distance == 30), "{v:?}");
        // and the wide body alone is clean
        let ok = merge(&[rect(0, 0, 500, 100)]);
        assert!(edge_pairs(Relation::Width, 69, 90.0, &ok).is_empty());
    }

    #[test]
    fn angled_gap_is_a_space_violation_and_a_wide_one_is_not() {
        let tri = |dx: i32| vec![(dx, 0), (dx + 100, 0), (dx, 100)];
        let close = merge(&[tri(0), vec![(150, 0), (150, 100), (60, 100)]]);
        let v = edge_pairs(Relation::Space, 69, 90.0, &close);
        assert!(!v.is_empty(), "the 45-degree gap is about 35 wide");
        let far = merge(&[tri(0), vec![(300, 0), (300, 100), (210, 100)]]);
        assert!(edge_pairs(Relation::Space, 69, 90.0, &far).is_empty());
    }

    #[test]
    fn angle_limit_drops_the_corner_of_an_acute_tip() {
        // a sharp 20-degree tip always "violates" width at the tip; KLayout's angle limit exists to
        // drop it. With 80 degrees the converging flanks (160 degrees apart) still count; with a limit
        // of 10 nothing that meets at more than 10 degrees is tested.
        let tip = vec![(0, 0), (1000, 176), (1000, -176)];
        let m = merge(&[tip]);
        assert!(!edge_pairs(Relation::Width, 69, 80.0, &m).is_empty());
        assert!(edge_pairs(Relation::Width, 69, 10.0, &m).is_empty());
    }

    #[test]
    fn a_notch_inside_one_polygon_is_space() {
        // U shape with a 40-wide slot: a space violation inside one polygon
        let u = vec![(0, 0), (300, 0), (300, 300), (170, 300), (170, 100), (130, 100), (130, 300), (0, 300)];
        let m = merge(&[u]);
        let v = edge_pairs(Relation::Space, 69, 90.0, &m);
        assert!(v.iter().any(|p| p.distance == 40), "{v:?}");
    }

    #[test]
    fn a_far_polygon_is_not_a_width_partner() {
        // two separate 100-wide bars 20 apart: no width violation between them (different polygons)
        let m = merge(&[rect(0, 0, 100, 1000), rect(120, 0, 220, 1000)]);
        assert!(edge_pairs(Relation::Width, 69, 90.0, &m).is_empty());
    }

    // Rules below were learned by running KLayout 0.30.4 on the same input; each test states it.

    #[test]
    fn crossing_rounds_to_nearest_and_halves_round_down() {
        // KLayout rounds a crossing with exact integer division: to the nearest, an exact half
        // rounding down (its `div_exact`).
        assert_eq!(div_exact(5, 1, 2), 2);
        assert_eq!(div_exact(-5, 1, 2), -3);
        assert_eq!(div_exact(7, 1, 2), 3);
        assert_eq!(div_exact(-46, 36422, 37978), -44);
    }

    #[test]
    fn an_end_within_half_a_unit_of_an_edge_is_where_they_meet() {
        // KLayout: when an end of one edge lies on the other's line, the meeting point is that end
        // if the other edge contains it within half a unit; no rounded crossing is computed.
        let a = Seg::new((0, 0), (10, 10));
        let b = Seg::new((10, 10), (20, 0));
        assert_eq!(intersect_point(&a, &b), Some((10, 10)));
        // a true crossing
        let c = Seg::new((0, 10), (10, 0));
        assert_eq!(intersect_point(&a, &c), Some((5, 5)));
    }

    #[test]
    fn fuzzy_on_takes_points_within_half_a_unit_and_not_the_ends() {
        // KLayout's edge processor snaps a point into an edge that passes within half a unit of it
        // (inside the edge's box), never at the edge's own ends.
        let e = Seg::new((0, 0), (100, 30));
        assert!(on_fuzzy(&e, (50, 15)));
        assert!(!on_fuzzy(&e, (50, 17)));
        assert!(!on_fuzzy(&e, (0, 0)));
        assert!(!on_fuzzy(&e, (101, 30)));
    }

    #[test]
    fn a_pair_is_normalized_clockwise() {
        // KLayout normalizes an edge pair before the shielding test: the edges antiparallel and the
        // quadrangle clockwise (edge pair `normalize`).
        let (f, s) = normalized(&Seg::new((0, 0), (10, 0)), &Seg::new((0, 5), (10, 5)));
        assert_eq!((f, s), (Seg::new((10, 0), (0, 0)), Seg::new((0, 5), (10, 5))));
    }

    #[test]
    fn polygons_start_at_their_lowest_point() {
        // KLayout's polygons start at the lowest point (y, then x); below 100 edges its box scanner
        // offers pairs in that edge order, which decides one side of the shielding test.
        let m = merge(&[vec![(50, 0), (100, 50), (50, 100), (0, 50)]]);
        assert_eq!(m[0][0].p1, (50, 0));
    }

    #[test]
    fn outlines_touching_at_a_corner_are_one_polygon() {
        // KLayout merges with touching corners joined (min_coherence off), so width, which pairs
        // edges within one polygon only, sees both squares together.
        let m = merge(&[rect(0, 0, 100, 100), rect(100, 100, 200, 200)]);
        assert_eq!(m.len(), 1, "{m:?}");
        assert_eq!(m[0].len(), 8);
    }

    #[test]
    fn snapping_leaves_closed_outlines() {
        // A crossing that rounds off both lines moves nearby edges onto it (KLayout's snap
        // rounding); the pieces must still close into rings, with no chord across the gap.
        let m = merge(&[vec![(398, 42), (109, 143), (129, 254), (184, 314), (250, 341), (258, 342), (408, 288), (426, 265), (449, 127), (439, 97)],
            vec![(330, 36), (330, 282), (492, 282), (492, 36)],
            vec![(502, 117), (366, 206), (366, 212), (419, 293), (556, 235), (560, 199), (559, 189), (559, 188), (558, 186), (557, 181), (519, 127)]]);
        assert_eq!(m.len(), 1, "{m:?}");
        for p in &m {
            for w in p.windows(2) {
                assert!(w[0].p2 == w[1].p1 || p.iter().any(|s| s.p1 == w[0].p2), "open chain in {p:?}");
            }
        }
        assert!(!m[0].iter().any(|s| s.p1 == (109, 143) && s.p2 == (330, 36)), "chord across the outline");
    }
}
