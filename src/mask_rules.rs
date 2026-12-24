//! Named multi-patterning sign-off rules on a finished layout, and their results database.
//!
//! On a double-patterned layer each mask is drawn on its own GDS layer/datatype, and sign-off
//! checks the layout as written: spacing within one mask, spacing between the two masks, line
//! ends, and whether the shapes could be two-coloured at all. The rules come from a **rule file**
//! read at run time (`.mprules`), one named rule per line, so the names in the report are the
//! names the foundry's deck uses and nothing about any foundry lives in this code:
//!
//! ```text
//! # kind      name          layers + values (DB units)              options
//! space       R.SPACE       20/1 100                                 [exclude=L | only=L]
//! space2      R.MASKS       20/1 20/2 50                             [touch]
//! eol         R.END         20/1 120 eolmax=100 adjmin=30 ext=10     [lenlt=N | lenge=N] [to=L | toeol | toeol=L] [exclude=L | only=L]
//! oddcycle    R.COLOUR      20/1 20/2 100
//! stitch      R.STITCH      20/1 20/2
//! ratio       R.BALANCE     20/1 / 20/1 20/2 20/0   window=10000 step=5000 min=0.3   [exempt=L,L..] [inside=L] [minextent=D]
//! width       R.WIDTH       20/1 40
//! area        R.AREA        20/1 20/2 10000                          [shape=rect | shape=notrect]
//! hole        R.HOLE        20/1 20/2 20000
//! shortvertex R.VERTEX      20/1 90
//! orthogonal  R.ORTHO       20/1
//! forbid      R.NONE        20/7
//! rectangle   R.RECT        20/3+20/4
//! size        R.SIZE        20/3 20/4 300 200
//! widespace   R.WIDE        20/0 20/1 20/2 120 50                    [to=W] [run=R]
//! endside     R.ENDSIDE     20/1 90 eolmax=44 adjmin=60 ext=12 depth=40 narrow=56 sideeol=100 sideadj=30 lo=70 hi=80
//! within      R.INSIDE      20/5+20/6 20/9 200
//! stitchenc   R.STENC       20/1 20/2 30
//! kiss        R.KISS        20/1 20/2
//! stitchvertex R.STV        20/1 20/2 18
//! stitchstep  R.STS         20/1 20/2 57
//! beyond      R.NEAR        20/7 20/1+20/2 400
//! expr        R.BOOL        20/7 not 20/1 interact 20/2
//! neighbors   R.VIACC       20/3 ge 1 100
//! notchecked  R.OTHER       why it is not checked, free text
//! ```
//!
//! Any checked rule may carry `severity=warning` (default `error`): its results are reported as warnings, for
//! a rule the foundry recommends but does not require. A warning never fails `--fail-on-violation`.
//!
//! What each kind measures, on the merged (unioned) shapes of each layer:
//! - `space L d`: two boundary edges of L facing each other across empty space closer than `d`,
//!   side to side (projections overlap) or corner to corner (Euclidean); a notch of one polygon
//!   counts. Edge-to-edge external spacing, the plain same-mask spacing rule. Two shapes meeting at
//!   a corner point only are a result too (value 0), as the deck's `SINGULAR` option reads.
//! - `space2 A B d`: the same between an edge of A and an edge of B, facing each other across
//!   space that is in neither layer. Shapes of A and B that touch or overlap (a stitch) are not a
//!   spacing case, unless `touch` is given: then each meeting is a result too (value 0). A meeting
//!   at a corner point only (no shared edge) is always a result (value 0), as `SINGULAR` reads.
//! - In `space` and `space2` a layer may be a union, written `L+L...`: the rule reads the merged
//!   union, so a union spacing counts pairs within each layer and across them.
//! - `eol L d`: a **line end** is a boundary edge no longer than `eolmax` whose two corners are
//!   convex and whose two neighbouring edges are at least `adjmin` long. Its window reaches `d`
//!   outward from the edge, widened by `ext` on each side; any shape of the target in the open
//!   window violates. The target is L itself, the layer `to=`, or (`toeol`, `toeol=L2`) another line end of
//!   L (of L2) facing it, itself widened by `ext`. `lenlt` / `lenge` keep only line ends shorter than /
//!   at least that long; with `toeol` both ends of the pair must be in that band.
//! - `oddcycle A B d`: the shapes of A and B (each polygon a node; a polygon of A overlapping
//!   one of B is a stitch, not a constraint) joined wherever two are closer than `d`; an odd
//!   cycle cannot be two-coloured by any assignment. Each odd cycle found is one result.
//! - `stitch A B [singular]`: every place the two masks meet (overlap or abut); `singular` also
//!   counts two shapes meeting at a corner point only. A stitch is legal only
//!   under the deck's stitch rules; this lists each one so none passes unseen.
//! - `ratio NUM... / DEN...`: colour balance. Over windows `window` square, stepped by `step`
//!   from the extent's lower left, the last row and column backed up to end on the extent (an
//!   extent smaller than a window is one window), the area of the union of the NUM layers divided
//!   by the area of the union of the DEN layers is below `min=` (or above `max=`). A window with
//!   no DEN area, or touching any `exempt=` layer, is not measured. The extent is the bounding box
//!   of the `inside=` layer, else of the whole layout; an extent narrower than `minextent=` on
//!   either axis is not measured at all. Each failing window is one result, its ratio in parts
//!   per million.
//! - `interacting=L[+L...]` (shape kinds: `width` ... `joint`): only the polygons of the union that
//!   touch L (or the union of the layers given) are measured, a shared edge or a corner point counting (`INTERACT L SINGULAR ALSO`).
//! - `exclude=L` drops a result whose shapes both lie in layer L (touch it); `only=L` keeps only
//!   those. A region marker, read by interaction.
//! - `forbid L...`: every polygon of the union is one result: a layer that must not be drawn (a
//!   stricter stand-in for a rule that acts only on that layer's shapes).
//! - `maxwidth L... w`: the part of the union wider than `w` (an opening by a `w` square, as
//!   `widespace` takes it): each of its polygons is one result (the maximum width).
//! - `width L... d`: over the union of the layers, two boundary edges of one polygon facing each
//!   other across its inside (side to side), closer than `d`, the rectangle between them wholly
//!   inside: the minimum width.
//! - `area L... a [shape=rect|notrect]`: a merged polygon (tiles sharing an edge) whose area is
//!   below `a` (DB units squared); `shape=` keeps only rectangles or only other polygons.
//! - `hole L... a`: an enclosed hole whose area is below `a`.
//! - `shortvertex L... d`: a boundary vertex whose two edges are both shorter than `d`.
//! - `orthogonal L...`: a drawn polygon edge that is neither horizontal nor vertical.
//! - `widespace L... w d [to=w2] [run=r]`: the part of the union wider than `w` (an opening by a
//!   `w` square) facing the union, or with `to=` its part wider than `w2`,
//!   across space closer than `d`, side to side only, the shared run longer than `r` (default 0).
//!   `bridge`: the part of the run over metal joining the wide part to the other side's part
//!   beyond it (a neck) is dropped; what is left must be longer than `r`. No shielding then.
//!   `bridge2`: the same for metal touching exactly two wide parts (space and notch between them).
//!   `jog=J`: the measured pieces are summed per cluster (pieces meeting on one line, and lines
//!   joined by a step of the union no longer than `J` with exactly one convex end); a cluster
//!   longer than `r` is one result (each side of the gap counts on its own).
//! - `notch L... len side w`: a notch bottom (both corners concave) shorter than `len`, beside a
//!   notch side shorter than `side`, with less than `w` of metal behind it (inside, side to side).
//! - `joint L... w len eol adj d`: joints, convex vertices where both edges
//!   have a narrow portion (an inside edge facing it, side to side, no more than `w` away) that
//!   reaches the vertex and is no longer than `len`, and neither edge is a line end (no longer
//!   than `eol`, convex at both ends, both neighbours at least `adj`). A result is two joint
//!   edges closer than `d` corner to corner (neither projects onto the other; Euclidean, facing
//!   each other's outside), or two joint vertices that touch at a point (value 0).
//! - `sandwich A B wlo whi s run dlo dhi`: a wire of A whose two sides (`wlo`..`whi` across,
//!   inclusive) each face B no more than `s` away, and whose sides face A again `dlo`..`dhi`
//!   away (inclusive). Every measurement is side to side with a shared run of at least `run`;
//!   the measured parts of each edge are merged before the next step.
//! - `endside L d`: a line end (`eolmax`, `adjmin` as in `eol`) facing, closer than `d`, the side of
//!   a part of L narrower than `narrow` (a side is any edge that is not itself a line end under
//!   `sideeol` / `sideadj`), while the first `depth` of its own two sides face L at `lo` up to but
//!   not including `hi`, in more than one place. Facing is side to side, each of the two edges
//!   widened by `ext` at both ends. One result per line end.
//! - `rectangle L...`: a merged polygon (of the union) that is not a rectangle.
//! - `size L... w h`: a merged polygon that is not a `w` by `h` rectangle, either way round.
//! - `within A B d`: A (a layer or a `+` union) enclosed by B by at least `d`: an edge of A facing
//!   the boundary of B from inside, across space in neither, closer than `d`, and every place A
//!   touches or crosses B's boundary or lies outside B, a corner point included (value 0).
//!   Enclosure as `A ENC B < d ABUT <90 SINGULAR`.
//! - `kiss A B`: an outer corner of A and an outer corner of B at one point.
//! - `stitchvertex A B d`: an outer corner of A closer than `d` to an overlap of A and B; a corner on the
//!   overlap itself is allowed.
//! - `stitchstep A B d`: an edge of A shorter than `d` from an inner corner to an outer one, both on an
//!   overlap of A and B: a step in the outline right at the stitch.
//! - `stitchenc A B d`: the overlap of A and B that lies wholly inside A (reaching A's boundary
//!   nowhere, `(A AND B) INSIDE (SIZE A BY -1 unit)`), enclosed by A by at least `d`, measured as
//!   `within`. An overlap that reaches A's edge is not measured.
//! - `beyond A B d`: the parts of A (a layer or a `+` union) farther than `d` from B (also a
//!   union): A minus B grown by `d` with square corners (`A NOT (SIZE B BY d)`), each polygon one
//!   result; with no B, all of A.
//! - `expr A op B [op C ...]`: a layer expression, read left to right, each operand a layer or a `+`
//!   union; every polygon of the result is one result (a combination that must not exist). `and`,
//!   `or`, `not` (A minus B) are area operations. `inside` keeps the polygons of the left side that
//!   lie wholly in the right one (a shared edge allowed), `outside` those with no area in common with
//!   it (a shared edge or corner allowed), `interact` those that meet it (overlap, a shared edge or a
//!   corner point), `notinteract` those that do not.
//! - `neighbors A [B] op n d`: the polygons of A (a layer or a `+` union) whose number of neighbours,
//!   polygons of B (of A itself, the polygon excluded, when B is left out) with a centre closer than `d`
//!   to its centre, compares `op` (`ge`, `gt`, `eq`, `le`, `lt`) to `n`; each one result, valued by its
//!   count. A centre is the middle of the polygon's bounding box; the distance is Euclidean (the deck's
//!   `WITH NEIGHBOR ... SPACE < d CENTERS`).
//! - `notchecked` states a rule the file knows of and this engine does not check, so the report
//!   says so instead of letting silence read as clean.
//!
//! [`write_rdb`] writes the results in the ASCII results-database layout physical-verification
//! tools use, one check per rule name, so the output lines up rule by rule with another tool's.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::drc::{bbox_edge, closest_pts, elem_poly, middle, outward_edge, pick_top, point_in_region, projecting_edges};
use crate::layout::boolean::{self, Op};
use crate::layout::contour::trace_contours;
use crate::layout::edges::{ring_edges, Axis, Edge};
use crate::layout::gds::Library;
use crate::layout::geom::Rect;
use crate::layout::index::RegionIndex;
use crate::rules::Layer;

/// Where a rule's results are kept, by a marker layer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Region {
    All,
    Exclude(Layer),
    Only(Layer),
}

/// What a line-end rule measures to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EolTarget {
    SameLayer,
    Layer(Layer),
    /// a line end of the rule's layer, or (`toeol=L`) of layer L
    LineEnd(Option<Layer>),
}

/// How a `neighbors` rule compares a polygon's neighbour count with its `n`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CountOp {
    Ge,
    Gt,
    Eq,
    Le,
    Lt,
}

impl CountOp {
    fn holds(self, c: i64, n: i64) -> bool {
        match self {
            CountOp::Ge => c >= n,
            CountOp::Gt => c > n,
            CountOp::Eq => c == n,
            CountOp::Le => c <= n,
            CountOp::Lt => c < n,
        }
    }
}

/// One step of an `expr` rule: how the next operand combines with what is on the left.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoolOp {
    And,
    Or,
    Not,
    Inside,
    Outside,
    Interact,
    NotInteract,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Kind {
    Space { layers: Vec<Layer>, d: i64 },
    /// `touch`: shapes of A and B that meet (touch or overlap) are a result too (value 0)
    Space2 { a: Vec<Layer>, b: Vec<Layer>, d: i64, touch: bool },
    Eol { layer: Layer, d: i64, eol_max: i64, adj_min: i64, ext: i64, len_lt: Option<i64>, len_ge: Option<i64>, to: EolTarget },
    OddCycle { a: Layer, b: Layer, d: i64 },
    /// Every place the two masks meet; `singular` also keeps a meeting at a corner point only.
    Stitch { a: Layer, b: Layer, singular: bool },
    Ratio { num: Vec<Layer>, den: Vec<Layer>, window: i64, step: i64, min: Option<i64>, max: Option<i64>, exempt: Vec<Layer>, inside: Option<Layer>, min_extent: i64 },
    /// Interior width below `d` (over the union of `layers`).
    Width { layers: Vec<Layer>, d: i64 },
    /// Polygon area below `a` (DB units squared), optionally only rectangles or only non-rectangles.
    Area { layers: Vec<Layer>, a: i64, shape: AreaShape },
    /// Enclosed hole area below `a`.
    Hole { layers: Vec<Layer>, a: i64 },
    /// A vertex whose two edges are both shorter than `d`.
    ShortVertex { layers: Vec<Layer>, d: i64 },
    /// A notch bottom (both corners concave) shorter than `len`, beside a notch side shorter than
    /// `side`, with less than `w` of metal behind it (inside, side to side).
    Notch { layers: Vec<Layer>, len: i64, side: i64, w: i64 },
    /// An edge that is neither horizontal nor vertical (on the drawn polygons).
    Orthogonal { layers: Vec<Layer> },
    /// Every polygon of the union: a layer that must not be drawn at all.
    Forbid { layers: Vec<Layer> },
    Rectangle { layers: Vec<Layer> },
    Size { layers: Vec<Layer>, w: i64, h: i64 },
    /// The part of the union wider than `w` (an opening by a `w` square): the maximum width.
    MaxWidth { layers: Vec<Layer>, w: i64 },
    /// The wide part (width > `w`) of the union facing the union (or, `to=`, its part wider than
    /// `to`) across space closer than `d`, side to side only, run length above `run`.
    /// `bridge`: the run over metal that touches both the wide part and the other side's part
    /// beyond it (a neck inside one polygon) is not space; `bridge2`: over metal that touches two
    /// wide parts.
    /// `jog`: the measured pieces are summed per cluster (one line, or lines joined by a step no
    /// longer than `jog`), and a cluster longer than `run` is one result.
    WideSpace { layers: Vec<Layer>, w: i64, d: i64, to: Option<i64>, run: i64, bridge: Bridge, jog: Option<i64> },
    /// Joint edges (a convex vertex whose two edges have a narrow portion, no more than `w` across
    /// and no longer than `len`, reaching it, neither edge a line end of `eol`/`adj`) closer than
    /// `d` corner to corner, or joint vertices touching at a point.
    Joint { layers: Vec<Layer>, w: i64, len: i64, eol: i64, adj: i64, d: i64 },
    /// A wire of `a` `wlo`..`whi` wide with `b` no more than `s` away on both sides, whose sides
    /// face `a` again `dlo`..`dhi` away; each step side to side over a run of at least `run`.
    Sandwich { a: Layer, b: Layer, wlo: i64, whi: i64, s: i64, run: i64, dlo: i64, dhi: i64 },
    /// A line end facing the side of a narrow part, its own two sides facing metal in a band.
    EndSide { layer: Layer, d: i64, p: EndSideParams },
    /// `a` (a union) enclosed by `b` by at least `d` (see the module text).
    Within { a: Vec<Layer>, b: Layer, d: i64 },
    StitchEnc { a: Layer, b: Layer, d: i64 },
    /// An outer corner of `a` on an outer corner of `b`.
    Kiss { a: Layer, b: Layer },
    /// An outer corner of `a` closer than `d` to an overlap of `a` and `b` it does not touch.
    StitchVertex { a: Layer, b: Layer, d: i64 },
    /// An edge of `a` shorter than `d` from an inner to an outer corner, both on an overlap of `a` and `b`.
    StitchStep { a: Layer, b: Layer, d: i64 },
    /// The parts of `a` farther than `d` from `b`.
    Beyond { a: Vec<Layer>, b: Vec<Layer>, d: i64 },
    /// A layer expression read left to right; every polygon of the result is flagged.
    Expr { first: Vec<Layer>, steps: Vec<(BoolOp, Vec<Layer>)> },
    /// Polygons of `a` whose count of neighbours in `b` (in `a` when `None`) closer than `d`, centre
    /// to centre, compares `op` to `n`.
    Neighbors { a: Vec<Layer>, b: Option<Vec<Layer>>, op: CountOp, n: i64, d: i64 },
    NotChecked { why: String },
}

/// The values of an `endside` rule besides its spacing (see the module text).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EndSideParams {
    pub eol_max: i64,
    pub adj_min: i64,
    pub ext: i64,
    pub depth: i64,
    pub narrow: i64,
    pub side_eol: i64,
    pub side_adj: i64,
    pub lo: i64,
    pub hi: i64,
}

/// Which polygons an `area` rule measures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AreaShape {
    Any,
    Rect,
    NotRect,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaskRule {
    pub name: String,
    pub kind: Kind,
    /// `severity=warning`: a recommended rule, its results reported but not failing the run.
    pub severity: Severity,
    pub region: Region,
    /// Shape rules only: measure just the polygons of the union that touch this layer, or this
    /// union of layers (overlap, a shared edge or a corner point), `INTERACT L SINGULAR ALSO`.
    /// Empty: every polygon.
    pub interacting: Vec<Layer>,
}

/// How a rule's results count: an error fails the run, a warning (a recommended rule) is reported only.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Severity {
    #[default]
    Error,
    Warning,
}

impl Severity {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
        }
    }
}

impl MaskRule {
    pub fn kind_name(&self) -> &'static str {
        match self.kind {
            Kind::Space { .. } => "space",
            Kind::Space2 { .. } => "space2",
            Kind::Eol { .. } => "eol",
            Kind::OddCycle { .. } => "oddcycle",
            Kind::Stitch { .. } => "stitch",
            Kind::Ratio { .. } => "ratio",
            Kind::Width { .. } => "width",
            Kind::Area { .. } => "area",
            Kind::Hole { .. } => "hole",
            Kind::ShortVertex { .. } => "shortvertex",
            Kind::Notch { .. } => "notch",
            Kind::Orthogonal { .. } => "orthogonal",
            Kind::Forbid { .. } => "forbid",
            Kind::Rectangle { .. } => "rectangle",
            Kind::Size { .. } => "size",
            Kind::MaxWidth { .. } => "maxwidth",
            Kind::WideSpace { .. } => "widespace",
            Kind::Joint { .. } => "joint",
            Kind::Sandwich { .. } => "sandwich",
            Kind::EndSide { .. } => "endside",
            Kind::Within { .. } => "within",
            Kind::Beyond { .. } => "beyond",
            Kind::Expr { .. } => "expr",
            Kind::Neighbors { .. } => "neighbors",
            Kind::StitchEnc { .. } => "stitchenc",
            Kind::Kiss { .. } => "kiss",
            Kind::StitchVertex { .. } => "stitchvertex",
            Kind::StitchStep { .. } => "stitchstep",
            Kind::NotChecked { .. } => "notchecked",
        }
    }
}

/// One result of a rule: an edge pair (spacing, line end) or a polygon (odd cycle).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Marker {
    /// Two edges, each `(x1, y1, x2, y2)`, and the measured distance.
    Edges { a: [i32; 4], b: [i32; 4], value: i64 },
    /// The bounding boxes of the polygons of one odd cycle, in cycle order.
    Cycle { boxes: Vec<Rect> },
    /// A window and its ratio, parts per million.
    Window { rect: Rect, ppm: i64 },
    /// A polygon (or hole), by its bounding box, and the measured value (an area).
    Shape { rect: Rect, value: i64 },
}

#[derive(Debug, Clone)]
pub struct RuleResult {
    pub name: String,
    pub kind: &'static str,
    pub severity: Severity,
    /// The bound, DB units (0 for `notchecked`).
    pub limit: i64,
    pub checked: bool,
    pub why_not: Option<String>,
    pub markers: Vec<Marker>,
    /// What the rule measured (windows for `ratio`, else 0): a clean `ratio` that measured no
    /// window is vacuous.
    pub measured: usize,
    /// For `ratio`: the lowest and highest ratio over the measured windows, ppm (how balanced,
    /// not only whether a bound broke).
    pub range_ppm: Option<(i64, i64)>,
}

/// Parse a rule file. Every line is a rule or a comment (`#`); anything else is an error with
/// its line number, never skipped. Rule names are unique.
pub fn parse(text: &str) -> Result<Vec<MaskRule>, String> {
    let mut out: Vec<MaskRule> = Vec::new();
    let mut names = BTreeSet::new();
    for (n, raw) in text.lines().enumerate() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        let err = |what: &str| format!("line {}: {what}: {:?}", n + 1, raw.trim());
        let toks: Vec<&str> = line.split_whitespace().collect();
        if toks.len() < 2 {
            return Err(err("expected `<kind> <name> ...`"));
        }
        let (kind, name) = (toks[0], toks[1].to_string());
        if !names.insert(name.clone()) {
            return Err(err("rule name given twice"));
        }
        if kind == "notchecked" {
            let why = toks[2..].join(" ");
            if why.is_empty() {
                return Err(err("notchecked needs a reason"));
            }
            out.push(MaskRule { name, kind: Kind::NotChecked { why }, severity: Severity::Error, region: Region::All, interacting: Vec::new() });
            continue;
        }
        let (pos, opts): (Vec<&str>, Vec<&str>) = toks[2..].iter().partition(|t| !t.contains('=') && **t != "toeol" && **t != "touch" && **t != "bridge" && **t != "bridge2" && **t != "singular");
        let layer = |k: usize| pos.get(k).and_then(|s| Layer::parse(s)).ok_or_else(|| err("expected a layer"));
        // a layer, or the union of several joined by `+`
        let lset = |k: usize| -> Result<Vec<Layer>, String> {
            let s = pos.get(k).ok_or_else(|| err("expected a layer"))?;
            let mut v: Vec<Layer> = s.split('+').map(|t| Layer::parse(t).ok_or_else(|| err("expected a layer"))).collect::<Result<_, _>>()?;
            v.sort();
            v.dedup();
            Ok(v)
        };
        let num = |k: usize| pos.get(k).and_then(|s| s.parse::<i64>().ok()).filter(|v| *v > 0).ok_or_else(|| err("expected a positive DB-unit value"));
        let mut region = Region::All;
        let mut kv: BTreeMap<&str, &str> = BTreeMap::new();
        let mut toeol = false;
        let mut touch = false;
        let mut singular = false;
        let mut bridge = Bridge::None;
        let mut severity = Severity::Error;
        for o in &opts {
            if *o == "bridge" || *o == "bridge2" {
                if bridge != Bridge::None {
                    return Err(err("one bridge option per rule"));
                }
                bridge = if *o == "bridge" { Bridge::Beyond } else { Bridge::Two };
                continue;
            }
            if *o == "toeol" {
                toeol = true;
                continue;
            }
            if *o == "touch" {
                touch = true;
                continue;
            }
            if *o == "singular" {
                singular = true;
                continue;
            }
            let (k, v) = o.split_once('=').expect("partitioned on '='");
            match k {
                "severity" => {
                    severity = match v {
                        "error" => Severity::Error,
                        "warning" => Severity::Warning,
                        _ => return Err(err("severity= is error or warning")),
                    };
                }
                "exclude" | "only" => {
                    let l = Layer::parse(v).ok_or_else(|| err("bad region layer"))?;
                    if region != Region::All {
                        return Err(err("one region option per rule"));
                    }
                    region = if k == "exclude" { Region::Exclude(l) } else { Region::Only(l) };
                }
                _ => {
                    if kv.insert(k, v).is_some() {
                        return Err(err("option given twice"));
                    }
                }
            }
        }
        let opt = |k: &str| -> Result<Option<i64>, String> {
            kv.get(k).map(|v| v.parse::<i64>().map_err(|_| err("bad option value"))).transpose()
        };
        let want = |n: usize| if pos.len() == n { Ok(()) } else { Err(err("wrong number of arguments")) };
        let rule = match kind {
            "space" => {
                want(2)?;
                Kind::Space { layers: lset(0)?, d: num(1)? }
            }
            "space2" => {
                want(3)?;
                Kind::Space2 { a: lset(0)?, b: lset(1)?, d: num(2)?, touch }
            }
            "stitchenc" => {
                want(3)?;
                Kind::StitchEnc { a: layer(0)?, b: layer(1)?, d: num(2)? }
            }
            "kiss" => {
                want(2)?;
                Kind::Kiss { a: layer(0)?, b: layer(1)? }
            }
            "stitchvertex" => {
                want(3)?;
                Kind::StitchVertex { a: layer(0)?, b: layer(1)?, d: num(2)? }
            }
            "stitchstep" => {
                want(3)?;
                Kind::StitchStep { a: layer(0)?, b: layer(1)?, d: num(2)? }
            }
            "neighbors" => {
                let (b, k) = match pos.len() {
                    4 => (None, 1),
                    5 => (Some(lset(1)?), 2),
                    _ => return Err(err("neighbors needs `A [B] op n d`")),
                };
                let op = match pos[k] {
                    "ge" => CountOp::Ge,
                    "gt" => CountOp::Gt,
                    "eq" => CountOp::Eq,
                    "le" => CountOp::Le,
                    "lt" => CountOp::Lt,
                    _ => return Err(err("neighbors op must be ge, gt, eq, le or lt")),
                };
                let n = pos[k + 1].parse::<i64>().ok().filter(|v| *v >= 0).ok_or_else(|| err("expected a count"))?;
                Kind::Neighbors { a: lset(0)?, b, op, n, d: num(k + 2)? }
            }
            "expr" => {
                if pos.len() < 3 || pos.len() % 2 == 0 {
                    return Err(err("expr needs `A op B [op C ...]`"));
                }
                let mut steps = Vec::new();
                for k in (1..pos.len()).step_by(2) {
                    let op = match pos[k] {
                        "and" => BoolOp::And,
                        "or" => BoolOp::Or,
                        "not" => BoolOp::Not,
                        "inside" => BoolOp::Inside,
                        "outside" => BoolOp::Outside,
                        "interact" => BoolOp::Interact,
                        "notinteract" => BoolOp::NotInteract,
                        _ => return Err(err("expr operator must be and, or, not, inside, outside, interact or notinteract")),
                    };
                    steps.push((op, lset(k + 1)?));
                }
                Kind::Expr { first: lset(0)?, steps }
            }
            "beyond" => {
                want(3)?;
                Kind::Beyond { a: lset(0)?, b: lset(1)?, d: num(2)? }
            }
            "within" => {
                want(3)?;
                Kind::Within { a: lset(0)?, b: layer(1)?, d: num(2)? }
            }
            "oddcycle" => {
                want(3)?;
                Kind::OddCycle { a: layer(0)?, b: layer(1)?, d: num(2)? }
            }
            "stitch" => {
                want(2)?;
                Kind::Stitch { a: layer(0)?, b: layer(1)?, singular }
            }
            "ratio" => {
                let slash = pos.iter().position(|t| *t == "/").ok_or_else(|| err("ratio needs NUM... / DEN..."))?;
                let lay = |v: &[&str]| -> Result<Vec<Layer>, String> {
                    v.iter().map(|s| Layer::parse(s).ok_or_else(|| err("expected a layer"))).collect()
                };
                let (num, den) = (lay(&pos[..slash])?, lay(&pos[slash + 1..])?);
                if num.is_empty() || den.is_empty() {
                    return Err(err("ratio needs a layer on each side of /"));
                }
                // the bound is held in parts per million so the comparison is exact integer arithmetic
                let frac = |k: &str| -> Result<Option<i64>, String> {
                    kv.get(k)
                        .map(|v| {
                            v.parse::<f64>().ok().filter(|x| (0.0..=1.0).contains(x)).map(|x| (x * 1e6).round() as i64).ok_or_else(|| err("min=/max= is a fraction 0..1"))
                        })
                        .transpose()
                };
                let (min, max) = (frac("min")?, frac("max")?);
                if min.is_some() == max.is_some() {
                    return Err(err("ratio takes one of min= or max="));
                }
                let window = opt("window")?.filter(|v| *v > 0).ok_or_else(|| err("ratio needs window= > 0"))?;
                let step = opt("step")?.filter(|v| *v > 0).ok_or_else(|| err("ratio needs step= > 0"))?;
                let l = |k: &str| -> Result<Option<Layer>, String> {
                    kv.get(k).map(|v| Layer::parse(v).ok_or_else(|| err("bad layer option"))).transpose()
                };
                let exempt = match kv.get("exempt") {
                    Some(v) => v.split(',').map(|s| Layer::parse(s).ok_or_else(|| err("bad exempt= layer"))).collect::<Result<Vec<_>, _>>()?,
                    None => Vec::new(),
                };
                let min_extent = opt("minextent")?.unwrap_or(0);
                Kind::Ratio { num, den, window, step, min, max, exempt, inside: l("inside")?, min_extent }
            }
            "notch" => {
                if pos.len() < 4 {
                    return Err(err("wrong number of arguments"));
                }
                let n = pos.len();
                let layers: Vec<Layer> = pos[..n - 3].iter().map(|s| Layer::parse(s).ok_or_else(|| err("expected a layer"))).collect::<Result<_, _>>()?;
                Kind::Notch { layers, len: num(n - 3)?, side: num(n - 2)?, w: num(n - 1)? }
            }
            "widespace" => {
                if pos.len() < 3 {
                    return Err(err("wrong number of arguments"));
                }
                let layers: Vec<Layer> = pos[..pos.len() - 2].iter().map(|s| Layer::parse(s).ok_or_else(|| err("expected a layer"))).collect::<Result<_, _>>()?;
                let (w, d) = (num(pos.len() - 2)?, num(pos.len() - 1)?);
                let to = opt("to")?;
                if w <= 0 || to.is_some_and(|t| t <= 0) {
                    return Err(err("widespace widths must be positive"));
                }
                Kind::WideSpace { layers, w, d, to, run: opt("run")?.unwrap_or(0), bridge, jog: opt("jog")? }
            }
            "sandwich" => {
                want(8)?;
                let (wlo, whi, s, run, dlo, dhi) = (num(2)?, num(3)?, num(4)?, num(5)?, num(6)?, num(7)?);
                if wlo > whi || dlo > dhi {
                    return Err(err("sandwich ranges must not be empty"));
                }
                Kind::Sandwich { a: layer(0)?, b: layer(1)?, wlo, whi, s, run, dlo, dhi }
            }
            "joint" => {
                if pos.len() < 6 {
                    return Err(err("wrong number of arguments"));
                }
                let n = pos.len();
                let layers: Vec<Layer> = pos[..n - 5].iter().map(|s| Layer::parse(s).ok_or_else(|| err("expected a layer"))).collect::<Result<_, _>>()?;
                Kind::Joint { layers, w: num(n - 5)?, len: num(n - 4)?, eol: num(n - 3)?, adj: num(n - 2)?, d: num(n - 1)? }
            }
            "width" | "area" | "hole" | "shortvertex" | "orthogonal" | "rectangle" | "size" | "maxwidth" | "forbid" => {
                // layers (their union), then the value; `orthogonal` and `rectangle` take none, `size` two
                let nv = match kind {
                    "orthogonal" | "rectangle" | "forbid" => 0,
                    "size" => 2,
                    _ => 1,
                };
                if pos.len() < 1 + nv {
                    return Err(err("wrong number of arguments"));
                }
                let layers: Vec<Layer> = pos[..pos.len() - nv].iter().map(|s| Layer::parse(s).ok_or_else(|| err("expected a layer"))).collect::<Result<_, _>>()?;
                let v = if nv >= 1 { num(pos.len() - 1)? } else { 0 };
                match kind {
                    "rectangle" => Kind::Rectangle { layers },
                    "size" => Kind::Size { layers, w: num(pos.len() - 2)?, h: v },
                    "width" => Kind::Width { layers, d: v },
                    "maxwidth" => Kind::MaxWidth { layers, w: v },
                    "hole" => Kind::Hole { layers, a: v },
                    "shortvertex" => Kind::ShortVertex { layers, d: v },
                    "orthogonal" => Kind::Orthogonal { layers },
                    "forbid" => Kind::Forbid { layers },
                    _ => {
                        let shape = match kv.get("shape").copied() {
                            None | Some("any") => AreaShape::Any,
                            Some("rect") => AreaShape::Rect,
                            Some("notrect") => AreaShape::NotRect,
                            Some(_) => return Err(err("shape= is any, rect or notrect")),
                        };
                        Kind::Area { layers, a: v, shape }
                    }
                }
            }
            "eol" => {
                want(2)?;
                let toeol_l = kv.get("toeol").map(|v| Layer::parse(v).ok_or_else(|| err("bad toeol= layer"))).transpose()?;
                let to = match (kv.get("to"), toeol || toeol_l.is_some()) {
                    (Some(_), true) => return Err(err("to= and toeol together")),
                    (Some(v), false) => EolTarget::Layer(Layer::parse(v).ok_or_else(|| err("bad to= layer"))?),
                    (None, true) => EolTarget::LineEnd(toeol_l),
                    (None, false) => EolTarget::SameLayer,
                };
                let eol_max = opt("eolmax")?.ok_or_else(|| err("eol needs eolmax="))?;
                Kind::Eol {
                    layer: layer(0)?,
                    d: num(1)?,
                    eol_max,
                    adj_min: opt("adjmin")?.unwrap_or(0),
                    ext: opt("ext")?.unwrap_or(0),
                    len_lt: opt("lenlt")?,
                    len_ge: opt("lenge")?,
                    to,
                }
            }
            "endside" => {
                want(2)?;
                let v = |k: &str| opt(k)?.filter(|v| *v > 0).ok_or_else(|| err(&format!("endside needs {k}=, positive")));
                let p = EndSideParams {
                    eol_max: v("eolmax")?,
                    adj_min: v("adjmin")?,
                    ext: v("ext")?,
                    depth: v("depth")?,
                    narrow: v("narrow")?,
                    side_eol: v("sideeol")?,
                    side_adj: v("sideadj")?,
                    lo: v("lo")?,
                    hi: v("hi")?,
                };
                if p.lo >= p.hi || p.depth > p.adj_min {
                    return Err(err("endside wants lo below hi and depth no more than adjmin"));
                }
                Kind::EndSide { layer: layer(0)?, d: num(1)?, p }
            }
            _ => return Err(err("unknown rule kind")),
        };
        let allowed: &[&str] = match kind {
            "eol" => &["eolmax", "adjmin", "ext", "lenlt", "lenge", "to", "toeol"],
            "ratio" => &["window", "step", "min", "max", "exempt", "inside", "minextent"],
            "area" => &["shape"],
            "endside" => &["eolmax", "adjmin", "ext", "depth", "narrow", "sideeol", "sideadj", "lo", "hi"],
            "widespace" => &["to", "run", "jog"],
            _ => &[],
        };
        // `interacting=` is checked below, against the shape kinds
        if let Some(k) = kv.keys().find(|k| **k != "interacting" && !allowed.contains(k)) {
            return Err(err(&format!("option {k}= does not apply")));
        }
        if toeol && kind != "eol" {
            return Err(err("toeol applies to eol only"));
        }
        if bridge != Bridge::None && kind != "widespace" {
            return Err(err("bridge applies to widespace only"));
        }
        if touch && kind != "space2" {
            return Err(err("touch applies to space2 only"));
        }
        if singular && kind != "stitch" {
            return Err(err("singular applies to stitch only"));
        }
        let mut interacting: Vec<Layer> = match kv.get("interacting") {
            Some(v) => v.split('+').map(|t| Layer::parse(t).ok_or_else(|| err("bad interacting= layer"))).collect::<Result<_, _>>()?,
            None => Vec::new(),
        };
        interacting.sort();
        interacting.dedup();
        let shape_kind = matches!(kind, "width" | "area" | "hole" | "shortvertex" | "orthogonal" | "rectangle" | "size" | "maxwidth" | "notch" | "widespace" | "joint");
        if !interacting.is_empty() && !shape_kind {
            return Err(err("interacting= applies to the shape kinds only"));
        }
        out.push(MaskRule { name, kind: rule, severity, region, interacting });
    }
    Ok(out)
}

/// One layer's merged geometry: the tiles of its union, their index, and its boundary rings.
/// Which metal inside a widespace gap is a bridge (not space).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Bridge {
    None,
    /// touches the wide part and the other side's part outside it
    Beyond,
    /// touches exactly two wide parts
    Two,
}

pub(crate) struct Merged {
    pub(crate) tiles: Vec<Rect>,
    pub(crate) idx: RegionIndex,
    /// Traced from the tiles when first asked for: most layers a deck derives on the way to a result (a boolean, a
    /// selection) are only ever read as tiles, and tracing them all was over half the time of a via enclosure rule.
    rings: std::sync::OnceLock<Vec<Vec<Edge>>>,
}

impl Merged {
    pub(crate) fn from_tiles(tiles: &[Rect]) -> Merged {
        let tiles = boolean::boolean(tiles, &[], Op::Or);
        let idx = RegionIndex::build(&tiles);
        Merged { tiles, idx, rings: std::sync::OnceLock::new() }
    }

    pub(crate) fn new(polys: &[Vec<(i32, i32)>]) -> Merged {
        let tiles = boolean::boolean_poly(polys, &[], Op::Or);
        let idx = RegionIndex::build(&tiles);
        Merged { tiles, idx, rings: std::sync::OnceLock::new() }
    }

    pub(crate) fn edges(&self) -> Vec<Edge> {
        self.rings().iter().flatten().copied().collect()
    }

    /// The boundary rings: maximal edges in order, the solid on the left of each.
    pub(crate) fn rings(&self) -> &[Vec<Edge>] {
        self.rings.get_or_init(|| trace_contours(&self.tiles).iter().map(|r| ring_edges(r)).collect())
    }

    /// Does the open rectangle `q` overlap the region with positive area?
    fn overlaps_open(&self, q: &Rect) -> Option<Vec<Rect>> {
        let hit: Vec<Rect> = self
            .idx
            .overlaps(q)
            .into_iter()
            .map(|i| self.tiles[i as usize])
            .filter(|t| t.x0.max(q.x0) < t.x1.min(q.x1) && t.y0.max(q.y0) < t.y1.min(q.y1))
            .collect();
        (!hit.is_empty()).then_some(hit)
    }

    /// Does the closed rectangle `q` meet the region, an edge or a corner in common enough? (The
    /// index query is widened by one unit: it only returns tiles that overlap with area.)
    fn meets(&self, q: &Rect) -> bool {
        self.idx.overlaps(&grown(q, 1)).into_iter().any(|i| {
            let t = self.tiles[i as usize];
            t.x0 <= q.x1 && q.x0 <= t.x1 && t.y0 <= q.y1 && q.y0 <= t.y1
        })
    }

    /// Does the closed rectangle `q` touch the region?
    /// Does the closed rectangle `q` meet the region: overlap, a shared edge, or a corner point?
    /// The index answers overlap only, so it is asked one unit wider and the closed comparison
    /// decides (a region marker is read by interaction, and a shape on its edge interacts).
    pub(crate) fn touches(&self, q: &Rect) -> bool {
        self.idx.within(q, 1, None).into_iter().any(|i| {
            let t = self.tiles[i as usize];
            t.x0 <= q.x1 && q.x0 <= t.x1 && t.y0 <= q.y1 && q.y0 <= t.y1
        })
    }
}

pub(crate) fn grown(t: &Rect, r: i32) -> Rect {
    Rect { x0: t.x0 - r, y0: t.y0 - r, x1: t.x1 + r, y1: t.y1 + r }
}

/// The part of the region wider than `w`: the union of the `w` x `w` squares inside it that do not
/// degenerate (an opening by a square). Erode by the square `[0, w]^2` (a point stays when the
/// square at it fits), dilate back by the same square, within the region. A strip exactly `w`
/// wide erodes to a line, which has no area, so it is not wide; one DB unit wider is. The one-sided
/// square makes any whole `w` work, odd or even. This is the wide part of a polygon, not the whole
/// polygon that has one.
///
/// Each connected piece on its own, since a square lies in one piece; one no larger than `w` either way
/// has no wide part. Over the whole plane at once, a block took minutes per rule.
pub(crate) fn wide_part(m: &Merged, w: i64) -> Merged {
    let mut out: Vec<Rect> = Vec::new();
    for comp in components(m) {
        let tiles: Vec<Rect> = comp.iter().map(|&i| m.tiles[i]).collect();
        if let Some(b) = bbox_of(&tiles) {
            if i64::from(b.x1) - i64::from(b.x0) > w && i64::from(b.y1) - i64::from(b.y0) > w {
                out.extend(opened(&tiles, &b, w as i32));
            }
        }
    }
    Merged::from_tiles(&out)
}

/// The opening of `tiles`, with bounding box `bb`, by the square `[0, r]^2`.
fn opened(tiles: &[Rect], bb: &Rect, r: i32) -> Vec<Rect> {
    let outside = boolean::boolean(&[grown(bb, r + 1)], tiles, Op::Not);
    // a point is lost when some outside point lies in its square: grow the outside left and down
    let reach: Vec<Rect> = outside.iter().map(|t| Rect { x0: t.x0 - r, y0: t.y0 - r, x1: t.x1, y1: t.y1 }).collect();
    let core = boolean::boolean(tiles, &reach, Op::Not);
    let back: Vec<Rect> = core.iter().map(|t| Rect { x0: t.x0, y0: t.y0, x1: t.x1 + r, y1: t.y1 + r }).collect();
    boolean::boolean(&back, tiles, Op::And)
}

/// Side-to-side pairs of the wide part `a` and `b` closer than `d`, no shielding, where the gap
/// is checked edge by edge: the part of the shared run under a bridge (a piece of the union `m`
/// inside the gap that touches `a` and touches `b` outside `a`, or with `Two` that touches two
/// polygons of `a`) is dropped, what is left of the run must be longer than `run`. Any other
/// metal in the gap does not hide the pair.
fn bridged_pairs(a: &Merged, b: &Merged, m: &Merged, d: i64, run: i64, mode: Bridge, jog: Option<i64>) -> Vec<Marker> {
    let mut pieces: Vec<Piece> = Vec::new();
    let b_not_a = Merged::from_tiles(&boolean::boolean(&b.tiles, &a.tiles, Op::Not));
    // the wide polygon each tile of `a` belongs to, for `Two`
    let mut part_of = vec![0usize; a.tiles.len()];
    for (k, comp) in components(a).iter().enumerate() {
        for &i in comp {
            part_of[i] = k;
        }
    }
    let parts_met = |r: &Rect| -> BTreeSet<usize> {
        a.idx.overlaps(&grown(r, 1)).into_iter().map(|i| i as usize).filter(|&i| {
            let t = a.tiles[i];
            t.x0 <= r.x1 && r.x0 <= t.x1 && t.y0 <= r.y1 && r.y0 <= t.y1
        }).map(|i| part_of[i]).collect()
    };
    let eb = b.edges();
    let boxes: Vec<Rect> = eb.iter().map(bbox_edge).collect();
    let idx = RegionIndex::build(&boxes);
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for ea in a.edges() {
        for j in idx.within(&bbox_edge(&ea), d as i32, None) {
            let eb = &eb[j as usize];
            if ea.axis() != eb.axis() || !projecting_edges(&ea, eb) {
                continue;
            }
            let (ra, rb) = (bbox_edge(&ea), bbox_edge(eb));
            let horiz = ea.axis() == Axis::Horizontal;
            let (pa, pb) = if horiz { (ra.y0, rb.y0) } else { (ra.x0, rb.x0) };
            let gap = i64::from((pb - pa).abs());
            if gap == 0 || gap >= d {
                continue;
            }
            let dir = if horiz { (0, (pb - pa).signum() as i64) } else { ((pb - pa).signum() as i64, 0) };
            let (oa, ob) = (outward_edge(&ea), outward_edge(eb));
            if oa.0 * dir.0 + oa.1 * dir.1 <= 0 || ob.0 * dir.0 + ob.1 * dir.1 >= 0 {
                continue;
            }
            let (lo, hi) = if horiz { (ra.x0.max(rb.x0), ra.x1.min(rb.x1)) } else { (ra.y0.max(rb.y0), ra.y1.min(rb.y1)) };
            let g = if horiz {
                Rect { x0: lo, y0: pa.min(pb), x1: hi, y1: pa.max(pb) }
            } else {
                Rect { x0: pa.min(pb), y0: lo, x1: pa.max(pb), y1: hi }
            };
            // only the tiles near the gap: the index, not the whole union, per pair
            let near: Vec<Rect> = m.idx.overlaps(&grown(&g, 1)).into_iter().map(|i| m.tiles[i as usize]).collect();
            let inside = Merged::from_tiles(&boolean::boolean(&near, &[g], Op::And));
            let mut cut: Vec<(i32, i32)> = Vec::new();
            for comp in components(&inside) {
                let t: Vec<Rect> = comp.iter().map(|&i| inside.tiles[i]).collect();
                let is_bridge = match mode {
                    Bridge::None => false,
                    Bridge::Beyond => t.iter().any(|r| a.meets(r)) && t.iter().any(|r| b_not_a.meets(r)),
                    Bridge::Two => t.iter().flat_map(&parts_met).collect::<BTreeSet<usize>>().len() == 2,
                };
                if is_bridge {
                    let bb = bbox_of(&t).expect("a component has tiles");
                    cut.push(if horiz { (bb.x0, bb.x1) } else { (bb.y0, bb.y1) });
                }
            }
            cut.sort_unstable();
            // the stretches of the shared run left uncovered, and the longest
            let (mut at, mut best, mut left) = (lo, 0i64, Vec::new());
            for (c0, c1) in cut {
                if c0 > at {
                    left.push((at, c0));
                }
                best = best.max(i64::from(c0 - at));
                at = at.max(c1);
            }
            if hi > at {
                left.push((at, hi));
            }
            best = best.max(i64::from(hi - at));
            if jog.is_some() {
                for &(l0, l1) in &left {
                    for line in [pa, pb] {
                        pieces.push(Piece { horiz, line, lo: l0, hi: l1, gap });
                    }
                }
                continue;
            }
            if best <= run {
                continue;
            }
            let k = {
                let (x, y) = (seg(&ea), seg(eb));
                if x <= y { (x, y) } else { (y, x) }
            };
            if seen.insert(k) {
                out.push(Marker::Edges { a: seg(&ea), b: seg(eb), value: gap });
            }
        }
    }
    match jog {
        Some(j) => clusters(pieces, m, j, run),
        None => out,
    }
}

/// One measured stretch of an edge: on the line `line` (y for a horizontal edge, x for a
/// vertical one), from `lo` to `hi`, at distance `gap` from its partner.
#[derive(Debug, Clone, Copy)]
struct Piece {
    horiz: bool,
    line: i32,
    lo: i32,
    hi: i32,
    gap: i64,
}

/// Pieces summed per cluster. Pieces on one line that meet are one stretch; stretches are joined
/// by a step of the union `m`: an edge across them no longer than `jog` with exactly one convex
/// end, meeting exactly two stretches at its ends. A cluster longer than `run` is one result.
fn clusters(pieces: Vec<Piece>, m: &Merged, jog: i64, run: i64) -> Vec<Marker> {
    // stretches per line
    // (horizontal, line) -> (lo, hi, gap)
    type Span = (i32, i32, i64);
    let mut by_line: BTreeMap<(bool, i32), Vec<Span>> = BTreeMap::new();
    for p in &pieces {
        by_line.entry((p.horiz, p.line)).or_default().push((p.lo, p.hi, p.gap));
    }
    let mut st: Vec<(bool, i32, i32, i32, i64)> = Vec::new(); // horiz, line, lo, hi, min gap
    for ((h, line), mut v) in by_line {
        v.sort_unstable();
        let mut cur: Option<(i32, i32, i64)> = None;
        for (lo, hi, g) in v {
            cur = match cur {
                Some((c0, c1, cg)) if lo <= c1 => Some((c0, c1.max(hi), cg.min(g))),
                Some((c0, c1, cg)) => {
                    st.push((h, line, c0, c1, cg));
                    Some((lo, hi, g))
                }
                None => Some((lo, hi, g)),
            };
        }
        if let Some((c0, c1, cg)) = cur {
            st.push((h, line, c0, c1, cg));
        }
    }
    let mut p: Vec<usize> = (0..st.len()).collect();
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    let meets = |h: bool, pt: (i32, i32)| -> Vec<usize> {
        let (line, at) = if h { (pt.1, pt.0) } else { (pt.0, pt.1) };
        st.iter().enumerate().filter(|(_, s)| s.0 == h && s.1 == line && s.2 <= at && at <= s.3).map(|(i, _)| i).collect()
    };
    let cross = |e: &Edge, f: &Edge| -> i64 {
        let (ux, uy) = (i64::from(e.b.0 - e.a.0), i64::from(e.b.1 - e.a.1));
        let (vx, vy) = (i64::from(f.b.0 - f.a.0), i64::from(f.b.1 - f.a.1));
        ux * vy - uy * vx
    };
    for ring in m.rings() {
        let n = ring.len();
        for i in 0..n {
            let e = &ring[i];
            let len = i64::from((e.b.0 - e.a.0).abs() + (e.b.1 - e.a.1).abs());
            if len > jog {
                continue;
            }
            // a convex corner turns left (metal on the left of the ring)
            let convex = [cross(&ring[(i + n - 1) % n], e) > 0, cross(e, &ring[(i + 1) % n]) > 0];
            if convex[0] == convex[1] {
                continue;
            }
            // a vertical step joins horizontal stretches, and the other way round
            let h = e.axis() != Axis::Horizontal;
            let mut ids: Vec<usize> = meets(h, e.a).into_iter().chain(meets(h, e.b)).collect();
            ids.sort_unstable();
            ids.dedup();
            if ids.len() == 2 {
                let (ra, rb) = (find(&mut p, ids[0]), find(&mut p, ids[1]));
                p[ra.max(rb)] = ra.min(rb);
            }
        }
    }
    let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for i in 0..st.len() {
        let r = find(&mut p, i);
        groups.entry(r).or_default().push(i);
    }
    let mut out = Vec::new();
    for g in groups.into_values() {
        let total: i64 = g.iter().map(|&i| i64::from(st[i].3 - st[i].2)).sum();
        if total <= run {
            continue;
        }
        let rect = g.iter().map(|&i| {
            let (h, line, lo, hi, _) = st[i];
            if h { Rect { x0: lo, y0: line, x1: hi, y1: line } } else { Rect { x0: line, y0: lo, x1: line, y1: hi } }
        }).reduce(|x, y| Rect { x0: x.x0.min(y.x0), y0: x.y0.min(y.y0), x1: x.x1.max(y.x1), y1: x.y1.max(y.y1) }).expect("a group has stretches");
        out.push(Marker::Shape { rect, value: total });
    }
    out
}

fn seg(e: &Edge) -> [i32; 4] {
    [e.a.0, e.a.1, e.b.0, e.b.1]
}

fn seg_box(s: &[i32; 4]) -> Rect {
    Rect { x0: s[0].min(s[2]), y0: s[1].min(s[3]), x1: s[0].max(s[2]), y1: s[1].max(s[3]) }
}

/// Line ends of one layer: boundary edges no longer than `eol_max`, both corners convex (the
/// solid on the left of travel, so a left turn), both neighbours at least `adj_min` long.
fn line_ends(m: &Merged, eol_max: i64, adj_min: i64) -> Vec<Edge> {
    let mut out = Vec::new();
    for ring in m.rings() {
        let n = ring.len();
        if n < 4 {
            continue;
        }
        let turn = |p: &Edge, q: &Edge| -> i64 {
            let (ux, uy) = ((p.b.0 - p.a.0) as i64, (p.b.1 - p.a.1) as i64);
            let (vx, vy) = ((q.b.0 - q.a.0) as i64, (q.b.1 - q.a.1) as i64);
            ux * vy - uy * vx
        };
        for i in 0..n {
            let (p, e, q) = (&ring[(i + n - 1) % n], &ring[i], &ring[(i + 1) % n]);
            if e.len() <= eol_max && p.len() >= adj_min && q.len() >= adj_min && turn(p, e) > 0 && turn(e, q) > 0 {
                out.push(*e);
            }
        }
    }
    out
}

/// The open window of a line end: from its edge outward by `d`, widened by `ext` each side.
fn eol_window(e: &Edge, d: i64, ext: i64) -> Rect {
    let (ox, oy) = outward_edge(e);
    let b = bbox_edge(e);
    let (d, ext) = (d as i32, ext as i32);
    if e.axis() == Axis::Horizontal {
        let (y0, y1) = if oy > 0 { (b.y0, b.y0 + d) } else { (b.y0 - d, b.y0) };
        Rect { x0: b.x0 - ext, y0, x1: b.x1 + ext, y1 }
    } else {
        let (x0, x1) = if ox > 0 { (b.x0, b.x0 + d) } else { (b.x0 - d, b.x0) };
        Rect { x0, y0: b.y0 - ext, x1, y1: b.y1 + ext }
    }
}

/// Perpendicular distance from a line end's edge to a rectangle in its window.
fn eol_gap(e: &Edge, r: &Rect) -> i64 {
    let (ox, oy) = outward_edge(e);
    let at = if e.axis() == Axis::Horizontal { e.a.1 } else { e.a.0 };
    let v = match (ox, oy) {
        (1, _) => r.x0 - at,
        (-1, _) => at - r.x1,
        (_, 1) => r.y0 - at,
        _ => at - r.y1,
    };
    v.max(0) as i64
}

/// `within`: A enclosed by B by less than `d`. B's outside (its complement over the extent of
/// both, grown past `d`) is a layer like any other: an edge of A facing it across space in neither
/// layer, closer than `d`, is the enclosure measured inside B ([`ext_pairs`]), and A meeting it
/// (touching, a corner point included, or overlapping) is A at or across B's boundary, value 0.
/// The overlap of A and B lying wholly inside A, enclosed by A by at least `d`.
fn stitch_enclosure(ma: &Merged, mb: &Merged, d: i64) -> Vec<Marker> {
    let Some(ext) = bbox_of(&ma.tiles) else { return Vec::new() };
    let over = Merged::from_tiles(&boolean::boolean(&ma.tiles, &mb.tiles, Op::And));
    // A's complement near A: an overlap piece that meets it (a corner point included) reaches A's edge
    let outside = Merged::from_tiles(&boolean::boolean(&[grown(&ext, 2)], &ma.tiles, Op::Not));
    let mut keep: Vec<Rect> = Vec::new();
    for c in components(&over) {
        if !c.iter().any(|&i| outside.touches(&over.tiles[i])) {
            keep.extend(c.iter().map(|&i| over.tiles[i]));
        }
    }
    if keep.is_empty() {
        return Vec::new();
    }
    within(&Merged::from_tiles(&keep), ma, d)
}

pub(crate) fn within(ma: &Merged, mb: &Merged, d: i64) -> Vec<Marker> {
    within_lim(ma, mb, d, false)
}

/// [`within`] with the limit's kind: `incl` true measures `<= d` (a pair at exactly `d` is in), false `< d`.
pub(crate) fn within_lim(ma: &Merged, mb: &Merged, d: i64, incl: bool) -> Vec<Marker> {
    within_reading(ma, mb, d, incl, false)
}

/// [`within_lim`] measured through shapes: a facing pair is kept whatever lies between its edges (a pair
/// behind a nearer edge of B's outside included), the other reading of shielding.
pub(crate) fn within_through(ma: &Merged, mb: &Merged, d: i64, incl: bool) -> Vec<Marker> {
    within_reading(ma, mb, d, incl, true)
}

fn within_reading(ma: &Merged, mb: &Merged, d: i64, incl: bool, through: bool) -> Vec<Marker> {
    let Some(ext) = bbox_of(&ma.tiles) else {
        return Vec::new();
    };
    let ext = bbox_of(&mb.tiles).map_or(ext, |b| Rect { x0: ext.x0.min(b.x0), y0: ext.y0.min(b.y0), x1: ext.x1.max(b.x1), y1: ext.y1.max(b.y1) });
    let r = i32::try_from(d).unwrap_or(i32::MAX - 2).saturating_add(if incl { 2 } else { 1 });
    let outside = Merged::from_tiles(&boolean::boolean(&[grown(&ext, r)], &mb.tiles, Op::Not));
    let none = Merged::from_tiles(&[]);
    let (sa, sb) = if through { (&none, &none) } else { (ma, &outside) };
    let mut found = ext_pairs_lim(&ma.edges(), &outside.edges(), d, incl, sa, sb, None, false);
    for m in stitches(ma, &outside, true) {
        if let Marker::Cycle { boxes } = m {
            let b = boxes[0];
            found.push(Marker::Edges { a: [b.x0, b.y0, b.x1, b.y1], b: [b.x0, b.y0, b.x1, b.y1], value: 0 });
        }
    }
    found
}

/// Which way the outline turns from edge `e` to the next, `f`: 1 an outer (convex) corner, -1 an inner one.
fn turn(e: &Edge, f: &Edge) -> i64 {
    let (ux, uy) = (i64::from(e.b.0) - i64::from(e.a.0), i64::from(e.b.1) - i64::from(e.a.1));
    let (vx, vy) = (i64::from(f.b.0) - i64::from(f.a.0), i64::from(f.b.1) - i64::from(f.a.1));
    (ux * vy - uy * vx).signum()
}

/// The outer corners of `m`, sorted.
fn outer_corners(m: &Merged) -> Vec<(i32, i32)> {
    let next = |r: &[Edge], i: usize| r[(i + 1) % r.len()];
    let mut out: Vec<(i32, i32)> = m.rings().iter().flat_map(|r| (0..r.len()).filter(|&i| turn(&r[i], &next(r, i)) > 0).map(|i| r[i].b)).collect();
    out.sort_unstable();
    out
}

/// A result between two points, `d2` the square of their distance.
fn between_points(p: (i32, i32), q: (i32, i32), d2: i64) -> Marker {
    Marker::Edges { a: [p.0, p.1, p.0, p.1], b: [q.0, q.1, q.0, q.1], value: (d2 as f64).sqrt().round() as i64 }
}

/// Outer corners of A that lie on an outer corner of B.
fn kisses(ma: &Merged, mb: &Merged) -> Vec<Marker> {
    let (a, b) = (outer_corners(ma), outer_corners(mb));
    let mut at: Vec<(i32, i32)> = a.into_iter().filter(|p| b.binary_search(p).is_ok()).collect();
    at.dedup();
    at.into_iter().map(|p| between_points(p, p, 0)).collect()
}

/// Per outer corner of A: the nearest overlap of A and B, when it is closer than `d` and not at the corner.
fn stitch_vertices(ma: &Merged, mb: &Merged, d: i64) -> Vec<Marker> {
    let over = Merged::from_tiles(&boolean::boolean(&ma.tiles, &mb.tiles, Op::And));
    let mut out = Vec::new();
    for p in &outer_corners(ma) {
        let at = Rect { x0: p.0, y0: p.1, x1: p.0, y1: p.1 };
        let near = over.idx.within(&at, d as i32, None).into_iter().map(|j| {
            let t = over.tiles[j as usize];
            let q = (p.0.clamp(t.x0, t.x1), p.1.clamp(t.y0, t.y1));
            let (dx, dy) = (i64::from(q.0 - p.0), i64::from(q.1 - p.1));
            (dx * dx + dy * dy, q)
        });
        if let Some((d2, q)) = near.min().filter(|&(d2, _)| d2 > 0 && d2 < d * d) {
            out.push(between_points(*p, q, d2));
        }
    }
    out
}

/// Edges of A shorter than `d` from an inner corner to an outer one, both corners on an overlap of A and B.
/// The length of the edge, not the distance of any two corners: the inner and the outer corner of a plain bend
/// face each other across the wire and are no step.
fn stitch_steps(ma: &Merged, mb: &Merged, d: i64) -> Vec<Marker> {
    let over = Merged::from_tiles(&boolean::boolean(&ma.tiles, &mb.tiles, Op::And));
    let on = |p: (i32, i32)| {
        let at = Rect { x0: p.0, y0: p.1, x1: p.0, y1: p.1 };
        over.idx.within(&at, 1, None).into_iter().any(|j| {
            let t = over.tiles[j as usize];
            t.x0 <= p.0 && p.0 <= t.x1 && t.y0 <= p.1 && p.1 <= t.y1
        })
    };
    let mut out = Vec::new();
    for ring in ma.rings() {
        let n = ring.len();
        for i in 0..n {
            let e = &ring[i];
            let len = e.len();
            let ends = [turn(&ring[(i + n - 1) % n], e), turn(e, &ring[(i + 1) % n])];
            if len < d && ends[0] * ends[1] < 0 && on(e.a) && on(e.b) {
                out.push(Marker::Edges { a: seg(e), b: seg(e), value: len });
            }
        }
    }
    out
}

/// Points where A and B (the same layer for a one-layer check) meet at a corner only: around the point, A fills
/// one quadrant, B the diagonally opposite one, and neither fills the other two (else they share an edge).
/// One result per point, value 0.
pub(crate) fn corner_touches(a: &Merged, b: &Merged) -> Vec<Marker> {
    let fills = |m: &Merged, (x, y): (i32, i32), (sx, sy): (i32, i32)| {
        let q = Rect { x0: x.min(x + sx), y0: y.min(y + sy), x1: x.max(x + sx), y1: y.max(y + sy) };
        m.idx.overlaps(&q).into_iter().any(|j| {
            let u = m.tiles[j as usize];
            u.x0.max(q.x0) < u.x1.min(q.x1) && u.y0.max(q.y0) < u.y1.min(q.y1)
        })
    };
    let mut seen = std::collections::BTreeSet::new();
    let mut out = Vec::new();
    for t in &a.tiles {
        for p in [(t.x0, t.y0), (t.x1, t.y0), (t.x0, t.y1), (t.x1, t.y1)] {
            for (qa, qb, o1, o2) in [((1, 1), (-1, -1), (-1, 1), (1, -1)), ((-1, 1), (1, -1), (1, 1), (-1, -1))] {
                let diag = (fills(a, p, qa) && fills(b, p, qb)) || (fills(a, p, qb) && fills(b, p, qa));
                let off = fills(a, p, o1) || fills(a, p, o2) || fills(b, p, o1) || fills(b, p, o2);
                if diag && !off && seen.insert(p) {
                    out.push(Marker::Edges { a: [p.0, p.1, p.0, p.1], b: [p.0, p.1, p.0, p.1], value: 0 });
                }
            }
        }
    }
    out
}

/// External spacing between edges of `ea` (layer A) and `eb` (layer B): parallel, facing each
/// other (outward normals toward each other), closer than `d`, whatever lies between ([`ext_pairs_lim`], `through`).
/// `run`: side to side only (projecting), with the shared run longer than this.
pub(crate) fn ext_pairs(ea: &[Edge], eb: &[Edge], d: i64, ma: &Merged, mb: &Merged, run: Option<i64>) -> Vec<Marker> {
    ext_pairs_lim(ea, eb, d, false, ma, mb, run, true)
}

/// The runs along edge `e` where `m` covers the row one database unit on its `side` (+1: the higher
/// coordinate), sorted and joined.
pub(crate) fn covered_runs(e: &Edge, side: i32, m: &Merged) -> Vec<(i32, i32)> {
    let h = e.axis() == Axis::Horizontal;
    let (lo, hi) = axis_span(e);
    let c = if h { e.a.1 } else { e.a.0 };
    let (r0, r1) = if side > 0 { (c, c + 1) } else { (c - 1, c) };
    let row = if h { Rect { x0: lo, y0: r0, x1: hi, y1: r1 } } else { Rect { x0: r0, y0: lo, x1: r1, y1: hi } };
    let runs = m
        .idx
        .overlaps(&row)
        .into_iter()
        .map(|j| m.tiles[j as usize])
        .filter(|t| t.x0.max(row.x0) < t.x1.min(row.x1) && t.y0.max(row.y0) < t.y1.min(row.y1))
        .map(|t| if h { (t.x0.max(lo), t.x1.min(hi)) } else { (t.y0.max(lo), t.y1.min(hi)) })
        .collect();
    merge_spans(runs)
}

/// The runs along edge `e` whose outer side `m` does not cover.
pub(crate) fn open_runs(e: &Edge, m: &Merged) -> Vec<(i32, i32)> {
    let (ox, oy) = outward_edge(e);
    let (mut at, hi) = axis_span(e);
    let mut out = Vec::new();
    for (a, b) in covered_runs(e, (ox + oy).signum() as i32, m) {
        if at < a {
            out.push((at, a));
        }
        at = b;
    }
    if at < hi {
        out.push((at, hi));
    }
    out
}

/// The parts of `m`'s edges whose outer side `other` does not cover: those a spacing between the two layers
/// is measured from. Where the layers overlap (a stitch), the buried end of one faces the other's metal and
/// no space, so it is no distance from the next bend of the shape it lies in.
pub(crate) fn open_parts(m: &Merged, other: &Merged) -> Vec<Edge> {
    m.edges().iter().flat_map(|e| open_runs(e, other).into_iter().map(|(lo, hi)| part_of_edge(e, lo, hi))).collect()
}

/// Whether `m` fills the unit square at `p` toward (`dx`, `dy`); straight up or across, those on both sides of the line.
fn starts_solid(m: &Merged, p: (i32, i32), dx: i64, dy: i64) -> bool {
    let sides = |d: i64| if d == 0 { vec![0, -1] } else { vec![if d > 0 { 0 } else { -1 }] };
    sides(dx).iter().all(|&x| {
        sides(dy).iter().all(|&y| {
            let q = Rect { x0: p.0 + x, y0: p.1 + y, x1: p.0 + x + 1, y1: p.1 + y + 1 };
            m.idx.overlaps(&q).into_iter().any(|j| {
                let t = m.tiles[j as usize];
                t.x0 <= q.x0 && t.x1 >= q.x1 && t.y0 <= q.y0 && t.y1 >= q.y1
            })
        })
    })
}

/// [`ext_pairs`] with the limit's kind: `incl` true keeps pairs at most `d` apart (`<= d`), false closer than
/// `d` (`< d`). `through`: a shape between the two edges hides nothing (what a rule with a least run needs, as the nearer
/// pair may be too short to count); only two corners joined through solid all the way, as the two bends of a jog are, are
/// no spacing. Not `through`: a pair with the middle of its gap in a shape is left out.
#[allow(clippy::too_many_arguments)]
pub(crate) fn ext_pairs_lim(ea: &[Edge], eb: &[Edge], d: i64, incl: bool, ma: &Merged, mb: &Merged, run: Option<i64>, through: bool) -> Vec<Marker> {
    let boxes: Vec<Rect> = eb.iter().map(bbox_edge).collect();
    let idx = RegionIndex::build(&boxes);
    let d2 = d * d;
    let reach = if incl { d + 1 } else { d } as i32;
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for a in ea {
        for j in idx.within(&bbox_edge(a), reach, None) {
            let b = &eb[j as usize];
            if a.axis() != b.axis() {
                continue;
            }
            let (ca, cb) = closest_pts(a, b);
            let (dx, dy) = ((cb.0 - ca.0) as i64, (cb.1 - ca.1) as i64);
            let ds = dx * dx + dy * dy;
            if ds == 0 || ds > d2 || (ds == d2 && !incl) {
                continue;
            }
            if let Some(r) = run {
                if !projecting_edges(a, b) {
                    continue;
                }
                let (ra, rb) = (bbox_edge(a), bbox_edge(b));
                let shared = if a.axis() == Axis::Horizontal { ra.x1.min(rb.x1) - ra.x0.max(rb.x0) } else { ra.y1.min(rb.y1) - ra.y0.max(rb.y0) };
                if i64::from(shared) <= r {
                    continue;
                }
            }
            // facing: along the separating direction for a side-to-side pair, along the
            // diagonal for a corner pair
            let dir = if projecting_edges(a, b) {
                if a.axis() == Axis::Horizontal { (0, dy.signum()) } else { (dx.signum(), 0) }
            } else {
                (dx, dy)
            };
            let (oa, ob) = (outward_edge(a), outward_edge(b));
            if oa.0 * dir.0 + oa.1 * dir.1 <= 0 || ob.0 * dir.0 + ob.1 * dir.1 >= 0 {
                continue;
            }
            // (a line that leaves the solid crosses a gap: that is measured)
            if through && !projecting_edges(a, b) && (starts_solid(ma, ca, dx, dy) || starts_solid(mb, cb, -dx, -dy)) && line_inside(&[ma, mb], ca, cb) {
                continue;
            }
            let mid = if projecting_edges(a, b) {
                let (ra, rb) = (bbox_edge(a), bbox_edge(b));
                if a.axis() == Axis::Horizontal {
                    let x = middle(ra.x0.max(rb.x0), ra.x1.min(rb.x1));
                    (x, middle(ca.1, cb.1))
                } else {
                    let y = middle(ra.y0.max(rb.y0), ra.y1.min(rb.y1));
                    (middle(ca.0, cb.0), y)
                }
            } else {
                (middle(ca.0, cb.0), middle(ca.1, cb.1))
            };
            if !through && (point_in_region(mid, &ma.tiles, &ma.idx) || point_in_region(mid, &mb.tiles, &mb.idx)) {
                continue;
            }
            // one result per approach: a side-to-side pair once whichever edge comes first, a
            // corner pair once though both its horizontal and its vertical edges see it
            let k = if projecting_edges(a, b) {
                let (x, y) = (seg(a), seg(b));
                if x <= y { (x, y) } else { (y, x) }
            } else {
                let (x, y) = ([ca.0, ca.1, ca.0, ca.1], [cb.0, cb.1, cb.0, cb.1]);
                if x <= y { (x, y) } else { (y, x) }
            };
            if seen.insert(k) {
                out.push(Marker::Edges { a: seg(a), b: seg(b), value: (ds as f64).sqrt().round() as i64 });
            }
        }
    }
    out
}

/// Odd cycles of the conflict graph over the polygons of A and B.
fn odd_cycles(ma: &Merged, mb: &Merged, d: i64) -> Vec<Marker> {
    // per tile, its polygon (the lowest tile of it): tiles of one shape share only an edge, and two arms of
    // one bent wire closer than d are no conflict
    let comps = |m: &Merged| -> Vec<usize> {
        let mut of = vec![0; m.tiles.len()];
        for c in components(m) {
            c.iter().for_each(|&i| of[i] = c[0]);
        }
        of
    };
    let (ca, cb) = (comps(ma), comps(mb));
    // node ids: A's polygons, then B's, numbered by their lowest tile
    let mut node: BTreeMap<(u8, usize), usize> = BTreeMap::new();
    for (s, c) in [(0u8, &ca), (1u8, &cb)] {
        for &r in c.iter() {
            let n = node.len();
            node.entry((s, r)).or_insert(n);
        }
    }
    let mut bbox: Vec<Option<Rect>> = vec![None; node.len()];
    let mut grow = |n: usize, t: &Rect| {
        bbox[n] = Some(match bbox[n] {
            None => *t,
            Some(b) => Rect { x0: b.x0.min(t.x0), y0: b.y0.min(t.y0), x1: b.x1.max(t.x1), y1: b.y1.max(t.y1) },
        });
    };
    for (i, t) in ma.tiles.iter().enumerate() {
        grow(node[&(0, ca[i])], t);
    }
    for (i, t) in mb.tiles.iter().enumerate() {
        grow(node[&(1, cb[i])], t);
    }
    // conflict edges: two tiles of different polygons closer than d (not touching)
    let gap2 = |a: &Rect, b: &Rect| -> Option<i64> {
        let dx = (a.x0 - b.x1).max(b.x0 - a.x1).max(0) as i64;
        let dy = (a.y0 - b.y1).max(b.y0 - a.y1).max(0) as i64;
        (dx > 0 || dy > 0).then_some(dx * dx + dy * dy)
    };
    let mut adj: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    let sides: [(&Merged, &Vec<usize>, u8); 2] = [(ma, &ca, 0), (mb, &cb, 1)];
    for &(m1, c1, s1) in &sides {
        for &(m2, c2, s2) in &sides {
            if s2 < s1 {
                continue;
            }
            for (i, t) in m1.tiles.iter().enumerate() {
                for j in m2.idx.within(t, d as i32, None) {
                    let u = &m2.tiles[j as usize];
                    let (n1, n2) = (node[&(s1, c1[i])], node[&(s2, c2[j as usize])]);
                    if n1 == n2 {
                        continue;
                    }
                    if gap2(t, u).is_some_and(|g| g < d * d) {
                        adj.entry(n1).or_default().insert(n2);
                        adj.entry(n2).or_default().insert(n1);
                    }
                }
            }
        }
    }
    // breadth first, lowest node first; every non-tree edge joining one side closes an odd cycle
    let mut side: BTreeMap<usize, (u8, usize)> = BTreeMap::new(); // side, parent
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for &start in adj.keys() {
        if side.contains_key(&start) {
            continue;
        }
        side.insert(start, (0, start));
        let mut q = VecDeque::from([start]);
        while let Some(u) = q.pop_front() {
            for &v in &adj[&u] {
                match side.get(&v).copied() {
                    None => {
                        side.insert(v, (1 - side[&u].0, u));
                        q.push_back(v);
                    }
                    Some((s, _)) if s == side[&u].0 && u < v => {
                        let path = |mut x: usize| {
                            let mut p = vec![x];
                            while side[&x].1 != x {
                                x = side[&x].1;
                                p.push(x);
                            }
                            p
                        };
                        let (pu, pv) = (path(u), path(v));
                        let common: BTreeSet<usize> = pu.iter().copied().collect();
                        let lca = *pv.iter().find(|x| common.contains(x)).expect("one tree");
                        let mut cyc: Vec<usize> = pu.iter().copied().take_while(|&x| x != lca).collect();
                        cyc.push(lca);
                        let back: Vec<usize> = pv.iter().copied().take_while(|&x| x != lca).collect();
                        cyc.extend(back.into_iter().rev());
                        let key: BTreeSet<usize> = cyc.iter().copied().collect();
                        if seen.insert(key) {
                            out.push(Marker::Cycle { boxes: cyc.iter().map(|&n| bbox[n].expect("node has tiles")).collect() });
                        }
                    }
                    Some(_) => {}
                }
            }
        }
    }
    out
}

/// Where the two masks meet: each connected piece of A AND B (an overlap), and each abutment
/// of an A edge on a B edge (a zero-width meeting), as one polygon result. With `singular`, a
/// meeting at a corner point only (zero length both ways) counts too, as an `INTERACT ...
/// SINGULAR ALSO` selection counts it.
fn stitches(ma: &Merged, mb: &Merged, singular: bool) -> Vec<Marker> {
    let mut boxes: Vec<Rect> = Vec::new();
    for t in &ma.tiles {
        for j in mb.idx.within(t, 1, None) {
            let u = &mb.tiles[j as usize];
            let r = Rect { x0: t.x0.max(u.x0), y0: t.y0.max(u.y0), x1: t.x1.min(u.x1), y1: t.y1.min(u.y1) };
            // overlap, or a shared edge of positive length (with `singular`, a shared corner point too)
            if r.x0 <= r.x1 && r.y0 <= r.y1 && (singular || r.x0 < r.x1 || r.y0 < r.y1) {
                boxes.push(r);
            }
        }
    }
    // pieces that touch are one meeting
    boxes.sort_by_key(|b| (b.x0, b.y0, b.x1, b.y1));
    boxes.dedup();
    let mut p: Vec<usize> = (0..boxes.len()).collect();
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    let idx = RegionIndex::build(&boxes.iter().map(|b| b.inflate(1)).collect::<Vec<_>>());
    for (i, b) in boxes.iter().enumerate() {
        for j in idx.overlaps(&b.inflate(1)) {
            let c = &boxes[j as usize];
            if b.x0 <= c.x1 && c.x0 <= b.x1 && b.y0 <= c.y1 && c.y0 <= b.y1 {
                let (x, y) = (find(&mut p, i), find(&mut p, j as usize));
                p[x.max(y)] = x.min(y);
            }
        }
    }
    let mut groups: BTreeMap<usize, Rect> = BTreeMap::new();
    for (i, b) in boxes.iter().enumerate() {
        let r = find(&mut p, i);
        let g = groups.entry(r).or_insert(*b);
        *g = Rect { x0: g.x0.min(b.x0), y0: g.y0.min(b.y0), x1: g.x1.max(b.x1), y1: g.y1.max(b.y1) };
    }
    groups.into_values().map(|b| Marker::Cycle { boxes: vec![b] }).collect()
}

/// Run the rule file over the flattened top cell.
pub fn check(lib: &Library, top: Option<&str>, rules: &[MaskRule]) -> Result<Vec<RuleResult>, String> {
    let top = pick_top(lib, top)?;
    let cell = crate::drc::flat(lib, &top)?;
    let mut want: BTreeSet<Layer> = BTreeSet::new();
    for r in rules {
        match &r.kind {
            Kind::Space { layers, .. } => {
                want.extend(layers.iter().copied());
            }
            Kind::Space2 { a, b, .. } => {
                want.extend(a.iter().chain(b).copied());
            }
            Kind::OddCycle { a, b, .. } | Kind::Stitch { a, b, .. } | Kind::Sandwich { a, b, .. } => {
                want.insert(*a);
                want.insert(*b);
            }
            Kind::Eol { layer, to, .. } => {
                want.insert(*layer);
                if let EolTarget::Layer(l) | EolTarget::LineEnd(Some(l)) = to {
                    want.insert(*l);
                }
            }
            Kind::Ratio { num, den, exempt, inside, .. } => {
                want.extend(num.iter().chain(den).chain(exempt).copied());
                want.extend(inside.iter().copied());
            }
            Kind::Width { layers, .. } | Kind::Area { layers, .. } | Kind::Hole { layers, .. } | Kind::ShortVertex { layers, .. } | Kind::Notch { layers, .. } | Kind::Orthogonal { layers } | Kind::Forbid { layers } | Kind::Rectangle { layers } | Kind::Size { layers, .. } | Kind::MaxWidth { layers, .. } | Kind::WideSpace { layers, .. } | Kind::Joint { layers, .. } => {
                want.extend(layers.iter().copied());
            }
            Kind::EndSide { layer, .. } => {
                want.insert(*layer);
            }
            Kind::Within { a, b, .. } => {
                want.extend(a.iter().copied());
                want.insert(*b);
            }
            Kind::StitchEnc { a, b, .. } | Kind::Kiss { a, b } | Kind::StitchVertex { a, b, .. } | Kind::StitchStep { a, b, .. } => {
                want.insert(*a);
                want.insert(*b);
            }
            Kind::Beyond { a, b, .. } => {
                want.extend(a.iter().copied());
                want.extend(b.iter().copied());
            }
            Kind::Neighbors { a, b, .. } => {
                want.extend(a.iter().copied());
                if let Some(b) = b {
                    want.extend(b.iter().copied());
                }
            }
            Kind::Expr { first, steps } => {
                want.extend(first.iter().copied());
                for (_, l) in steps {
                    want.extend(l.iter().copied());
                }
            }
            Kind::NotChecked { .. } => {}
        }
        if let Region::Exclude(l) | Region::Only(l) = r.region {
            want.insert(l);
        }
        want.extend(r.interacting.iter().copied());
    }
    let mut polys: BTreeMap<Layer, Vec<Vec<(i32, i32)>>> = BTreeMap::new();
    for e in &cell.elements {
        let (l, p) = elem_poly(e);
        if let Some(p) = p.filter(|_| want.contains(&l)) {
            polys.entry(l).or_default().push(p);
        }
    }
    // the drawn outlines as written (the merge squares off a non-orthogonal polygon), for `orthogonal`
    let mut drawn: BTreeMap<Layer, Vec<Vec<(i32, i32)>>> = BTreeMap::new();
    for e in &cell.elements {
        if let crate::layout::gds::Element::Boundary { layer, datatype, pts } = e {
            let l = Layer::new(*layer, *datatype);
            if want.contains(&l) {
                drawn.entry(l).or_default().push(pts.clone());
            }
        }
    }
    let merged: BTreeMap<Layer, Merged> = want.iter().map(|l| (*l, Merged::new(polys.get(l).map_or(&[][..], |v| v)))).collect();
    let mut out = Vec::new();
    // unions shared between rules (a balance rule pair, min and max, reads the same two)
    let mut unions: BTreeMap<Vec<Layer>, Merged> = BTreeMap::new();
    let union_of = |ls: &[Layer]| {
        let v: Vec<Vec<(i32, i32)>> = ls.iter().flat_map(|l| polys.get(l).cloned().unwrap_or_default()).collect();
        Merged::new(&v)
    };
    for r in rules {
        let sets: Vec<&Vec<Layer>> = match &r.kind {
            Kind::Space { layers, .. } => vec![layers],
            Kind::Space2 { a, b, .. } => vec![a, b],
            Kind::Within { a, .. } => vec![a],
            Kind::Beyond { a, b, .. } => vec![a, b],
            Kind::Expr { first, steps } => std::iter::once(first).chain(steps.iter().map(|(_, l)| l)).collect(),
            Kind::Neighbors { a, b, .. } => std::iter::once(a).chain(b.as_ref()).collect(),
            _ => vec![],
        };
        for ls in sets.into_iter().chain([&r.interacting]).filter(|ls| ls.len() > 1) {
            if !unions.contains_key(ls) {
                unions.insert(ls.clone(), union_of(ls));
            }
        }
    }
    for r in rules {
        let (limit, markers) = match &r.kind {
            Kind::NotChecked { why } => {
                out.push(RuleResult { name: r.name.clone(), kind: r.kind_name(), severity: r.severity, limit: 0, checked: false, why_not: Some(why.clone()), markers: vec![], measured: 0, range_ppm: None });
                continue;
            }
            Kind::Ratio { num, den, window, step, min, max, exempt, inside, min_extent } => {
                for ls in [num, den, exempt] {
                    unions.entry(ls.clone()).or_insert_with(|| {
                        let v: Vec<Vec<(i32, i32)>> = ls.iter().flat_map(|l| polys.get(l).cloned().unwrap_or_default()).collect();
                        Merged::new(&v)
                    });
                }
                let (mn, md, mx) = (&unions[num], &unions[den], &unions[exempt]);
                let ext = match inside {
                    Some(l) => bbox_of(&merged[l].tiles),
                    None => cell_bbox(&cell),
                };
                let wide = |e: &Rect| i64::from(e.x1) - i64::from(e.x0) >= *min_extent && i64::from(e.y1) - i64::from(e.y0) >= *min_extent;
                let (markers, measured, range_ppm) = match ext.filter(wide) {
                    None => (Vec::new(), 0, None),
                    Some(ext) => ratio_windows(mn, md, (!exempt.is_empty()).then_some(mx), ext, *window, *step, *min, *max),
                };
                let limit = min.or(*max).unwrap_or(0);
                out.push(RuleResult { name: r.name.clone(), kind: r.kind_name(), severity: r.severity, limit, checked: true, why_not: None, markers, measured, range_ppm });
                continue;
            }
            Kind::Width { layers, .. } | Kind::Area { layers, .. } | Kind::Hole { layers, .. } | Kind::ShortVertex { layers, .. } | Kind::Notch { layers, .. } | Kind::Orthogonal { layers } | Kind::Forbid { layers } | Kind::Rectangle { layers } | Kind::Size { layers, .. } | Kind::MaxWidth { layers, .. } | Kind::WideSpace { layers, .. } | Kind::Joint { layers, .. } => {
                if layers.len() > 1 && !unions.contains_key(layers) {
                    unions.insert(layers.clone(), union_of(layers));
                }
                let get = |ls: &Vec<Layer>| if ls.len() > 1 { &unions[ls] } else { &merged[&ls[0]] };
                let m = get(layers);
                if r.interacting.is_empty() {
                    shape_rule(&r.kind, m, layers, &drawn)
                } else {
                    shape_rule(&r.kind, &interacting_part(m, get(&r.interacting)), layers, &drawn)
                }
            }
            Kind::Space { layers, d } => {
                let m = if layers.len() > 1 { &unions[layers] } else { &merged[&layers[0]] };
                let e = m.edges();
                let mut found = ext_pairs(&e, &e, *d, m, m, None);
                found.extend(corner_touches(m, m));
                (*d, found)
            }
            Kind::Space2 { a, b, d, touch } => {
                let ma = if a.len() > 1 { &unions[a] } else { &merged[&a[0]] };
                let mb = if b.len() > 1 { &unions[b] } else { &merged[&b[0]] };
                let mut found = ext_pairs(&open_parts(ma, mb), &open_parts(mb, ma), *d, ma, mb, None);
                found.extend(corner_touches(ma, mb));
                if *touch {
                    found.extend(stitches(ma, mb, false));
                }
                (*d, found)
            }
            Kind::OddCycle { a, b, d } => (*d, odd_cycles(&merged[a], &merged[b], *d)),
            Kind::Stitch { a, b, singular } => (0, stitches(&merged[a], &merged[b], *singular)),
            Kind::EndSide { layer, d, p } => (*d, end_sides(&merged[layer], *d, p)),
            Kind::Within { a, b, d } => {
                let ma = if a.len() > 1 { &unions[a] } else { &merged[&a[0]] };
                (*d, within(ma, &merged[b], *d))
            }
            Kind::StitchEnc { a, b, d } => (*d, stitch_enclosure(&merged[a], &merged[b], *d)),
            Kind::Kiss { a, b } => (0, kisses(&merged[a], &merged[b])),
            Kind::StitchVertex { a, b, d } => (*d, stitch_vertices(&merged[a], &merged[b], *d)),
            Kind::StitchStep { a, b, d } => (*d, stitch_steps(&merged[a], &merged[b], *d)),
            Kind::Beyond { a, b, d } => {
                let ma = if a.len() > 1 { &unions[a] } else { &merged[&a[0]] };
                let mb = if b.len() > 1 { &unions[b] } else { &merged[&b[0]] };
                (*d, beyond(ma, mb, *d))
            }
            Kind::Neighbors { a, b, op, n, d } => {
                let get = |ls: &Vec<Layer>| if ls.len() > 1 { &unions[ls] } else { &merged[&ls[0]] };
                (*d, neighbors(get(a), b.as_ref().map(get), *op, *n, *d))
            }
            Kind::Expr { first, steps } => {
                let get = |ls: &Vec<Layer>| if ls.len() > 1 { &unions[ls] } else { &merged[&ls[0]] };
                let mut cur: Option<Merged> = None;
                for (op, ls) in steps {
                    cur = Some(bool_step(cur.as_ref().unwrap_or_else(|| get(first)), *op, get(ls)));
                }
                (0, every_polygon(cur.as_ref().unwrap_or_else(|| get(first))))
            }
            Kind::Sandwich { a, b, wlo, whi, s, run, dlo, dhi } => (*dlo, sandwiches(&merged[a], &merged[b], (*wlo, *whi), *s, *run, (*dlo, *dhi))),
            Kind::Eol { layer, d, eol_max, adj_min, ext, len_lt, len_ge, to } => {
                let m = &merged[layer];
                let in_band = |e: &Edge| len_lt.is_none_or(|v| e.len() < v) && len_ge.is_none_or(|v| e.len() >= v);
                let ends: Vec<Edge> = line_ends(m, *eol_max, *adj_min).into_iter().filter(in_band).collect();
                let mut found = Vec::new();
                match to {
                    EolTarget::SameLayer | EolTarget::Layer(_) => {
                        let t = match to {
                            EolTarget::Layer(l) => &merged[l],
                            _ => m,
                        };
                        for e in &ends {
                            // a target that covers or abuts the end itself is the two masks meeting
                            // (a stitch), not a spacing: external spacing measures across space
                            // only, and the `stitch` kind reports the meeting
                            if matches!(to, EolTarget::Layer(_)) && t.touches(&bbox_edge(e)) {
                                continue;
                            }
                            if let Some(hit) = t.overlaps_open(&eol_window(e, *d, *ext)) {
                                let near = hit.iter().min_by_key(|h| (eol_gap(e, h), h.x0, h.y0)).expect("hit");
                                found.push(Marker::Edges { a: seg(e), b: [near.x0, near.y0, near.x1, near.y1], value: eol_gap(e, near) });
                            }
                        }
                    }
                    EolTarget::LineEnd(other) => {
                        // both ends of the pair are line ends of the rule, so the length band holds for both
                        let all: Vec<Edge> = line_ends(other.map_or(m, |l| &merged[&l]), *eol_max, *adj_min).into_iter().filter(in_band).collect();
                        let idx = RegionIndex::build(&all.iter().map(bbox_edge).collect::<Vec<_>>());
                        let mut seen = BTreeSet::new();
                        for e in &ends {
                            let w = eol_window(e, *d, *ext);
                            // the other end is widened too: it can reach into the window from `ext` beside it
                            let mut near = idx.overlaps(&grown(&w, *ext as i32 + 1));
                            near.sort_unstable();
                            for f in near.into_iter().map(|j| &all[j as usize]) {
                                if f == e || f.axis() != e.axis() || outward_edge(f) != (-outward_edge(e).0, -outward_edge(e).1) {
                                    continue;
                                }
                                // the other end, widened by ext the same way, inside the open window
                                let fb = eol_window(f, 0, *ext);
                                let fb = Rect { x0: fb.x0, y0: fb.y0, x1: fb.x1.max(fb.x0), y1: fb.y1.max(fb.y0) };
                                let g = eol_gap(e, &bbox_edge(f));
                                let along = if e.axis() == Axis::Horizontal { w.x0.max(fb.x0) < w.x1.min(fb.x1) } else { w.y0.max(fb.y0) < w.y1.min(fb.y1) };
                                if g > 0 && g < *d && along {
                                    let k = if seg(e) <= seg(f) { (seg(e), seg(f)) } else { (seg(f), seg(e)) };
                                    if seen.insert(k) {
                                        found.push(Marker::Edges { a: k.0, b: k.1, value: g });
                                    }
                                }
                            }
                        }
                    }
                }
                (*d, found)
            }
        };
        let markers = match r.region {
            Region::All => markers,
            Region::Exclude(l) | Region::Only(l) => {
                let keep_inside = matches!(r.region, Region::Only(_));
                let m = &merged[&l];
                markers
                    .into_iter()
                    .filter(|mk| {
                        let inside = match mk {
                            Marker::Edges { a, b, .. } => m.touches(&seg_box(a)) && m.touches(&seg_box(b)),
                            Marker::Cycle { boxes } => boxes.iter().all(|b| m.touches(b)),
                            Marker::Window { rect, .. } | Marker::Shape { rect, .. } => m.touches(rect),
                        };
                        inside == keep_inside
                    })
                    .collect()
            }
        };
        out.push(RuleResult { name: r.name.clone(), kind: r.kind_name(), severity: r.severity, limit, checked: true, why_not: None, markers, measured: 0, range_ppm: None });
    }
    Ok(out)
}

/// The shape rules (`width`, `area`, `hole`, `shortvertex`, `orthogonal`) on merged region `m`
/// (the union of `layers`); `polys` holds the drawn polygons, for `orthogonal`.
fn shape_rule(kind: &Kind, m: &Merged, layers: &[Layer], polys: &BTreeMap<Layer, Vec<Vec<(i32, i32)>>>) -> (i64, Vec<Marker>) {
    match kind {
        Kind::Width { d, .. } => (*d, narrow(m, *d)),
        Kind::Area { a, shape, .. } => (*a, small_polygons(m, *a, *shape)),
        Kind::Hole { a, .. } => (*a, small_holes(m, *a)),
        Kind::ShortVertex { d, .. } => (*d, short_vertices(m, *d)),
        Kind::Notch { len, side, w, .. } => (*w, thin_notches(m, *len, *side, *w)),
        Kind::Orthogonal { .. } => (0, off_axis(layers, polys)),
        Kind::Forbid { .. } => (0, every_polygon(m)),
        Kind::Rectangle { .. } => (0, not_sized(m, None)),
        Kind::Size { w, h, .. } => (*w, not_sized(m, Some((*w, *h)))),
        Kind::MaxWidth { w, .. } => (*w, wide_polygons(m, *w)),
        Kind::Joint { w, len, eol, adj, d, .. } => (*d, joint_space(m, *w, *len, *eol, *adj, *d)),
        Kind::WideSpace { w, d, to, run, bridge, jog, .. } => {
            let a = wide_part(m, *w);
            let other;
            let b: &Merged = match to {
                Some(t) => {
                    other = wide_part(m, *t);
                    &other
                }
                None => m,
            };
            if *bridge != Bridge::None || jog.is_some() {
                (*d, bridged_pairs(&a, b, m, *d, *run, *bridge, *jog))
            } else {
                (*d, ext_pairs(&a.edges(), &b.edges(), *d, &a, b, Some(*run)))
            }
        }
        _ => (0, Vec::new()),
    }
}

/// Interior width below `d`: two boundary edges of one region facing each other across its
/// inside (parallel, opposite outward normals, overlapping along their length), closer than `d`,
/// with the rectangle between them wholly inside the region. The projecting (side to side) form.
pub(crate) fn narrow(m: &Merged, d: i64) -> Vec<Marker> {
    narrow_lim(m, d, false)
}

/// [`narrow`] with the limit's kind: `incl` true keeps widths at most `d` (`<= d`), false under `d` (`< d`).
pub(crate) fn narrow_lim(m: &Merged, d: i64, incl: bool) -> Vec<Marker> {
    let edges = m.edges();
    let boxes: Vec<Rect> = edges.iter().map(bbox_edge).collect();
    let idx = RegionIndex::build(&boxes);
    let reach = if incl { d + 1 } else { d } as i32;
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for (i, a) in edges.iter().enumerate() {
        let (ox, oy) = outward_edge(a);
        for j in idx.within(&bbox_edge(a), reach, None) {
            let b = &edges[j as usize];
            if j as usize == i || b.axis() != a.axis() || outward_edge(b) != (-ox, -oy) || !projecting_edges(a, b) {
                continue;
            }
            let (ba, bb) = (bbox_edge(a), bbox_edge(b));
            // b lies on a's inner side: against a's outward normal
            let (gap, between) = if a.axis() == Axis::Horizontal {
                let g = if oy > 0 { i64::from(ba.y0) - i64::from(bb.y0) } else { i64::from(bb.y0) - i64::from(ba.y0) };
                let (x0, x1) = (ba.x0.max(bb.x0), ba.x1.min(bb.x1));
                (g, Rect { x0, y0: ba.y0.min(bb.y0), x1, y1: ba.y0.max(bb.y0) })
            } else {
                let g = if ox > 0 { i64::from(ba.x0) - i64::from(bb.x0) } else { i64::from(bb.x0) - i64::from(ba.x0) };
                let (y0, y1) = (ba.y0.max(bb.y0), ba.y1.min(bb.y1));
                (g, Rect { x0: ba.x0.min(bb.x0), y0, x1: ba.x0.max(bb.x0), y1 })
            };
            if gap <= 0 || gap > d || (gap == d && !incl) {
                continue;
            }
            let want = i64::from(between.x1 - between.x0) * i64::from(between.y1 - between.y0);
            let have: i64 = m
                .overlaps_open(&between)
                .unwrap_or_default()
                .iter()
                .map(|t| {
                    let dx = i64::from(t.x1.min(between.x1)) - i64::from(t.x0.max(between.x0));
                    let dy = i64::from(t.y1.min(between.y1)) - i64::from(t.y0.max(between.y0));
                    dx.max(0) * dy.max(0)
                })
                .sum();
            if have != want {
                continue;
            }
            let key = if i < j as usize { (i, j as usize) } else { (j as usize, i) };
            if seen.insert(key) {
                out.push(Marker::Edges { a: seg(a), b: seg(b), value: gap });
            }
        }
    }
    out
}

/// Is the straight line from `p` to `q` inside the layers `ms` together all the way? Exact: each tile covers a part of it, in units of
/// one over |dx| |dy| of its length (a direction it does not run in counts as 1).
fn line_inside(ms: &[&Merged], p: (i32, i32), q: (i32, i32)) -> bool {
    let (dx, dy) = (i128::from(q.0) - i128::from(p.0), i128::from(q.1) - i128::from(p.1));
    let (nx, ny) = (dx.abs().max(1), dy.abs().max(1));
    let near = Rect { x0: p.0.min(q.0) - 1, y0: p.1.min(q.1) - 1, x1: p.0.max(q.0) + 1, y1: p.1.max(q.1) + 1 };
    // the part of the line with lo <= p + t d <= hi, t scaled by `scale` = nx ny / |d|
    let part = |p: i32, d: i128, lo: i32, hi: i32, scale: i128| -> (i128, i128) {
        let (l, h) = (i128::from(lo) - i128::from(p), i128::from(hi) - i128::from(p));
        match d.signum() {
            0 if l <= 0 && h >= 0 => (0, nx * ny),
            0 => (1, 0),
            1 => (l * scale, h * scale),
            _ => (-h * scale, -l * scale),
        }
    };
    let mut parts: Vec<(i128, i128)> = ms
        .iter()
        .flat_map(|m| m.idx.overlaps(&near).into_iter().map(|i| m.tiles[i as usize]))
        .filter_map(|t| {
            let (x, y) = (part(p.0, dx, t.x0, t.x1, ny), part(p.1, dy, t.y0, t.y1, nx));
            let r = (x.0.max(y.0).max(0), x.1.min(y.1).min(nx * ny));
            (r.0 <= r.1).then_some(r)
        })
        .collect();
    parts.sort_unstable();
    let mut at = 0;
    for (lo, hi) in parts {
        if lo > at {
            return false;
        }
        at = at.max(hi);
    }
    at >= nx * ny
}

/// What lies between two edges: over the run they share, else between their nearest ends; no side of it empty.
pub(crate) fn between_edges(a: &Rect, b: &Rect) -> Rect {
    let axis = |a0: i32, a1: i32, b0: i32, b1: i32| {
        let (p, q) = (a0.max(b0), a1.min(b1));
        if p == q { (p - 1, q + 1) } else { (p.min(q), p.max(q)) }
    };
    let (x, y) = (axis(a.x0, a.x1, b.x0, b.x1), axis(a.y0, a.y1, b.y0, b.y1));
    Rect { x0: x.0, y0: y.0, x1: x.1, y1: y.1 }
}

/// Internal distance of two layers: an edge of A and an edge of B, parallel, each on the other's inner side, closer than `d`
/// (`incl`: at most) at their nearest points, where A and B overlap between them. Where A lies inside B that is from an edge
/// of A across A to the far edge of B, as the OPPOSITE form measures it. Two shapes apart have no overlap to measure, however
/// near their corners.
pub(crate) fn internal_pairs(ma: &Merged, mb: &Merged, d: i64, incl: bool) -> Vec<Marker> {
    let both = Merged::from_tiles(&boolean::boolean(&ma.tiles, &mb.tiles, Op::And));
    let (ea, eb) = (ma.edges(), mb.edges());
    let boxes: Vec<Rect> = eb.iter().map(bbox_edge).collect();
    let idx = RegionIndex::build(&boxes);
    let reach = if incl { d + 1 } else { d } as i32;
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for a in &ea {
        let oa = outward_edge(a);
        for j in idx.within(&bbox_edge(a), reach, None) {
            let b = &eb[j as usize];
            if b.axis() != a.axis() || outward_edge(b) != (-oa.0, -oa.1) {
                continue;
            }
            let (ca, cb) = closest_pts(a, b);
            let (dx, dy) = (i64::from(cb.0) - i64::from(ca.0), i64::from(cb.1) - i64::from(ca.1));
            let ds = dx * dx + dy * dy;
            if ds == 0 || ds > d * d || (ds == d * d && !incl) || oa.0 * dx + oa.1 * dy >= 0 {
                continue;
            }
            if both.overlaps_open(&between_edges(&bbox_edge(a), &bbox_edge(b))).is_none() {
                continue;
            }
            // a corner pair once, though both the horizontal and the vertical edges at the two corners see it
            let k = if projecting_edges(a, b) { (seg(a), seg(b)) } else { ([ca.0, ca.1, ca.0, ca.1], [cb.0, cb.1, cb.0, cb.1]) };
            if seen.insert(k) {
                out.push(Marker::Edges { a: seg(a), b: seg(b), value: (ds as f64).sqrt().round() as i64 });
            }
        }
    }
    out
}

/// Interior width from corner to corner: two parallel edges of one region that share no run, each with the other on its
/// inner side, their closest corners closer than `d` (`incl`: at most) with solid all the way between them. The neck where
/// two blocks of one shape overlap by a corner; [`narrow_lim`] has the pairs that share a run.
pub(crate) fn corner_widths(m: &Merged, d: i64, incl: bool) -> Vec<Marker> {
    let edges = m.edges();
    let boxes: Vec<Rect> = edges.iter().map(bbox_edge).collect();
    let idx = RegionIndex::build(&boxes);
    let reach = if incl { d + 1 } else { d } as i32;
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for (i, a) in edges.iter().enumerate() {
        let oa = outward_edge(a);
        for j in idx.within(&bbox_edge(a), reach, None) {
            let b = &edges[j as usize];
            if j as usize <= i || b.axis() != a.axis() || outward_edge(b) != (-oa.0, -oa.1) || projecting_edges(a, b) {
                continue;
            }
            let (ca, cb) = closest_pts(a, b);
            let (dx, dy) = (i64::from(cb.0) - i64::from(ca.0), i64::from(cb.1) - i64::from(ca.1));
            let ds = dx * dx + dy * dy;
            if ds == 0 || ds > d * d || (ds == d * d && !incl) || oa.0 * dx + oa.1 * dy >= 0 {
                continue;
            }
            if !starts_solid(m, ca, dx, dy) || !starts_solid(m, cb, -dx, -dy) || !line_inside(&[m], ca, cb) {
                continue;
            }
            // once, though both the horizontal and the vertical edges at the two corners see it
            if seen.insert((ca.min(cb), ca.max(cb))) {
                out.push(Marker::Edges { a: seg(a), b: seg(b), value: (ds as f64).sqrt().round() as i64 });
            }
        }
    }
    out
}

/// The polygons of a merged region: groups of its tiles that share an edge of positive length.
/// The polygons of `m` (its components) that touch `l`: overlap, a shared edge, or a corner point.
fn interacting_part(m: &Merged, l: &Merged) -> Merged {
    let mut keep: Vec<Rect> = Vec::new();
    for c in components(m) {
        // the index answers overlap; widened by one unit it also returns tiles that only abut or
        // meet at a corner, which the closed comparison then keeps (as `stitches` does)
        let meets = |t: &Rect| {
            l.idx.within(t, 1, None).into_iter().any(|j| {
                let u = l.tiles[j as usize];
                u.x0 <= t.x1 && t.x0 <= u.x1 && u.y0 <= t.y1 && t.y0 <= u.y1
            })
        };
        if c.iter().any(|&i| meets(&m.tiles[i])) {
            keep.extend(c.iter().map(|&i| m.tiles[i]));
        }
    }
    Merged::from_tiles(&keep)
}

pub(crate) fn components(m: &Merged) -> Vec<Vec<usize>> {
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    let n = m.tiles.len();
    let mut p: Vec<usize> = (0..n).collect();
    for i in 0..n {
        let a = m.tiles[i];
        for j in m.idx.within(&a, 1, None) {
            let j = j as usize;
            if j <= i {
                continue;
            }
            let b = m.tiles[j];
            let ox = i64::from(a.x1.min(b.x1)) - i64::from(a.x0.max(b.x0));
            let oy = i64::from(a.y1.min(b.y1)) - i64::from(a.y0.max(b.y0));
            if ox >= 0 && oy >= 0 && (ox > 0 || oy > 0) {
                let (ra, rb) = (find(&mut p, i), find(&mut p, j));
                p[ra.max(rb)] = ra.min(rb);
            }
        }
    }
    let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for i in 0..n {
        let r = find(&mut p, i);
        groups.entry(r).or_default().push(i);
    }
    groups.into_values().collect()
}

/// Polygons whose area is below `a`; `shape` keeps only rectangles or only non-rectangles.
fn small_polygons(m: &Merged, a: i64, shape: AreaShape) -> Vec<Marker> {
    let mut out = Vec::new();
    for g in components(m) {
        let area: i64 = g.iter().map(|&i| {
            let t = m.tiles[i];
            i64::from(t.x1 - t.x0) * i64::from(t.y1 - t.y0)
        }).sum();
        let bb = bbox_of(&g.iter().map(|&i| m.tiles[i]).collect::<Vec<_>>()).expect("a component has a tile");
        let is_rect = area == i64::from(bb.x1 - bb.x0) * i64::from(bb.y1 - bb.y0);
        let keep = match shape {
            AreaShape::Any => true,
            AreaShape::Rect => is_rect,
            AreaShape::NotRect => !is_rect,
        };
        if keep && area < a {
            out.push(Marker::Shape { rect: bb, value: area });
        }
    }
    out
}

/// Merged polygons that are not a rectangle, or (`size`) not a `w` by `h` rectangle in either
/// orientation. The marker is the polygon's bounding box, its value the polygon's area.
/// The maximum width: each polygon of the part of `m` wider than `w` ([`wide_part`]; a strip
/// exactly `w` wide is not wider) is one result, its bounding box and its area. The part, not the
/// whole polygon that has one: the result is what a `WITH WIDTH > w` selection outputs.
/// The parts of `ma` farther than `d` from `mb`: `ma` minus `mb` grown by `d` (square corners, as
/// `SIZE`), one result per polygon.
fn beyond(ma: &Merged, mb: &Merged, d: i64) -> Vec<Marker> {
    if ma.tiles.is_empty() {
        return Vec::new();
    }
    let r = i32::try_from(d).unwrap_or(i32::MAX / 2);
    let near: Vec<Rect> = mb.tiles.iter().map(|t| grown(t, r)).collect();
    let near = boolean::boolean(&near, &[], Op::Or);
    every_polygon(&Merged::from_tiles(&boolean::boolean(&ma.tiles, &near, Op::Not)))
}

/// Polygons of `ma` whose count of neighbours (polygons of `mb`, or of `ma` other than itself) with a
/// centre closer than `d` compares `op` to `n`. Centres are bounding-box middles, kept doubled so a
/// half-unit centre stays exact; the distance is Euclidean. A sweep over x finds the candidates.
fn neighbors(ma: &Merged, mb: Option<&Merged>, op: CountOp, n: i64, d: i64) -> Vec<Marker> {
    let polys = |m: &Merged| -> Vec<(Rect, (i64, i64))> {
        components(m).into_iter().map(|g| {
            let bb = bbox_of(&g.iter().map(|&i| m.tiles[i]).collect::<Vec<_>>()).expect("a component has a tile");
            (bb, (i64::from(bb.x0) + i64::from(bb.x1), i64::from(bb.y0) + i64::from(bb.y1)))
        }).collect()
    };
    let a = polys(ma);
    let mut b: Vec<(i64, i64)> = match mb {
        Some(m) => polys(m).into_iter().map(|(_, c)| c).collect(),
        None => a.iter().map(|(_, c)| *c).collect(),
    };
    b.sort_unstable();
    let r = 2 * d; // doubled coordinates
    let mut out = Vec::new();
    for (bb, (cx, cy)) in &a {
        let lo = b.partition_point(|p| p.0 <= cx - r);
        let mut c: i64 = 0;
        for &(x, y) in b[lo..].iter().take_while(|p| p.0 < cx + r) {
            let (dx, dy) = (x - cx, y - cy);
            if dx * dx + dy * dy < r * r {
                c += 1;
            }
        }
        if mb.is_none() {
            c -= 1; // itself, at distance 0
        }
        if op.holds(c, n) {
            out.push(Marker::Shape { rect: *bb, value: c });
        }
    }
    out
}

/// One step of an `expr` rule: `m op l`.
fn bool_step(m: &Merged, op: BoolOp, l: &Merged) -> Merged {
    let area = |t: &Rect| i64::from(t.x1 - t.x0) * i64::from(t.y1 - t.y0);
    // the area a tile shares with `l` (its tiles are disjoint after the merge, so the sum is exact)
    let shared = |t: &Rect| -> i64 {
        l.idx.overlaps(t).into_iter().map(|j| {
            let u = l.tiles[j as usize];
            let w = i64::from(t.x1.min(u.x1)) - i64::from(t.x0.max(u.x0));
            let h = i64::from(t.y1.min(u.y1)) - i64::from(t.y0.max(u.y0));
            if w > 0 && h > 0 { w * h } else { 0 }
        }).sum()
    };
    // overlap, a shared edge or a corner point (as `interacting_part`)
    let meets = |t: &Rect| {
        l.idx.within(t, 1, None).into_iter().any(|j| {
            let u = l.tiles[j as usize];
            u.x0 <= t.x1 && t.x0 <= u.x1 && u.y0 <= t.y1 && t.y0 <= u.y1
        })
    };
    let select = |keep: &dyn Fn(&[Rect]) -> bool| {
        let mut out: Vec<Rect> = Vec::new();
        for c in components(m) {
            let tiles: Vec<Rect> = c.iter().map(|&i| m.tiles[i]).collect();
            if keep(&tiles) {
                out.extend(tiles);
            }
        }
        Merged::from_tiles(&out)
    };
    match op {
        BoolOp::And => Merged::from_tiles(&boolean::boolean(&m.tiles, &l.tiles, Op::And)),
        BoolOp::Or => Merged::from_tiles(&boolean::boolean(&m.tiles, &l.tiles, Op::Or)),
        BoolOp::Not => Merged::from_tiles(&boolean::boolean(&m.tiles, &l.tiles, Op::Not)),
        BoolOp::Inside => select(&|ts| ts.iter().map(&shared).sum::<i64>() == ts.iter().map(&area).sum::<i64>()),
        BoolOp::Outside => select(&|ts| ts.iter().all(|t| shared(t) == 0)),
        BoolOp::Interact => select(&|ts| ts.iter().any(&meets)),
        BoolOp::NotInteract => select(&|ts| !ts.iter().any(&meets)),
    }
}

/// Each polygon of `m`, as its bounding box with its area: for a layer that must not be drawn.
pub(crate) fn every_polygon(m: &Merged) -> Vec<Marker> {
    let mut out = Vec::new();
    for g in components(m) {
        let tiles: Vec<Rect> = g.iter().map(|&i| m.tiles[i]).collect();
        let area = tiles.iter().map(|t| i64::from(t.x1 - t.x0) * i64::from(t.y1 - t.y0)).sum();
        out.push(Marker::Shape { rect: bbox_of(&tiles).expect("a component has a tile"), value: area });
    }
    out
}

fn wide_polygons(m: &Merged, w: i64) -> Vec<Marker> {
    let a = wide_part(m, w);
    components(&a)
        .into_iter()
        .map(|g| {
            let tiles: Vec<Rect> = g.iter().map(|&i| a.tiles[i]).collect();
            let area = tiles.iter().map(|t| i64::from(t.x1 - t.x0) * i64::from(t.y1 - t.y0)).sum();
            Marker::Shape { rect: bbox_of(&tiles).expect("a component has a tile"), value: area }
        })
        .collect()
}

fn not_sized(m: &Merged, size: Option<(i64, i64)>) -> Vec<Marker> {
    let mut out = Vec::new();
    for g in components(m) {
        let area: i64 = g.iter().map(|&i| {
            let t = m.tiles[i];
            i64::from(t.x1 - t.x0) * i64::from(t.y1 - t.y0)
        }).sum();
        let bb = bbox_of(&g.iter().map(|&i| m.tiles[i]).collect::<Vec<_>>()).expect("a component has a tile");
        let (bw, bh) = (i64::from(bb.x1 - bb.x0), i64::from(bb.y1 - bb.y0));
        let ok = area == bw * bh && size.is_none_or(|(w, h)| (bw, bh) == (w, h) || (bw, bh) == (h, w));
        if !ok {
            out.push(Marker::Shape { rect: bb, value: area });
        }
    }
    out
}

/// Twice the signed area of a ring (positive with the solid on the left, an outer boundary).
fn ring_area2(r: &[Edge]) -> i64 {
    r.iter().map(|e| i64::from(e.a.0) * i64::from(e.b.1) - i64::from(e.b.0) * i64::from(e.a.1)).sum()
}

/// Holes (rings with the solid outside them) whose area is below `a`.
/// Notch bottoms with thin metal behind: an edge whose two corners are concave (the ring turns
/// right at both ends; metal is on its left), shorter than `len`, with a neighbouring edge (a notch
/// side) shorter than `side`, and an edge of the same region facing it from inside, side to side,
/// closer than `w`. One result per such edge.
fn thin_notches(m: &Merged, len: i64, side: i64, w: i64) -> Vec<Marker> {
    let elen = |e: &Edge| i64::from((e.b.0 - e.a.0).abs() + (e.b.1 - e.a.1).abs());
    let cross = |e: &Edge, f: &Edge| -> i64 {
        let (ux, uy) = (i64::from(e.b.0 - e.a.0), i64::from(e.b.1 - e.a.1));
        let (vx, vy) = (i64::from(f.b.0 - f.a.0), i64::from(f.b.1 - f.a.1));
        ux * vy - uy * vx
    };
    let all = m.edges();
    let boxes: Vec<Rect> = all.iter().map(bbox_edge).collect();
    let idx = RegionIndex::build(&boxes);
    let mut out = Vec::new();
    for ring in m.rings() {
        let n = ring.len();
        for i in 0..n {
            let (p, e, q) = (&ring[(i + n - 1) % n], &ring[i], &ring[(i + 1) % n]);
            if cross(p, e) >= 0 || cross(e, q) >= 0 || elen(e) >= len || elen(p).min(elen(q)) >= side {
                continue;
            }
            // the metal behind: a parallel edge in projection, facing it through metal
            let oe = outward_edge(e);
            let behind = idx.within(&bbox_edge(e), w as i32 + 1, None).into_iter().map(|j| &all[j as usize]).filter_map(|f| {
                if f.axis() != e.axis() || !projecting_edges(e, f) {
                    return None;
                }
                let (re, rf) = (bbox_edge(e), bbox_edge(f));
                // only the offset across the edges counts
                let (dx, dy) = if e.axis() == Axis::Horizontal { (0, i64::from(rf.y0 - re.y0)) } else { (i64::from(rf.x0 - re.x0), 0) };
                let gap = dx.abs() + dy.abs();
                // f lies against e's outward normal (inside the metal), and faces back at e
                let of = outward_edge(f);
                (gap > 0 && gap < w && oe.0 * dx + oe.1 * dy < 0 && of.0 * dx + of.1 * dy > 0).then_some(gap)
            }).min();
            if let Some(g) = behind {
                out.push(Marker::Shape { rect: bbox_edge(e), value: g });
            }
        }
    }
    out
}

/// Joint space. A joint is a convex vertex whose two edges each carry a narrow portion reaching
/// it: the part of the edge with an inside edge facing it, side to side, no more than `w` away
/// (the portions of one edge merged), no longer than `len`; neither edge may be a line end (no
/// longer than `eol`, convex at both ends, both neighbours at least `adj` long). The edges of
/// joints are measured to each other corner to corner only (neither projects onto the other, each
/// faces the other's outside), Euclidean, closer than `d`; edges that meet are not measured. Two
/// joint vertices at one place (polygons touching at a point) are a result of 0.
fn joint_space(m: &Merged, w: i64, len: i64, eol: i64, adj: i64, d: i64) -> Vec<Marker> {
    let cross = |e: &Edge, f: &Edge| -> i64 {
        let (ux, uy) = (i64::from(e.b.0 - e.a.0), i64::from(e.b.1 - e.a.1));
        let (vx, vy) = (i64::from(f.b.0 - f.a.0), i64::from(f.b.1 - f.a.1));
        ux * vy - uy * vx
    };
    // the coordinate range of an edge along an axis
    let span = |e: &Edge, ax: Axis| if ax == Axis::Horizontal { (e.a.0.min(e.b.0), e.a.0.max(e.b.0)) } else { (e.a.1.min(e.b.1), e.a.1.max(e.b.1)) };
    let along = |p: (i32, i32), ax: Axis| if ax == Axis::Horizontal { p.0 } else { p.1 };
    let all = m.edges();
    let boxes: Vec<Rect> = all.iter().map(bbox_edge).collect();
    let idx = RegionIndex::build(&boxes);
    // the merged narrow portions of an edge, along its axis
    let narrow_parts = |e: &Edge| -> Vec<(i32, i32)> {
        let oe = outward_edge(e);
        let (lo, hi) = span(e, e.axis());
        let mut iv: Vec<(i32, i32)> = idx
            .within(&bbox_edge(e), w as i32 + 1, None)
            .into_iter()
            .map(|j| &all[j as usize])
            .filter_map(|f| {
                if f.axis() != e.axis() || !projecting_edges(e, f) {
                    return None;
                }
                let (re, rf) = (bbox_edge(e), bbox_edge(f));
                let (dx, dy) = if e.axis() == Axis::Horizontal { (0, i64::from(rf.y0 - re.y0)) } else { (i64::from(rf.x0 - re.x0), 0) };
                let gap = dx.abs() + dy.abs();
                let of = outward_edge(f);
                let inside = gap > 0 && gap <= w && oe.0 * dx + oe.1 * dy < 0 && of.0 * dx + of.1 * dy > 0;
                let (flo, fhi) = span(f, e.axis());
                inside.then_some((lo.max(flo), hi.min(fhi)))
            })
            .collect();
        iv.sort_unstable();
        let mut out: Vec<(i32, i32)> = Vec::new();
        for (a, b) in iv {
            match out.last_mut() {
                Some(l) if a <= l.1 => l.1 = l.1.max(b),
                _ => out.push((a, b)),
            }
        }
        out
    };
    // a narrow portion of an edge ends at coordinate `c` and is no longer than `len`
    let short_at = |parts: &[(i32, i32)], c: i32| parts.iter().any(|&(a, b)| (a == c || b == c) && i64::from(b - a) <= len);
    let mut joint_edges: Vec<Edge> = Vec::new();
    let mut seen: BTreeSet<(usize, usize)> = BTreeSet::new();
    // joint vertices: the point, the vertex (ring, index of the edge leaving it)
    let mut joints: Vec<((i32, i32), (usize, usize))> = Vec::new();
    // shapes touching at a point are separate rings (the tracer's minimum coherence); a ring
    // that meets itself at a point keeps each corner's own turn there
    for (r, ring) in m.rings().iter().enumerate() {
        let n = ring.len();
        if n < 4 {
            continue;
        }
        let is_end = |k: usize| {
            let (p, e, q) = (&ring[(k + n - 1) % n], &ring[k], &ring[(k + 1) % n]);
            e.len() <= eol && p.len() >= adj && q.len() >= adj && cross(p, e) > 0 && cross(e, q) > 0
        };
        let parts: Vec<Vec<(i32, i32)>> = ring.iter().map(narrow_parts).collect();
        for i in 0..n {
            let k = (i + 1) % n;
            let (e, q) = (&ring[i], &ring[k]);
            if cross(e, q) <= 0 || is_end(i) || is_end(k) {
                continue;
            }
            let v = e.b;
            if !short_at(&parts[i], along(v, e.axis())) || !short_at(&parts[k], along(v, q.axis())) {
                continue;
            }
            for (j, f) in [(i, e), (k, q)] {
                if seen.insert((r, j)) {
                    joint_edges.push(*f);
                }
            }
            joints.push((v, (r, k)));
        }
    }
    let mut out = Vec::new();
    let mut done: BTreeSet<((i32, i32), (i32, i32))> = BTreeSet::new();
    // outward offset of a point from an edge's line
    let off = |e: &Edge, p: (i32, i32)| {
        let (ox, oy) = outward_edge(e);
        ox * i64::from(p.0 - e.a.0) + oy * i64::from(p.1 - e.a.1)
    };
    let jb: Vec<Rect> = joint_edges.iter().map(bbox_edge).collect();
    let jidx = RegionIndex::build(&jb);
    for (i, e) in joint_edges.iter().enumerate() {
        for j in jidx.within(&jb[i], d as i32 + 1, None) {
            let f = &joint_edges[j as usize];
            if j as usize == i || off(e, f.a).max(off(e, f.b)) <= 0 || off(f, e.a).max(off(f, e.b)) <= 0 {
                continue;
            }
            let ((elo, ehi), (flo, fhi)) = (span(e, e.axis()), span(f, e.axis()));
            let ((elo2, ehi2), (flo2, fhi2)) = (span(e, f.axis()), span(f, f.axis()));
            if !(fhi <= elo || flo >= ehi) || !(ehi2 <= flo2 || elo2 >= fhi2) {
                continue;
            }
            let (p, q, d2) = [e.a, e.b]
                .iter()
                .flat_map(|&p| [f.a, f.b].map(move |q| (p, q, i64::from(p.0 - q.0).pow(2) + i64::from(p.1 - q.1).pow(2))))
                .min_by_key(|t| t.2)
                .expect("two endpoints each");
            if d2 == 0 || d2 >= d * d || !done.insert((p.min(q), p.max(q))) {
                continue;
            }
            out.push(Marker::Edges { a: seg(e), b: seg(f), value: (d2 as f64).sqrt() as i64 });
        }
    }
    // joint vertices touching at a point
    let mut at: BTreeMap<(i32, i32), BTreeSet<(usize, usize)>> = BTreeMap::new();
    for (p, vid) in joints {
        at.entry(p).or_default().insert(vid);
    }
    for (p, vids) in at {
        if vids.len() > 1 {
            out.push(Marker::Shape { rect: Rect { x0: p.0, y0: p.1, x1: p.0, y1: p.1 }, value: 0 });
        }
    }
    out
}

/// An edge (its index and itself) with its measured parts along its axis.
type EdgeParts = (usize, Edge, Vec<(i32, i32)>);

/// The edges of `from` facing `to` side to side, `lo`..`hi` away (inclusive) on their outside
/// (`out`) or inside, over a shared run of at least `run` with one of the given parts of the
/// edge: per edge, the measured parts (along its axis), merged.
fn facing_parts(from: &[EdgeParts], to: &[Edge], idx: &RegionIndex, (lo, hi): (i64, i64), run: i64, out: bool) -> Vec<EdgeParts> {
    let mut res = Vec::new();
    for (i, e, parts) in from {
        let oe = outward_edge(e);
        let mut iv: Vec<(i32, i32)> = Vec::new();
        for j in idx.within(&bbox_edge(e), hi as i32 + 1, None) {
            let f = &to[j as usize];
            if f.axis() != e.axis() || outward_edge(f) != (-oe.0, -oe.1) {
                continue;
            }
            let gap = offset_across(e, f) * if out { 1 } else { -1 };
            if gap <= 0 || gap < lo || gap > hi {
                continue;
            }
            let (flo, fhi) = axis_span(f);
            for &(plo, phi) in parts {
                let (a, b) = (plo.max(flo), phi.min(fhi));
                if b > a && i64::from(b - a) >= run {
                    iv.push((a, b));
                }
            }
        }
        if !iv.is_empty() {
            res.push((*i, *e, merge_spans(iv)));
        }
    }
    res
}

/// The range an edge covers along its own axis.
pub(crate) fn axis_span(e: &Edge) -> (i32, i32) {
    if e.axis() == Axis::Horizontal {
        (e.a.0.min(e.b.0), e.a.0.max(e.b.0))
    } else {
        (e.a.1.min(e.b.1), e.a.1.max(e.b.1))
    }
}

/// The offset from `e` to the parallel edge `f`, positive along `e`'s outward normal.
fn offset_across(e: &Edge, f: &Edge) -> i64 {
    let oe = outward_edge(e);
    if e.axis() == Axis::Horizontal {
        i64::from(f.a.1 - e.a.1) * oe.1
    } else {
        i64::from(f.a.0 - e.a.0) * oe.0
    }
}

/// Sorted spans with touching or overlapping ones joined.
fn merge_spans(mut iv: Vec<(i32, i32)>) -> Vec<(i32, i32)> {
    iv.sort_unstable();
    let mut m: Vec<(i32, i32)> = Vec::new();
    for (lo, hi) in iv {
        match m.last_mut() {
            Some(l) if lo <= l.1 => l.1 = l.1.max(hi),
            _ => m.push((lo, hi)),
        }
    }
    m
}

/// Sandwiched wires. (1) the parts of the edges of `a` facing `b` outside, no more than `s` away;
/// (2) of those, the parts facing another such part across `a` (inside, `w.0`..`w.1`), so both
/// sides of the wire face `b`; (3) of those, the parts facing `a` outside again, `d.0`..`d.1`
/// away. Every step side to side over a run of at least `run`, the measured parts merged per
/// edge. One result per part of (3) and edge it faces.
fn sandwiches(a: &Merged, b: &Merged, w: (i64, i64), s: i64, run: i64, d: (i64, i64)) -> Vec<Marker> {
    let ea = a.edges();
    let eb = b.edges();
    let ia = RegionIndex::build(&ea.iter().map(bbox_edge).collect::<Vec<_>>());
    let ib = RegionIndex::build(&eb.iter().map(bbox_edge).collect::<Vec<_>>());
    let whole: Vec<EdgeParts> = ea.iter().enumerate().map(|(i, e)| (i, *e, vec![axis_span(e)])).collect();
    let near_b = facing_parts(&whole, &eb, &ib, (1, s), run, true);
    let part_of: BTreeMap<usize, &Vec<(i32, i32)>> = near_b.iter().map(|(i, _, p)| (*i, p)).collect();
    // across the wire: a measured part against the measured parts of the facing edge
    let mut sides = Vec::new();
    for (i, e, parts) in &near_b {
        let mut iv = Vec::new();
        for j in ia.within(&bbox_edge(e), w.1 as i32 + 1, None) {
            let f = &ea[j as usize];
            let Some(fp) = part_of.get(&(j as usize)) else { continue };
            if f.axis() != e.axis() || outward_edge(f) != (-outward_edge(e).0, -outward_edge(e).1) {
                continue;
            }
            let gap = -offset_across(e, f);
            if gap <= 0 || gap < w.0 || gap > w.1 {
                continue;
            }
            for &(plo, phi) in parts {
                for &(qlo, qhi) in fp.iter() {
                    let (lo, hi) = (plo.max(qlo), phi.min(qhi));
                    if hi > lo && i64::from(hi - lo) >= run {
                        iv.push((lo, hi));
                    }
                }
            }
        }
        if !iv.is_empty() {
            sides.push((*i, *e, merge_spans(iv)));
        }
    }
    // the sides facing `a` again, outside
    let mut out = Vec::new();
    for (i, e, parts) in &sides {
        for j in ia.within(&bbox_edge(e), d.1 as i32 + 1, None) {
            let f = &ea[j as usize];
            if j as usize == *i || f.axis() != e.axis() || outward_edge(f) != (-outward_edge(e).0, -outward_edge(e).1) {
                continue;
            }
            let gap = offset_across(e, f);
            if gap <= 0 || gap < d.0 || gap > d.1 {
                continue;
            }
            let (flo, fhi) = axis_span(f);
            for &(plo, phi) in parts {
                let (lo, hi) = (plo.max(flo), phi.min(fhi));
                if hi > lo && i64::from(hi - lo) >= run {
                    let at = |c: i32, on: &Edge| if on.axis() == Axis::Horizontal { (c, on.a.1) } else { (on.a.0, c) };
                    let (p0, p1, q0, q1) = (at(lo, e), at(hi, e), at(lo, f), at(hi, f));
                    out.push(Marker::Edges { a: [p0.0, p0.1, p1.0, p1.1], b: [q0.0, q0.1, q1.0, q1.1], value: gap });
                }
            }
        }
    }
    out
}

/// Line ends facing the side of a narrow part while both their own sides face metal in a band.
fn end_sides(m: &Merged, d: i64, p: &EndSideParams) -> Vec<Marker> {
    let sides = narrow_sides(m, p);
    let all = m.edges();
    let is = RegionIndex::build(&sides.iter().map(bbox_edge).collect::<Vec<_>>());
    let ia = RegionIndex::build(&all.iter().map(bbox_edge).collect::<Vec<_>>());
    let mut out = Vec::new();
    for e in line_ends(m, p.eol_max, p.adj_min) {
        let Some((side, gap)) = near_side(&e, &sides, &is, d, p.ext) else { continue };
        if flank_places(&e, &all, &ia, p) > 1 {
            out.push(Marker::Edges { a: seg(&e), b: seg(&side), value: gap });
        }
    }
    out
}

/// The parts of the boundary that lie on a part of the region narrower than `narrow`, without the
/// edges that are line ends (`side_eol`, `side_adj`).
fn narrow_sides(m: &Merged, p: &EndSideParams) -> Vec<Edge> {
    // narrower than `narrow`: what an opening by one unit less does not keep
    let narrow = Merged::from_tiles(&boolean::boolean(&m.tiles, &wide_part(m, p.narrow - 1).tiles, Op::Not));
    let ends: BTreeSet<[i32; 4]> = line_ends(m, p.side_eol, p.side_adj).iter().map(seg).collect();
    let edges: Vec<Edge> = m.edges().into_iter().filter(|e| !ends.contains(&seg(e))).collect();
    let idx = RegionIndex::build(&edges.iter().map(bbox_edge).collect::<Vec<_>>());
    let mut out = Vec::new();
    for n in narrow.edges() {
        for j in idx.within(&bbox_edge(&n), 1, None) {
            let e = &edges[j as usize];
            if e.axis() != n.axis() || outward_edge(e) != outward_edge(&n) || offset_across(e, &n) != 0 {
                continue;
            }
            let ((elo, ehi), (nlo, nhi)) = (axis_span(e), axis_span(&n));
            let (lo, hi) = (elo.max(nlo), ehi.min(nhi));
            if lo < hi {
                out.push(part_of_edge(e, lo, hi));
            }
        }
    }
    out
}

/// The part of `e` between `lo` and `hi` along its axis, running the same way.
fn part_of_edge(e: &Edge, lo: i32, hi: i32) -> Edge {
    let (s, t) = if e.axis() == Axis::Horizontal { (e.a.0, e.b.0) } else { (e.a.1, e.b.1) };
    let (s, t) = if s < t { (lo, hi) } else { (hi, lo) };
    let at = |c: i32| if e.axis() == Axis::Horizontal { (c, e.a.1) } else { (e.a.0, c) };
    Edge { a: at(s), b: at(t) }
}

/// The distance from `e` out to the edge `f` facing it, and the part of `e` (clipped to it) that
/// sees `f`, both edges widened by `ext` at each end.
fn facing(e: &Edge, f: &Edge, ext: i64) -> Option<(i64, (i32, i32))> {
    let oe = outward_edge(e);
    if f.axis() != e.axis() || outward_edge(f) != (-oe.0, -oe.1) {
        return None;
    }
    let gap = offset_across(e, f);
    let ((elo, ehi), (flo, fhi)) = (axis_span(e), axis_span(f));
    let x = ext as i32;
    (gap > 0 && (elo - x).max(flo - x) < (ehi + x).min(fhi + x)).then(|| {
        let on = |c: i32| c.clamp(elo, ehi);
        (gap, (on(flo - x), on(fhi + x)))
    })
}

/// The nearest of `sides` facing the line end `e` closer than `d`.
fn near_side(e: &Edge, sides: &[Edge], idx: &RegionIndex, d: i64, ext: i64) -> Option<(Edge, i64)> {
    idx.within(&bbox_edge(e), (d + 2 * ext) as i32, None)
        .into_iter()
        .filter_map(|j| facing(e, &sides[j as usize], ext).map(|(g, _)| (sides[j as usize], g)))
        .filter(|(_, g)| *g < d)
        .min_by_key(|(f, g)| (*g, seg(f)))
}

/// In how many places the first `depth` of the two sides of the line end `e` face the region at
/// `lo` up to but not including `hi`: the measured parts, merged on each side.
fn flank_places(e: &Edge, all: &[Edge], idx: &RegionIndex, p: &EndSideParams) -> usize {
    let (ox, oy) = outward_edge(e);
    let (bx, by) = ((-ox * p.depth) as i32, (-oy * p.depth) as i32);
    // the metal is on the left of travel: the side before the end arrives at `a`, the one after leaves `b`
    let before = Edge { a: (e.a.0 + bx, e.a.1 + by), b: e.a };
    let after = Edge { a: e.b, b: (e.b.0 + bx, e.b.1 + by) };
    [before, after]
        .iter()
        .map(|s| {
            let parts = idx
                .within(&bbox_edge(s), (p.hi + 2 * p.ext) as i32, None)
                .into_iter()
                .filter_map(|j| facing(s, &all[j as usize], p.ext))
                .filter(|(g, _)| (p.lo..p.hi).contains(g))
                .map(|(_, part)| part)
                .collect();
            merge_spans(parts).len()
        })
        .sum()
}

fn small_holes(m: &Merged, a: i64) -> Vec<Marker> {
    let mut out = Vec::new();
    for r in m.rings() {
        let a2 = ring_area2(r);
        if a2 < 0 && -a2 < 2 * a {
            let xs = r.iter().map(|e| e.a.0);
            let ys = r.iter().map(|e| e.a.1);
            let rect = Rect { x0: xs.clone().min().unwrap_or(0), y0: ys.clone().min().unwrap_or(0), x1: xs.max().unwrap_or(0), y1: ys.max().unwrap_or(0) };
            out.push(Marker::Shape { rect, value: -a2 / 2 });
        }
    }
    out
}

/// Vertices whose two edges are both shorter than `d`.
fn short_vertices(m: &Merged, d: i64) -> Vec<Marker> {
    let mut out = Vec::new();
    for r in m.rings() {
        let n = r.len();
        for i in 0..n {
            let (p, q) = (&r[i], &r[(i + 1) % n]);
            if p.len() < d && q.len() < d {
                out.push(Marker::Edges { a: seg(p), b: seg(q), value: p.len().max(q.len()) });
            }
        }
    }
    out
}

/// Drawn polygon edges that are neither horizontal nor vertical.
fn off_axis(layers: &[Layer], polys: &BTreeMap<Layer, Vec<Vec<(i32, i32)>>>) -> Vec<Marker> {
    let mut out = Vec::new();
    for l in layers {
        for p in polys.get(l).map_or(&[][..], Vec::as_slice) {
            let n = p.len();
            for i in 0..n {
                let (a, b) = (p[i], p[(i + 1) % n]);
                if a.0 != b.0 && a.1 != b.1 {
                    let s = [a.0, a.1, b.0, b.1];
                    out.push(Marker::Edges { a: s, b: s, value: 0 });
                }
            }
        }
    }
    out
}

pub(crate) fn bbox_of(tiles: &[Rect]) -> Option<Rect> {
    tiles.iter().copied().reduce(|a, b| Rect { x0: a.x0.min(b.x0), y0: a.y0.min(b.y0), x1: a.x1.max(b.x1), y1: a.y1.max(b.y1) })
}

fn cell_bbox(cell: &crate::layout::gds::Cell) -> Option<Rect> {
    let pts: Vec<(i32, i32)> = cell.elements.iter().filter_map(|e| elem_poly(e).1).flatten().collect();
    let (x0, x1) = (pts.iter().map(|p| p.0).min()?, pts.iter().map(|p| p.0).max()?);
    let (y0, y1) = (pts.iter().map(|p| p.1).min()?, pts.iter().map(|p| p.1).max()?);
    Some(Rect { x0, y0, x1, y1 })
}

/// Window origins along one axis: `lo`, `lo + step`, … while the window fits, then one more
/// backed up to end at `hi` if the last did not; a single window when the span is shorter.
pub(crate) fn window_starts(lo: i32, hi: i32, window: i64, step: i64) -> Vec<(i32, i32)> {
    let span = i64::from(hi) - i64::from(lo);
    if span <= window {
        return vec![(lo, hi)];
    }
    let mut v = Vec::new();
    let mut x = i64::from(lo);
    while x + window <= i64::from(hi) {
        v.push((x as i32, (x + window) as i32));
        x += step;
    }
    if v.last().is_some_and(|l| l.1 < hi) {
        v.push(((i64::from(hi) - window) as i32, hi));
    }
    v
}

/// Area of a merged region inside window `w`.
fn area_in(m: &Merged, w: &Rect) -> i64 {
    m.idx
        .overlaps(w)
        .into_iter()
        .map(|i| {
            let t = m.tiles[i as usize];
            let dx = i64::from(t.x1.min(w.x1)) - i64::from(t.x0.max(w.x0));
            let dy = i64::from(t.y1.min(w.y1)) - i64::from(t.y0.max(w.y0));
            if dx > 0 && dy > 0 { dx * dy } else { 0 }
        })
        .sum()
}

#[allow(clippy::too_many_arguments)]
fn ratio_windows(num: &Merged, den: &Merged, exempt: Option<&Merged>, ext: Rect, window: i64, step: i64, min: Option<i64>, max: Option<i64>) -> (Vec<Marker>, usize, Option<(i64, i64)>) {
    let mut out = Vec::new();
    let mut measured = 0;
    let mut range: Option<(i64, i64)> = None;
    for (y0, y1) in window_starts(ext.y0, ext.y1, window, step) {
        for (x0, x1) in window_starts(ext.x0, ext.x1, window, step) {
            let w = Rect { x0, y0, x1, y1 };
            if exempt.is_some_and(|e| e.touches(&w)) {
                continue;
            }
            let d = area_in(den, &w);
            if d == 0 {
                continue;
            }
            measured += 1;
            // num/den < m/1e6, exact: num*1e6 < m*den (i128: areas reach 1e18 on a large die)
            let (n, d) = (i128::from(area_in(num, &w)) * 1_000_000, i128::from(d));
            let ppm = (n / d) as i64;
            range = Some(range.map_or((ppm, ppm), |(lo, hi)| (lo.min(ppm), hi.max(ppm))));
            if min.is_some_and(|m| n < i128::from(m) * d) || max.is_some_and(|m| n > i128::from(m) * d) {
                out.push(Marker::Window { rect: w, ppm });
            }
        }
    }
    (out, measured, range)
}

/// The results in the ASCII results-database layout: a header line (`top precision`), then per
/// checked rule its name, a count line (`current original 1`), one text line stating the rule,
/// and its results: `e <n> 2` with two `x1 y1 x2 y2` edge lines for a pair, `p <n> <k>` with k
/// vertex lines for a polygon (an odd cycle: the hull boxes, one polygon per member). Rules not
/// checked are not written: absent is not clean, and the JSON report lists them.
pub fn write_rdb(results: &[RuleResult], top: &str, precision: u32) -> String {
    let mut s = format!("{top} {precision}\n");
    for r in results.iter().filter(|r| r.checked) {
        let n = r.markers.len();
        s.push_str(&format!("{}\n{n} {n} 1\n{} {} {}\n", r.name, r.kind, r.name, r.limit));
        let mut k = 0;
        for m in &r.markers {
            match m {
                Marker::Edges { a, b, .. } => {
                    k += 1;
                    s.push_str(&format!("e {k} 2\n{} {} {} {}\n{} {} {} {}\n", a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]));
                }
                Marker::Window { rect: b, .. } | Marker::Shape { rect: b, .. } => {
                    k += 1;
                    s.push_str(&format!("p {k} 4\n{} {}\n{} {}\n{} {}\n{} {}\n", b.x0, b.y0, b.x1, b.y0, b.x1, b.y1, b.x0, b.y1));
                }
                Marker::Cycle { boxes } => {
                    k += 1;
                    let pts: Vec<(i32, i32)> = boxes.iter().flat_map(|b| [(b.x0, b.y0), (b.x1, b.y0), (b.x1, b.y1), (b.x0, b.y1)]).collect();
                    s.push_str(&format!("p {k} {}\n", pts.len()));
                    for (x, y) in pts {
                        s.push_str(&format!("{x} {y}\n"));
                    }
                }
            }
        }
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::gds::{Cell, Element};

    fn bx(l: i16, dt: i16, x0: i32, y0: i32, x1: i32, y1: i32) -> Element {
        Element::Boundary { layer: l, datatype: dt, pts: vec![(x0, y0), (x1, y0), (x1, y1), (x0, y1), (x0, y0)] }
    }

    fn lib(els: Vec<Element>) -> Library {
        Library { cells: vec![Cell { name: "t".into(), elements: els }], ..Library::default() }
    }

    fn run(rules: &str, els: Vec<Element>) -> Vec<(String, usize)> {
        let r = parse(rules).unwrap();
        check(&lib(els), None, &r).unwrap().into_iter().map(|x| (x.name, x.markers.len())).collect()
    }

    fn count(rules: &str, els: Vec<Element>) -> usize {
        run(rules, els)[0].1
    }

    /// Rule (`((A AND B) INSIDE (SIZE A BY -1 unit)) ENC A < d ABUT <90 SINGULAR INSIDE ALSO`: an
    /// overlap of the two colours lying wholly inside one is enclosed by it by at least `d`): an
    /// overlap that reaches A's edge, or crosses it, is not this rule's; one unit in from it is.
    #[test]
    fn stitchenc_measures_overlaps_wholly_inside_a() {
        let r = "stitchenc E 20/1 20/2 30";
        let a = || bx(20, 1, 0, 0, 1000, 200);
        let with_b = |y0: i32, y1: i32| count(r, vec![a(), bx(20, 2, 400, y0, 600, y1)]);
        assert_eq!(with_b(50, 150), 0, "enclosed by 50");
        assert_eq!(with_b(30, 170), 0, "exactly 30 both sides");
        assert_eq!(with_b(29, 150), 1, "29 below");
        assert_eq!(with_b(20, 190), 2, "20 below and 10 above");
        assert_eq!(with_b(1, 150), 1, "one unit in from A's edge: measured");
        assert_eq!(with_b(0, 150), 0, "reaching A's edge: not this rule's");
        assert_eq!(with_b(-50, 150), 0, "crossing A's edge");
        assert_eq!(count(r, vec![a()]), 0, "no B");
        assert_eq!(count(r, vec![a(), bx(20, 2, 100, 50, 200, 150), bx(20, 2, 400, 10, 600, 150)]), 1, "one good, one too close");
        // the sides: x enclosure counts too
        assert_eq!(count(r, vec![a(), bx(20, 2, 975, 50, 990, 150)]), 1, "10 from A's right edge");
        assert!(parse("stitchenc E 20/1+20/3 20/2 30").is_err(), "A is one layer");
    }

    /// Rule (`NOT RECTANGLE (A INTERACT L SINGULAR ALSO) == w BY == h`, and `INT (A INTERACT L
    /// SINGULAR ALSO) < d`: a fill size and width that apply only to fill touching another layer):
    /// with `interacting=L` a shape rule measures only the polygons that overlap L, share an edge
    /// with it, or meet it at a corner point; the others are not measured at all.
    #[test]
    fn interacting_measures_only_polygons_touching_the_layer() {
        let size = "size S 5/1 140 140 interacting=7/0";
        let wrong = bx(5, 1, 0, 0, 200, 140); // not 140 x 140
        assert_eq!(count(size, vec![wrong.clone()]), 0, "touching nothing: not measured");
        assert_eq!(count(size, vec![wrong.clone(), bx(7, 0, 200, 0, 400, 140)]), 1, "sharing an edge");
        assert_eq!(count(size, vec![wrong.clone(), bx(7, 0, 100, 50, 300, 90)]), 1, "overlapping");
        assert_eq!(count(size, vec![wrong.clone(), bx(7, 0, 200, 140, 300, 240)]), 1, "a corner point (SINGULAR ALSO)");
        assert_eq!(count(size, vec![wrong.clone(), bx(7, 0, 201, 0, 400, 140)]), 0, "one unit apart");
        assert_eq!(count(size, vec![bx(5, 1, 0, 0, 140, 140), bx(7, 0, 140, 0, 400, 140)]), 0, "touching, and the right size");
        // width: only the touching polygon's narrow part counts
        let width = "width W 5/1 140 interacting=7/0";
        let narrow_a = bx(5, 1, 0, 0, 1000, 100);
        let narrow_b = bx(5, 1, 0, 500, 1000, 600);
        assert_eq!(count(width, vec![narrow_a.clone(), narrow_b.clone(), bx(7, 0, 1000, 0, 1200, 100)]), 1, "one of two narrow wires touches L");
        assert!(parse("space S 5/1 100 interacting=7/0").is_err(), "interacting is for the shape kinds");
        // a union: touching either layer of it counts
        let either = "size S 5/1 140 140 interacting=7/0+8/0";
        assert_eq!(count(either, vec![wrong.clone(), bx(8, 0, 200, 0, 400, 140)]), 1, "the second layer of the union");
        assert_eq!(count(either, vec![wrong.clone(), bx(9, 0, 200, 0, 400, 140)]), 0, "a layer not in it");
    }

    /// Rule (`A ENC B < d ABUT <90 SINGULAR`, a fill layer's minimum distance within an outline):
    /// A at least d inside B. Exactly d is clean, one unit less is not; A on B's edge, across it or
    /// outside B is a result (value 0); the union of the two masks is what is enclosed; a corner of
    /// A near an inside corner of B is measured corner to corner (Euclidean).
    #[test]
    fn within_is_enclosure_by_the_boundary_layer() {
        let r = "within R.IN 5/1+5/2 9/0 200";
        let values = |b: Vec<Element>, a: Vec<Element>| -> Vec<i64> {
            let v: Vec<Element> = b.into_iter().chain(a).collect();
            let res = check(&lib(v), None, &parse(r).unwrap()).unwrap();
            res[0].markers.iter().map(|m| match m { Marker::Edges { value, .. } => *value, _ => -1 }).collect()
        };
        let square = || vec![bx(9, 0, 0, 0, 2000, 2000)];
        assert_eq!(values(square(), vec![bx(5, 1, 200, 200, 1800, 1800)]), Vec::<i64>::new(), "exactly 200 inside");
        assert_eq!(values(square(), vec![bx(5, 1, 199, 200, 1800, 1800)]), vec![199], "199 from the left edge");
        assert_eq!(values(square(), vec![bx(5, 2, 200, 200, 1800, 1801)]), vec![199], "the other mask counts");
        assert_eq!(values(square(), vec![bx(5, 1, 0, 500, 300, 800)]), vec![0], "on the edge (abutting)");
        assert_eq!(values(square(), vec![bx(5, 1, -100, 500, 300, 800)]), vec![0], "across the edge");
        assert_eq!(values(square(), vec![bx(5, 1, 3000, 500, 3300, 800)]), vec![0], "outside B");
        assert_eq!(values(square(), vec![bx(5, 1, 500, 500, 900, 900), bx(5, 2, 900, 500, 1300, 900)]), Vec::<i64>::new(), "two masks abutting: one shape");
        // B an L: its outside has a convex corner at (1000, 1000), the notch
        let ell = || vec![bx(9, 0, 0, 0, 2000, 1000), bx(9, 0, 0, 1000, 1000, 2000)];
        let at = |x: i32, y: i32| values(ell(), vec![bx(5, 1, x, y, x + 100, y + 100)]);
        assert_eq!(at(1200, 1200), vec![0], "in the notch: outside B");
        assert_eq!(at(1150, 750), vec![150], "below the notch, side to side");
        assert_eq!(at(800, 800), vec![141], "corner to corner, (100, 100) from the notch corner");
        assert_eq!(at(700, 700), Vec::<i64>::new(), "corner to corner, 283");
        // SINGULAR: inside B, A's corner on the notch corner, a point and nothing more
        assert_eq!(at(900, 900), vec![0], "a corner point on B's boundary");
        assert_eq!(values(vec![], vec![bx(5, 1, 0, 0, 100, 100)]), vec![0], "no B at all: A is outside it");
        assert_eq!(values(square(), vec![]), Vec::<i64>::new(), "no A: nothing to enclose");
        assert!(parse("within R 5/1 9/0").is_err(), "within needs a distance");
    }

    /// Rule (maxwidth, `WITH WIDTH > w`): the part wider than w, one result per polygon of it, as
    /// an opening by a w square: a strip exactly w wide is clean, one unit wider is not; a narrow arm
    /// is not in the part; two shapes side by side make one wide polygon; the union counts.
    #[test]
    fn maxwidth_is_the_part_wider_than_w() {
        let r = "maxwidth W 1/1 410";
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 3000, 410)]), 0, "410 wide");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 3000, 411)]), 1, "411 wide");
        let shapes = |els: Vec<Element>| -> Vec<(Rect, i64)> {
            let rs = check(&lib(els), None, &parse(r).unwrap()).unwrap();
            rs[0].markers.iter().map(|m| match m {
                Marker::Shape { rect, value } => (*rect, *value),
                _ => panic!("a shape"),
            }).collect()
        };
        // a 900 block with a 130-wide arm: only the block is in the part
        assert_eq!(shapes(vec![bx(1, 1, 0, 0, 900, 900), bx(1, 1, 900, 0, 2700, 130)]), vec![(Rect { x0: 0, y0: 0, x1: 900, y1: 900 }, 810_000)]);
        // two 230-wide strips abutting make one 460-wide polygon; apart, none
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 3000, 230), bx(1, 1, 0, 230, 3000, 460)]), 1);
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 3000, 230), bx(1, 1, 0, 231, 3000, 461)]), 0);
        // the union of two layers, and two separate wide polygons are two results
        assert_eq!(count("maxwidth W 1/1 1/2 410", vec![bx(1, 1, 0, 0, 3000, 230), bx(1, 2, 0, 230, 3000, 460)]), 1);
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 900, 900), bx(1, 1, 5000, 0, 5900, 900)]), 2);
    }

    /// The outline is traced on first use only, and is then what tracing the merged tiles gives: outer edges and the
    /// edges of a hole, the same on every call. A layer that is only read as tiles never traces.
    #[test]
    fn rings_are_traced_when_first_asked_for() {
        let r = |x0, y0, x1, y1| Rect { x0, y0, x1, y1 };
        let ring = [r(0, 0, 30, 10), r(0, 20, 30, 30), r(0, 10, 10, 20), r(20, 10, 30, 20)];
        let m = Merged::from_tiles(&ring);
        assert!(m.touches(&r(5, 5, 6, 6)) && m.rings.get().is_none(), "reading tiles must not trace");
        let want: Vec<Vec<Edge>> = trace_contours(&m.tiles).iter().map(|c| ring_edges(c)).collect();
        assert_eq!(want.len(), 2, "an outline and a hole");
        assert_eq!(m.rings(), &want[..]);
        assert_eq!(m.edges(), want.concat());
        assert_eq!(m.rings(), &want[..]);
    }

    /// Rule (width): interior width below d, side to side, over the merged shapes: two shapes
    /// side by side make one wide polygon; at d it is clean; the union of two layers counts.
    #[test]
    fn width_is_interior_width_of_the_merged_shape() {
        let r = "width W 1/1 36";
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 35)]), 1, "35 wide");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 36)]), 0, "36 wide");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 20), bx(1, 1, 0, 20, 100, 40)]), 0, "two halves merge");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 20), bx(1, 2, 0, 20, 100, 40)]), 1, "the other mask's half does not widen it");
        assert_eq!(count("width W 1/1 1/2 36", vec![bx(1, 1, 0, 0, 100, 20), bx(1, 2, 0, 20, 100, 40)]), 0, "union");
        // the gap between two shapes is not interior
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 40), bx(1, 1, 0, 50, 100, 90)]), 0);
        // two stacked shapes, 30 and 40 wide, 10 apart: each is narrow, and the far edges (80
        // apart, across the gap) are not a width
        assert_eq!(count("width W 1/1 100", vec![bx(1, 1, 0, 0, 100, 30), bx(1, 1, 0, 40, 100, 80)]), 2);
        // a narrow neck in a wide shape
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 100), bx(1, 1, 100, 40, 200, 60), bx(1, 1, 200, 0, 300, 100)]), 1);
    }

    /// Rule (INT, Euclidean): the neck of two blocks overlapping by a corner is a width, side to side or not; the corners of
    /// two legs across a notch are none, nor are those of a shape wide everywhere.
    #[test]
    fn a_neck_from_corner_to_corner_is_a_width() {
        let m = |v: &[(i32, i32, i32, i32)]| Merged::from_tiles(&v.iter().map(|r| Rect { x0: r.0, y0: r.1, x1: r.2, y1: r.3 }).collect::<Vec<_>>());
        // overlapping by 30 x 40: 50 across
        let z = m(&[(0, 0, 100, 100), (70, 60, 170, 160)]);
        assert!(narrow(&z, 60).is_empty());
        assert_eq!(corner_widths(&z, 51, false).len(), 1);
        assert_eq!((corner_widths(&z, 50, false).len(), corner_widths(&z, 50, true).len()), (0, 1), "at 50");
        // side by side, sharing 20 of one side
        let s = m(&[(0, 0, 100, 100), (100, 80, 200, 180)]);
        assert_eq!((corner_widths(&s, 21, false).len(), corner_widths(&s, 20, false).len()), (1, 0));
        // legs 100 wide with a notch 30 between them, and a plain square
        let u = m(&[(0, 0, 100, 200), (130, 0, 230, 180), (0, 0, 230, 100)]);
        assert!(corner_widths(&u, 90, false).is_empty(), "{:?}", corner_widths(&u, 90, false));
        assert!(corner_widths(&m(&[(0, 0, 100, 100)]), 99, false).is_empty());
        // two shapes that meet at a point only are no width
        assert!(corner_widths(&m(&[(0, 0, 100, 100), (100, 100, 200, 200)]), 90, false).is_empty());
    }

    /// Rule (area): polygon area below a, on the merged shapes; shape=rect / notrect keep only
    /// rectangles / only other polygons.
    #[test]
    fn area_is_per_merged_polygon() {
        assert_eq!(count("area A 1/1 1000", vec![bx(1, 1, 0, 0, 33, 30)]), 1, "990");
        assert_eq!(count("area A 1/1 1000", vec![bx(1, 1, 0, 0, 50, 20)]), 0, "1000");
        assert_eq!(count("area A 1/1 1000", vec![bx(1, 1, 0, 0, 20, 20), bx(1, 1, 20, 0, 40, 30)]), 0, "1000 as one L");
        let l = vec![bx(1, 1, 0, 0, 20, 20), bx(1, 1, 20, 0, 40, 25)];
        assert_eq!(count("area A 1/1 1000 shape=notrect", l.clone()), 1, "900, an L");
        assert_eq!(count("area A 1/1 1000 shape=rect", l), 0, "an L is not a rectangle");
        assert_eq!(count("area A 1/1 1000 shape=rect", vec![bx(1, 1, 0, 0, 30, 30)]), 1);
        assert!(parse("area A 1/1 10 shape=round").is_err());
    }

    /// Rule (hole): an enclosed hole of area below a; the ring around it is not a hole.
    #[test]
    fn hole_is_an_enclosed_gap() {
        let ring = |w: i32| vec![bx(1, 1, 0, 0, 100, 20), bx(1, 1, 0, 20 + w, 100, 40 + w), bx(1, 1, 0, 0, 20, 40 + w), bx(1, 1, 80, 0, 100, 40 + w)];
        // inner hole 60 x w
        assert_eq!(count("hole H 1/1 1000", ring(16)), 1, "960");
        assert_eq!(count("hole H 1/1 1000", ring(17)), 0, "1020");
        assert_eq!(count("hole H 1/1 1000", vec![bx(1, 1, 0, 0, 10, 10)]), 0, "no hole");
    }

    /// Rule (shortvertex): a vertex whose two edges are both shorter than d; a wire end (one
    /// short edge between two long ones) is clean.
    #[test]
    fn short_vertex_needs_two_short_edges() {
        let r = "shortvertex V 1/1 90";
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 1000, 30)]), 0, "wire end");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 89, 89)]), 4, "small square: every corner");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 90, 89)]), 0, "90 is not short");
        // a jog: a 30-long step between two long wires makes two short-short vertices? no: each
        // step vertex has one long edge
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 500, 30), bx(1, 1, 470, 0, 1000, 60)]), 0);
    }

    /// Rule (neighbors, `WITH NEIGHBOR A [B] op n SPACE < d CENTERS`): centre to centre, Euclidean,
    /// strictly closer than d; without B the polygon itself is not its own neighbour; centres are
    /// bounding-box middles (half units kept exact).
    #[test]
    fn neighbors_count_centres_closer_than_d() {
        let v = |x: i32, y: i32| bx(1, 1, x, y, x + 20, y + 20);
        let w = |x: i32, y: i32| bx(1, 2, x, y, x + 20, y + 20);
        let n = |r: &str, s: Vec<_>| count(&format!("neighbors N {r}"), s);
        assert_eq!(n("1/1 ge 1 100", vec![v(0, 0), v(100, 0)]), 0, "exactly d apart is not closer");
        assert_eq!(n("1/1 ge 1 100", vec![v(0, 0), v(99, 0)]), 2, "one unit closer: both have one");
        assert_eq!(n("1/1 ge 1 100", vec![v(0, 0), v(70, 70)]), 2, "diagonal 98.99 < 100");
        assert_eq!(n("1/1 ge 1 100", vec![v(0, 0), v(60, 80)]), 0, "diagonal exactly 100 (60, 80) is not closer");
        assert_eq!(n("1/1 ge 1 100", vec![v(0, 0), v(71, 71)]), 0, "diagonal 100.4");
        assert_eq!(n("1/1 gt 1 100", vec![v(0, 0), v(50, 0), v(100, 0)]), 1, "only the middle one has two");
        assert_eq!(n("1/1 eq 0 100", vec![v(0, 0), v(500, 0)]), 2, "a lone polygon has none (not itself)");
        assert_eq!(n("1/1 1/2 ge 1 100", vec![v(0, 0), v(50, 0), w(500, 0)]), 0, "B only: A's own neighbours do not count");
        assert_eq!(n("1/1 1/2 ge 1 100", vec![v(0, 0), w(50, 0)]), 1, "one A near B");
        // a half-unit centre: a 21-wide shape centred at 10.5; 99.5 from a centre at 110 is closer
        assert_eq!(n("1/1 1/2 ge 1 100", vec![bx(1, 1, 0, 0, 21, 20), w(100, 0)]), 1, "half-unit centre kept");
        assert!(parse("neighbors N 1/1 ge 1").is_err(), "needs d");
        assert!(parse("neighbors N 1/1 at 1 100").is_err(), "unknown op");
    }

    /// Rule (expr): a layer expression read left to right, each polygon of the result one result.
    /// AND/OR/NOT are area operations; INSIDE keeps wholly-covered polygons (a shared edge is
    /// inside), OUTSIDE those with no common area (a shared edge or corner is outside), INTERACT those
    /// meeting by area, edge or corner point, NOTINTERACT the rest. A 1-unit gap does not interact.
    #[test]
    fn expr_reads_left_to_right_by_polygon() {
        let a = |x0, y0, x1, y1| bx(1, 1, x0, y0, x1, y1);
        let b = |x0, y0, x1, y1| bx(1, 2, x0, y0, x1, y1);
        let c = |x0, y0, x1, y1| bx(1, 3, x0, y0, x1, y1);
        let n = |r: &str, s: Vec<_>| count(&format!("expr N {r}"), s);
        // and / not: the overlap, and what is left of A (an L-shape, one polygon)
        assert_eq!(n("1/1 and 1/2", vec![a(0, 0, 100, 100), b(50, 50, 150, 150)]), 1, "overlap");
        assert_eq!(n("1/1 and 1/2", vec![a(0, 0, 100, 100), b(100, 0, 200, 100)]), 0, "a shared edge has no area");
        assert_eq!(n("1/1 not 1/2", vec![a(0, 0, 100, 100), b(0, 0, 100, 100)]), 0, "all covered");
        assert_eq!(n("1/1 not 1/2", vec![a(0, 0, 100, 100), b(50, 50, 150, 150)]), 1, "the rest, one polygon");
        // inside: wholly covered, a shared edge allowed; one unit out is not inside
        assert_eq!(n("1/1 inside 1/2", vec![a(0, 0, 100, 100), b(0, 0, 100, 100)]), 1, "coincident edges are inside");
        assert_eq!(n("1/1 inside 1/2", vec![a(0, 0, 101, 100), b(0, 0, 100, 100)]), 0, "one unit out");
        // outside: no common area; a shared edge or corner is still outside
        assert_eq!(n("1/1 outside 1/2", vec![a(0, 0, 100, 100), b(100, 0, 200, 100)]), 1, "a shared edge is outside");
        assert_eq!(n("1/1 outside 1/2", vec![a(0, 0, 100, 100), b(99, 0, 200, 100)]), 0, "one unit of overlap");
        // interact: area, edge or corner point; a 1-unit gap does not
        assert_eq!(n("1/1 interact 1/2", vec![a(0, 0, 100, 100), b(100, 100, 200, 200)]), 1, "a corner point");
        assert_eq!(n("1/1 interact 1/2", vec![a(0, 0, 100, 100), b(101, 0, 200, 100)]), 0, "a 1-unit gap");
        assert_eq!(n("1/1 notinteract 1/2", vec![a(0, 0, 100, 100), b(101, 0, 200, 100), a(300, 0, 400, 100), b(400, 0, 500, 100)]), 1, "only the far one");
        // whole polygons: an A polygon that interacts keeps all of itself
        assert_eq!(n("1/1 interact 1/2", vec![a(0, 0, 1000, 100), b(990, 0, 1100, 100), a(0, 500, 100, 600)]), 1, "one of two");
        // chained, left to right, with a union operand
        assert_eq!(n("1/1 not 1/2 interact 1/3", vec![a(0, 0, 100, 100), b(0, 0, 50, 100), c(100, 0, 150, 100)]), 1, "the right half touches C");
        assert_eq!(n("1/1 not 1/2+1/3 interact 1/3", vec![a(0, 0, 100, 100), b(0, 0, 50, 100), c(60, 0, 150, 100)]), 1, "the sliver 50..60 touches C");
        // order matters: A interact C keeps all of A (it touches C at x = 100), then NOT B leaves the left
        // half; read right to left (A NOT B, then interact C) nothing would be left
        assert_eq!(n("1/1 interact 1/3 not 1/2", vec![a(0, 0, 100, 100), b(50, 0, 100, 100), c(100, 0, 150, 100)]), 1, "left to right");
        assert!(parse("expr N 1/1 and").is_err(), "an operator needs an operand");
        assert!(parse("expr N 1/1 xor 1/2").is_err(), "unknown operator");
    }

    /// Rule (beyond, `A NOT (SIZE B BY d)`): the part of A farther than d from B is one result per
    /// polygon; A reaching exactly d from B is clean, one unit more is a result; corners grow square
    /// (a point diagonal to B within d on both axes is near); no B: all of A.
    #[test]
    fn beyond_flags_what_lies_farther_than_d() {
        let r = "beyond N 1/2 1/1+1/3 400";
        let b = bx(1, 1, 0, 0, 100, 100);
        assert_eq!(count(r, vec![b.clone(), bx(1, 2, 100, 0, 500, 100)]), 0, "reaches exactly d");
        assert_eq!(count(r, vec![b.clone(), bx(1, 2, 100, 0, 501, 100)]), 1, "one unit beyond");
        assert_eq!(count(r, vec![b.clone(), bx(1, 2, 450, 450, 500, 500)]), 0, "diagonal, within d on both axes");
        assert_eq!(count(r, vec![b.clone(), bx(1, 2, 2000, 0, 2100, 100), bx(1, 2, 0, 2000, 100, 2100)]), 2, "two far polygons");
        assert_eq!(count(r, vec![bx(1, 3, 0, 0, 100, 100), bx(1, 2, 100, 0, 501, 100)]), 1, "B is the union");
        assert_eq!(count(r, vec![bx(1, 2, 0, 0, 10, 10)]), 1, "no B: all of A");
        assert!(parse("beyond N 1/2 400").is_err(), "needs A, B and d");
    }

    /// Rule (forbid): every polygon of the layer is one result, touching shapes merged into one;
    /// another layer is not looked at; the kind takes no value.
    #[test]
    fn forbid_flags_every_polygon() {
        let r = "forbid F 1/1";
        assert_eq!(count(r, vec![]), 0, "nothing drawn");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 10, 10)]), 1);
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 10, 10), bx(1, 1, 10, 0, 20, 10), bx(1, 1, 50, 50, 60, 60)]), 2, "abutting shapes are one polygon");
        assert_eq!(count(r, vec![bx(1, 2, 0, 0, 10, 10)]), 0, "another layer");
        assert!(parse("forbid F").is_err(), "needs a layer");
    }

    /// Rule (orthogonal): a drawn edge that is neither horizontal nor vertical.
    #[test]
    fn orthogonal_flags_a_diagonal_edge() {
        let tri = Element::Boundary { layer: 1, datatype: 1, pts: vec![(0, 0), (100, 0), (0, 100), (0, 0)] };
        assert_eq!(count("orthogonal O 1/1", vec![tri]), 1);
        assert_eq!(count("orthogonal O 1/1", vec![bx(1, 1, 0, 0, 10, 10)]), 0);
        assert!(parse("orthogonal O").is_err(), "needs a layer");
        assert!(parse("width W 1/1").is_err(), "needs a value");
    }

    /// Rule (space): two shapes of one mask closer than d, side to side or corner to corner, are
    /// one result; at d they are clean; a notch counts; another mask does not.
    #[test]
    fn space_is_external_spacing_on_one_mask() {
        let r = "space S 1/1 60";
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 1, 0, 89, 100, 119)]), 1, "59 apart");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 1, 0, 90, 100, 120)]), 0, "60 apart");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 0, 50, 100, 80)]), 0, "other mask");
        // corner to corner: 40 and 40 apart diagonally, 56.6 < 60
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 1, 140, 70, 240, 100)]), 1);
        // a U: the notch between its arms is 50 wide
        let u = vec![bx(1, 1, 0, 0, 200, 30), bx(1, 1, 0, 0, 30, 200), bx(1, 1, 80, 0, 110, 200)];
        assert_eq!(count(r, u), 1);
    }

    /// Rule (space2): an edge of one mask facing an edge of the other closer than d; shapes of
    /// the two masks that touch or overlap (a stitch) are not a spacing case.
    #[test]
    fn space2_is_spacing_between_the_masks() {
        let r = "space2 X 1/1 1/2 45";
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 0, 74, 100, 104)]), 1, "44 apart");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 0, 75, 100, 105)]), 0, "45 apart");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 80, 0, 200, 30)]), 0, "overlap: a stitch");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 1, 0, 74, 100, 104)]), 0, "same mask: not this rule");
        // across metal: A is 10 from the first B shape and 31 from the second, behind it; what lies between hides nothing
        let between = vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 0, 40, 100, 60), bx(1, 2, 0, 61, 100, 90)];
        assert_eq!(count(r, between), 2);
    }

    /// Rule (space, widespace with a run): a pair is measured whatever lies between, however many shapes that is. A shape between may
    /// itself face the wide one for too short a run to count: the pair behind it is then the only result. The two bends of a
    /// jog, joined through solid, are no spacing.
    #[test]
    fn a_shape_between_hides_no_pair() {
        let bars = |n: i32| -> Vec<Element> { (0..n).map(|i| bx(1, 1, 50 * i, 0, 50 * i + 20, 400)).collect() };
        assert_eq!(count("space S 1/1 200", bars(5)), 10, "gaps of 30, 80, 130 and 180");
        assert_eq!(count("space S 1/1 100", bars(5)), 7, "gaps of 30 and 80");
        // two wide shapes 40 apart over a run of 300, a small one in the middle of the gap
        let wide = vec![bx(1, 1, 0, 0, 200, 300), bx(1, 1, 240, 0, 440, 300), bx(1, 1, 215, 140, 225, 160)];
        assert_eq!(count("widespace W 1/1 100 50 run=100", wide.clone()), 1, "the small shape does not hide it");
        assert_eq!(count("widespace W 1/1 100 50 run=300", wide), 0, "the run must be longer");
        // another layer's shape at the corner of a pair lies between, and does not hide it (30 and 40 apart: 50)
        let over = vec![bx(1, 1, 0, 0, 100, 100), bx(1, 2, 130, 140, 230, 240), bx(1, 1, 110, 135, 130, 160)];
        assert_eq!(count("space2 S 1/1 1/2 51", over.clone()), count("space2 S 1/1 1/2 49", over) + 1);
        // from a corner through its own shape, out of it and over a gap: measured (20 and 40 apart, and not 44)
        let out = vec![bx(1, 1, 0, 0, 100, 100), bx(1, 1, 100, 60, 105, 100), bx(1, 2, 120, 100, 220, 200)];
        assert!(count("space2 S 1/1 1/2 45", out) > 0);
        // a jog 20 up through a stem 10 wide, or 2 wide
        for stem in [10, 2] {
            let z = vec![bx(1, 1, 0, -30, 100 + stem, 0), bx(1, 1, 100, -30, 100 + stem, 50), bx(1, 1, 100, 20, 200, 50)];
            assert_eq!(count("space S 1/1 45", z), 0, "stem {stem}");
        }
    }

    /// Rule (space2): a spacing between two layers is measured across space, so only from the parts of an
    /// edge the other layer leaves open. In a stitch the end of one colour lies inside the other: it faces
    /// metal, and the next bend of that metal is no neighbour of it.
    #[test]
    fn the_buried_end_of_a_stitch_is_no_spacing_edge() {
        let r = "space2 X 1/1 1/2 32";
        // B's end (x 60) lies inside A's foot, level with the bend where A's riser starts at x 66
        let foot = || vec![bx(1, 1, 0, 0, 98, 32), bx(1, 1, 66, 32, 98, 149)];
        let mut buried = foot();
        buried.push(bx(1, 2, -140, 0, 60, 32));
        assert_eq!(count(r, buried), 0, "the end is inside A");
        // the same B one unit taller: its end now shows 1 above the foot, 6 from the riser
        let mut shows = foot();
        shows.push(bx(1, 2, -140, 0, 60, 33));
        assert_eq!(count(r, shows), 1, "the open part of the end faces the riser");
        // the open part is measured from where the cover ends, not from the whole edge's nearest point: the
        // end stands 1 below the foot only, so the riser (above it) is 34 or more away
        let mut below = foot();
        below.push(bx(1, 2, -140, -1, 60, 32));
        assert_eq!(count(r, below), 0, "only the part below the foot is open");
    }

    /// Rule (the deck's SINGULAR, measured on the reference tool per public translator notes): two shapes
    /// meeting at one corner point are a spacing result (value 0), on one mask and between the masks. A
    /// shared edge is not (one polygon for `space`; an abutment, a stitch, for `space2`), nor an L's own
    /// inner corner.
    #[test]
    fn a_corner_point_touch_is_a_spacing_result() {
        let one = "space S 1/1 45";
        assert_eq!(count(one, vec![bx(1, 1, 0, 0, 100, 100), bx(1, 1, 100, 100, 200, 200)]), 1, "corner touch, one mask");
        assert_eq!(count(one, vec![bx(1, 1, 0, 0, 100, 100), bx(1, 1, 100, 0, 200, 100)]), 0, "shared edge: one polygon");
        assert_eq!(count(one, vec![bx(1, 1, 0, 0, 100, 200), bx(1, 1, 100, 100, 200, 200)]), 0, "an L");
        let two = "space2 X 1/1 1/2 45";
        assert_eq!(count(two, vec![bx(1, 1, 0, 0, 1000, 200), bx(1, 2, 1000, 200, 1100, 300)]), 1, "corner touch, two masks");
        assert_eq!(count(two, vec![bx(1, 1, 0, 0, 1000, 200), bx(1, 2, 1000, 100, 1100, 300)]), 0, "abutment: a stitch");
    }

    /// Rule (eol): a line end (short edge, two convex corners, long neighbours) looks `d`
    /// outward through a window widened by `ext`; a shape in the open window is a result. A
    /// side edge is not a line end; `lenlt` keeps only short ends.
    #[test]
    fn a_line_end_sees_its_window() {
        let wire = bx(1, 1, 0, 0, 30, 300); // ends at y=0 and y=300, 30 wide
        let r = "eol E 1/1 90 eolmax=40 adjmin=25 ext=12";
        assert_eq!(count(r, vec![wire.clone(), bx(1, 1, -200, 389, 200, 420)]), 1, "89 above the top end");
        assert_eq!(count(r, vec![wire.clone(), bx(1, 1, -200, 390, 200, 420)]), 0, "90 above");
        // beside the window: 13 left of the end's widened span (x < -12) is out, 11 is in
        assert_eq!(count(r, vec![wire.clone(), bx(1, 1, -100, 320, -13, 340)]), 0);
        assert_eq!(count(r, vec![wire.clone(), bx(1, 1, -100, 320, -11, 340)]), 1);
        assert_eq!(count(r, vec![wire.clone(), bx(1, 1, -100, 320, -12, 340)]), 0, "touching the window's side");
        // a stub whose neighbours are shorter than adjmin has no line end
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 30, 10), bx(1, 1, -200, 69, 200, 100)]), 0);
        // the bottom of a notch is short but its corners are concave: not a line end
        let u = vec![bx(1, 1, 0, 0, 110, 30), bx(1, 1, 0, 0, 30, 300), bx(1, 1, 80, 0, 110, 300)];
        assert_eq!(count("eol E 1/1 90 eolmax=60 adjmin=25 ext=12", u), 0);
        // the long sides are not line ends: a shape 50 to the side is not seen
        assert_eq!(count(r, vec![wire.clone(), bx(1, 1, 80, 100, 110, 200)]), 0);
        // only ends shorter than 30: this one is 30
        assert_eq!(count("eol E 1/1 90 eolmax=40 adjmin=25 ext=12 lenlt=30", vec![wire.clone(), bx(1, 1, -200, 389, 200, 420)]), 0);
        // to another layer
        assert_eq!(count("eol E 1/1 90 eolmax=40 ext=12 to=1/2", vec![wire.clone(), bx(1, 2, -200, 389, 200, 420)]), 1);
        assert_eq!(count("eol E 1/1 90 eolmax=40 ext=12 to=1/2", vec![wire.clone(), bx(1, 1, -200, 389, 200, 420)]), 0);
        // the other mask covering the end is the masks meeting, not a spacing
        assert_eq!(count("eol E 1/1 90 eolmax=40 ext=12 to=1/2", vec![wire, bx(1, 2, 0, 200, 30, 301)]), 0);
    }

    /// Rule (eol, toeol): two line ends facing each other closer than d; a line end facing a
    /// side is not this rule.
    #[test]
    fn line_end_to_line_end() {
        let r = "eol T 1/1 95 eolmax=40 adjmin=25 ext=24 toeol";
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 30, 300), bx(1, 1, 0, 394, 30, 600)]), 1, "94 tip to tip");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 30, 300), bx(1, 1, 0, 395, 30, 600)]), 0, "95");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 30, 300), bx(1, 1, -300, 340, 300, 400)]), 0, "a side, not an end");
        // a short wire above: its bottom end faces the tip (30), its top end faces away (60)
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 30, 300), bx(1, 1, 0, 330, 30, 360)]), 1);
        // toeol=L2: an end of L facing an end of L2; ends of L alone, or of L2 alone, are not it
        let x = "eol T 1/1 95 eolmax=40 adjmin=25 ext=24 toeol=1/2";
        assert_eq!(count(x, vec![bx(1, 1, 0, 0, 30, 300), bx(1, 2, 0, 394, 30, 600)]), 1, "94 tip to tip across masks");
        assert_eq!(count(x, vec![bx(1, 1, 0, 0, 30, 300), bx(1, 2, 0, 395, 30, 600)]), 0, "95");
        assert_eq!(count(x, vec![bx(1, 1, 0, 0, 30, 300), bx(1, 1, 0, 394, 30, 600)]), 0, "same mask");
        assert_eq!(count(x, vec![bx(1, 2, 0, 0, 30, 300), bx(1, 2, 0, 394, 30, 600)]), 0, "other mask only");
        assert_eq!(count(x, vec![bx(1, 1, 0, 0, 30, 300), bx(1, 2, -300, 340, 300, 400)]), 0, "a side of L2");
    }

    /// Rule (space and space2 on a union, `touch`): a union spacing counts pairs across its
    /// layers; with `touch`, A meeting B is a result, without it a stitch is not spacing.
    #[test]
    fn union_space_and_touching_prohibited() {
        let r = "space U 1/1+1/2 150";
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 260, 260), bx(1, 2, 409, 0, 669, 260)]), 1, "149 across the layers");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 260, 260), bx(1, 2, 410, 0, 670, 260)]), 0, "150");
        assert_eq!(count("space U 1/1 150", vec![bx(1, 1, 0, 0, 260, 260), bx(1, 2, 409, 0, 669, 260)]), 0, "one layer alone");
        let t = "space2 T 1/1+1/2 2/0+2/1 170 touch";
        assert_eq!(count(t, vec![bx(1, 2, 0, 0, 260, 260), bx(2, 1, 429, 0, 600, 260)]), 1, "169");
        assert_eq!(count(t, vec![bx(1, 2, 0, 0, 260, 260), bx(2, 1, 430, 0, 600, 260)]), 0, "170");
        assert_eq!(count(t, vec![bx(1, 1, 0, 0, 260, 260), bx(2, 0, 260, 0, 600, 260)]), 1, "touching");
        assert_eq!(count(t, vec![bx(1, 1, 0, 0, 260, 260), bx(2, 0, 100, 100, 200, 200)]), 1, "inside");
        let n = "space2 T 1/1+1/2 2/0+2/1 170";
        assert_eq!(count(n, vec![bx(1, 1, 0, 0, 260, 260), bx(2, 0, 260, 0, 600, 260)]), 0, "touching, no touch");
        assert!(parse("space2 T 1/1 2/0 170 touch").is_ok());
        assert!(parse("space T 1/1 170 touch").is_err());
    }

    /// Rule: the wide part of a region is the union of the wide parts of its connected pieces. On scattered
    /// rectangles, many of them touching or overlapping, the piecewise answer is the region that opening
    /// everything at once gives.
    #[test]
    fn the_wide_part_piece_by_piece_is_that_of_the_whole() {
        let mut seed = 7u32;
        let mut next = |n: i32| {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (seed >> 16) as i32 % n
        };
        let mut found = 0;
        for _ in 0..80 {
            let rects: Vec<Rect> = (0..30)
                .map(|_| {
                    // a coarse grid, so that edges and corners often meet
                    let (x, y) = (10 * next(40), 10 * next(40));
                    Rect { x0: x, y0: y, x1: x + 10 * (1 + next(8)), y1: y + 10 * (1 + next(8)) }
                })
                .collect();
            let m = Merged::from_tiles(&rects);
            for w in [5, 10, 30, 35, 60] {
                let bb = bbox_of(&m.tiles).expect("thirty rectangles");
                let whole = Merged::from_tiles(&opened(&m.tiles, &bb, w as i32));
                let got = wide_part(&m, w);
                let mut differ = boolean::boolean(&got.tiles, &whole.tiles, Op::Not);
                differ.extend(boolean::boolean(&whole.tiles, &got.tiles, Op::Not));
                assert!(differ.is_empty(), "w {w}: {differ:?}");
                found += got.tiles.len();
            }
        }
        assert!(found > 1000, "only {found} wide tiles: the test says nothing");
    }

    /// Rule (widespace): the part of the union wider than w facing the union side to side closer
    /// than d. A polygon's narrow arm is not its wide part; exactly w wide is not wide; a corner
    /// is not side to side; `run` drops a shared run no longer than it; `to=` measures to the
    /// other side's own wide part only.
    #[test]
    fn wide_metal_space_is_measured_from_the_wide_part() {
        let r = "widespace W 1/1 1/2 120 50";
        // 200 wide, a 40-wide wire beside it (across masks: the union)
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 1000, 200), bx(1, 2, 0, 249, 1000, 289)]), 1, "49");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 1000, 200), bx(1, 2, 0, 250, 1000, 290)]), 0, "50");
        // exactly 120 wide is not wide; 122 is
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 1000, 120), bx(1, 2, 0, 160, 1000, 200)]), 0, "120");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 1000, 122), bx(1, 2, 0, 162, 1000, 202)]), 1, "122");
        // a wide block with a 40-wide arm: a wire facing only the arm is not measured from a wide part
        let arm = vec![bx(1, 1, 0, 0, 200, 200), bx(1, 1, 200, 0, 1000, 40), bx(1, 2, 300, 80, 1000, 120)];
        assert_eq!(count(r, arm), 0, "the arm is narrow");
        // a corner neighbour 30 x 30 away diagonally: closer than 50, but not side to side
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 200, 200), bx(1, 2, 230, 230, 400, 270)]), 0, "corner");
        // run: a 250-long shared run is not more than 250
        let run = "widespace W 1/1 120 80 run=250";
        assert_eq!(count(run, vec![bx(1, 1, 0, 0, 1000, 250), bx(1, 1, 0, 300, 250, 340)]), 0, "run 250");
        assert_eq!(count(run, vec![bx(1, 1, 0, 0, 1000, 250), bx(1, 1, 0, 300, 251, 340)]), 1, "run 251");
        // to=: to the other side's part wider than 60 only
        let to = "widespace W 1/1 120 56 to=60";
        assert_eq!(count(to, vec![bx(1, 1, 0, 0, 1000, 200), bx(1, 1, 0, 250, 1000, 290)]), 0, "a 40 wire is not wider than 60");
        assert_eq!(count(to, vec![bx(1, 1, 0, 0, 1000, 200), bx(1, 1, 0, 250, 1000, 330)]), 1, "an 80 wire is");
        // an odd width: wider than 61 is 62 and up
        let odd = "widespace W 1/1 1/2 71 50";
        assert_eq!(count(odd, vec![bx(1, 1, 0, 0, 1000, 71), bx(1, 2, 0, 111, 1000, 151)]), 0, "71 is not wider than 71");
        assert_eq!(count(odd, vec![bx(1, 1, 0, 0, 1000, 72), bx(1, 2, 0, 112, 1000, 152)]), 1, "72 is");
        assert!(parse("widespace W 1/1 0 50").is_err(), "a width must be positive");
    }

    /// Rule (widespace bridge): a neck of metal joining the wide part to the other side's part is
    /// not space, but only the run it covers; air beside it still is. Metal in the gap that does not
    /// join both sides (floating, or a stub from one side only) hides nothing.
    #[test]
    fn a_bridge_hides_only_the_run_it_covers() {
        let block = bx(1, 1, 0, 0, 200, 200);
        let part = bx(1, 1, 250, 60, 1000, 140); // 80 wide, beyond to=60
        let neck = bx(1, 1, 200, 80, 250, 120); // 40 wide, narrower than to=60
        let r = "widespace W 1/1 120 56 to=60 bridge";
        assert_eq!(count(r, vec![block.clone(), part.clone()]), 1, "plain space 50");
        assert_eq!(count(r, vec![block.clone(), part.clone(), neck.clone()]), 1, "20 of air above and below the neck");
        let r20 = "widespace W 1/1 120 56 to=60 bridge run=20";
        assert_eq!(count(r20, vec![block.clone(), part.clone(), neck.clone()]), 0, "the air left is 20, not more");
        assert_eq!(count(r20, vec![block.clone(), part.clone()]), 1, "no neck: the run is 80");
        let float = bx(1, 1, 215, 60, 235, 140);
        assert_eq!(count(r, vec![block.clone(), part.clone(), float]), 1, "floating metal is no bridge");
        // 40 tall: no 60 square fits it, so it is not in the other side's part either
        let stub = bx(1, 1, 200, 80, 230, 120);
        assert_eq!(count(r20, vec![block.clone(), part.clone(), stub]), 1, "a stub from one side is no bridge");
        // two wide parts joined by a neck: the other side is wide too, not the part beyond the wide
        // one, so the neck is no bridge here (a wide-to-wide check is another rule's)
        let block2 = bx(1, 1, 250, 0, 450, 200);
        assert_eq!(count(r20, vec![block.clone(), block2, neck.clone()]), 1, "wide to wide across a neck");
        // 80 tall: 60 squares straddling the block and the stub put it in the part wider than 60,
        // so it joins the wide part to metal of the other side: a bridge (the opening's reading)
        let deep = bx(1, 1, 200, 60, 230, 140);
        assert_eq!(count(r, vec![block.clone(), part.clone(), deep]), 0, "a stub the opening takes in");
        assert!(parse("space W 1/1 50 bridge").is_err(), "bridge is widespace only");
    }

    /// Rule (widespace bridge2): between two wide parts (space or notch) a neck touching both is
    /// not space; a stub touching one is; `bridge` (the part beyond) finds no bridge here.
    #[test]
    fn a_neck_between_two_wide_parts_is_a_bridge2() {
        let (b1, b2) = (bx(1, 1, 0, 0, 200, 200), bx(1, 1, 250, 0, 450, 200));
        let neck = bx(1, 1, 200, 80, 250, 120);
        let r = "widespace W 1/1 120 56 to=120 bridge2";
        assert_eq!(count(r, vec![b1.clone(), b2.clone(), neck.clone()]), 1, "air of 80 above and below");
        let r80 = "widespace W 1/1 120 56 to=120 bridge2 run=80";
        assert_eq!(count(r80, vec![b1.clone(), b2.clone(), neck.clone()]), 0, "80 left, not more");
        assert_eq!(count(r80, vec![b1.clone(), b2.clone()]), 1, "no neck: 200");
        let stub = bx(1, 1, 200, 80, 230, 120);
        assert_eq!(count(r80, vec![b1.clone(), b2.clone(), stub]), 1, "a stub touches one part");
        let beyond = "widespace W 1/1 120 56 to=120 bridge run=80";
        assert_eq!(count(beyond, vec![b1.clone(), b2.clone(), neck.clone()]), 1, "no part beyond: no bridge");
        assert!(parse("widespace W 1/1 120 56 bridge bridge2").is_err(), "one bridge option");
    }

    /// Rule (widespace jog): pieces are summed along a line and across a short step with one
    /// convex end; a cluster longer than `run` is one result (each side of the gap its own).
    #[test]
    fn a_run_is_summed_across_short_steps() {
        let wide = bx(1, 1, 0, 0, 1000, 200);
        let w1 = bx(1, 1, 0, 250, 200, 290);
        let w2 = bx(1, 1, 200, 260, 400, 300); // a 10 step up at x=200, one polygon with w1
        let r = "widespace W 1/1 160 70 run=250 jog=70";
        assert_eq!(count(r, vec![wide.clone(), w1.clone()]), 0, "a run of 200");
        assert_eq!(count(r, vec![wide.clone(), w1.clone(), w2.clone()]), 2, "200 + 200 on each side");
        let short = "widespace W 1/1 160 70 run=250 jog=8";
        assert_eq!(count(short, vec![wide.clone(), w1.clone(), w2.clone()]), 1, "the step is longer than 8: only the wide side's line sums");
        // two wires apart (not one polygon): no step joins them
        let w2b = bx(1, 1, 210, 260, 400, 300);
        assert_eq!(count(r, vec![wide.clone(), w1.clone(), w2b]), 0, "apart: 200 and 190, and the wide side's pieces do not meet either");
        // a bump down: each side has one convex and one concave end, so both are steps and the
        // neighbour's line sums through the bump (190 + 20 + 190); the wide side's line sums too
        let bump = vec![wide.clone(), bx(1, 1, 0, 260, 400, 300), bx(1, 1, 190, 250, 210, 260)];
        assert_eq!(count(r, bump.clone()), 2, "joined through the bump");
        assert_eq!(count(short, bump), 1, "steps longer than the jog: the neighbour's pieces stay apart");
        // the step is exactly the jog: joined; a run exactly the limit is not longer
        assert_eq!(count("widespace W 1/1 160 70 run=250 jog=10", vec![wide.clone(), w1.clone(), w2.clone()]), 2, "jog 10");
        assert_eq!(count("widespace W 1/1 160 70 run=200 jog=70", vec![wide.clone(), w1.clone()]), 0, "run 200 is not more than 200");
        // a wire between two wide parts: its ends (both corners convex) are line ends, not steps,
        // so its bottom and top pieces (200 each) stay two clusters
        let sandwich = vec![wide.clone(), w1.clone(), bx(1, 1, 0, 340, 1000, 540)];
        assert_eq!(count(r, sandwich), 0, "line ends do not join");
    }

    /// Rule (notch): a short notch bottom with thin metal behind it. The notch is cut into a bar
    /// from above; the bar under the notch is the metal behind.
    #[test]
    fn a_joint_is_a_short_narrow_outer_corner() {
        // a two-step stair: (0,0) and (45,45) are outer corners whose edges are short, and narrow
        // there (30 of metal opposite) and not line ends (one neighbour is a 15 step)
        let stair = |x: i32, y: i32| vec![bx(1, 1, x, y, x + 30, y + 30), bx(1, 1, x + 15, y + 15, x + 45, y + 45)];
        let two = |dx: i32| [stair(0, 0), stair(dx, dx)].concat();
        let r = |w: i64, len: i64, adj: i64, d: i64| format!("joint J 1/1 {w} {len} 62 {adj} {d}");
        // corner (45,45) to corner (78,78): 46.7
        assert_eq!(count(&r(37, 45, 25, 47), two(78)), 1, "46.7 is closer than 47");
        assert_eq!(count(&r(37, 45, 25, 46), two(78)), 0, "46.7 is not closer than 46");
        // corner (45,45) to corner (72,81): exactly 45
        let off = [stair(0, 0), stair(72, 81)].concat();
        assert_eq!(count(&r(37, 45, 25, 45), off.clone()), 0, "45 is not closer than 45");
        assert_eq!(count(&r(37, 45, 25, 46), off), 1, "45 is closer than 46");
        assert_eq!(count(&r(29, 45, 25, 47), two(78)), 0, "30 across is not within 29: no joint");
        assert_eq!(count(&r(30, 45, 25, 47), two(78)), 1, "30 across is within 30");
        assert_eq!(count(&r(37, 14, 25, 47), two(78)), 0, "the narrow portions are 15, longer than 14");
        assert_eq!(count(&r(37, 15, 25, 47), two(78)), 1, "15 is no longer than 15");
        // within 53 the corner edges are narrow twice (30 and 45 across); the two portions merge
        // into one of 30, longer than 23
        assert_eq!(count(&r(53, 23, 25, 47), two(78)), 0, "one merged portion of 30");
        assert_eq!(count(&r(37, 45, 15, 47), two(78)), 0, "with steps of 15 counted, the corner edges are line ends");
        // plain wide rectangles, corner to corner at the same place: their edges are long
        let blocks = vec![bx(1, 1, 0, 0, 45, 45), bx(1, 1, 78, 78, 123, 123)];
        assert_eq!(count(&r(37, 45, 25, 47), blocks), 0, "no joints on long edges");
        // side by side, the joints project onto each other: not corner to corner
        let beside = [stair(0, 0), stair(0, 75)].concat();
        assert_eq!(count(&r(37, 45, 25, 210), beside), 0, "the facing joint edges project onto each other");
        // touching at the joint vertex: a point contact, not a distance
        let touch = two(45);
        assert_eq!(count(&r(37, 45, 25, 47), touch.clone()), 1, "joints touching at a point");
        assert_eq!(count(&r(37, 45, 25, 47), [touch, vec![bx(1, 1, 200, 0, 245, 45)]].concat()), 1, "a block far away adds nothing");
        // a stair whose lower edge is 15 long and narrow all along: (0,15) is a joint too, and a
        // mirrored stair's joint vertex touches it there
        let mut far = vec![bx(1, 1, 0, 0, 30, 15), bx(1, 1, 15, 15, 45, 45)];
        far.extend([bx(1, 1, -30, 15, 0, 45), bx(1, 1, -45, 30, -15, 60)]);
        assert_eq!(count(&r(37, 45, 25, 47), far), 1, "joint vertices touching on one line");
        assert!(parse("joint J 1/1 37 45 62 25").is_err(), "five values");
        assert!(parse("joint J 1/1 37 45 62 25 47 singular=vertex").is_err(), "no options");
    }

    #[test]
    fn a_sandwiched_wire_facing_its_own_mask_again() {
        // A (1/1) wire W 0..310 x 0..wt; B (1/2) under it (top at -bl) and over it (bottom at wt+bu);
        // a further A wire G whose bottom is `g` over W's top
        let case = |wt: i32, bl: Option<i32>, bu: i32, g: i32| {
            let mut v = vec![bx(1, 1, 0, 0, 310, wt), bx(1, 2, 0, wt + bu, 310, wt + bu + 18), bx(1, 1, 0, wt + g, 310, wt + g + 21)];
            if let Some(bl) = bl {
                v.push(bx(1, 2, 0, -bl - 18, 310, -bl));
            }
            v
        };
        let r = "sandwich S 1/1 1/2 19 23 26 76 84 97";
        assert_eq!(count(r, case(21, Some(25), 25, 90)), 1, "W 21 wide, B 25 off both sides, G 90 over");
        assert_eq!(count(r, case(23, Some(25), 25, 90)), 1, "23 is within 19..23");
        assert_eq!(count(r, case(19, Some(25), 25, 90)), 1, "19 is within 19..23");
        assert_eq!(count(r, case(24, Some(25), 25, 90)), 0, "24 is not");
        assert_eq!(count(r, case(18, Some(25), 25, 90)), 0, "18 is not");
        assert_eq!(count(r, case(21, None, 25, 90)), 0, "B on one side only");
        assert_eq!(count(r, case(21, Some(26), 25, 90)), 1, "26 is no more than 26");
        assert_eq!(count(r, case(21, Some(27), 25, 90)), 0, "27 is more than 26");
        assert_eq!(count(r, case(21, Some(25), 25, 97)), 1, "97 is within 84..97");
        assert_eq!(count(r, case(21, Some(25), 25, 98)), 0, "98 is not");
        assert_eq!(count(r, case(21, Some(25), 25, 84)), 1, "84 is within");
        assert_eq!(count(r, case(21, Some(25), 25, 83)), 0, "83 is not");
        // the lower B only 75 long: the run is short; 76 is enough
        let mut short = case(21, None, 25, 90);
        short.push(bx(1, 2, 0, -43, 75, -25));
        assert_eq!(count(r, short), 0, "a run of 75");
        let mut just = case(21, None, 25, 90);
        just.push(bx(1, 2, 0, -43, 76, -25));
        assert_eq!(count(r, just), 1, "a run of 76");
        // B under W in two steps (0..125 at 25 off, 125..245 at 19 off) and over it only 85..165:
        // across W each step shares less than the run with the B over it, the merged part more
        let mut steps = vec![bx(1, 1, 0, 0, 310, 21), bx(1, 2, 85, 46, 165, 64), bx(1, 1, 0, 113, 310, 134)];
        steps.extend([bx(1, 2, 0, -59, 125, -25), bx(1, 2, 125, -59, 245, -19)]);
        assert_eq!(count(r, steps), 1, "the measured parts of one edge merge");
        // each step of B under W runs only 60 and 65: a run is measured per pair, before any merge
        let mut short_steps = vec![bx(1, 1, 0, 0, 310, 21), bx(1, 2, 0, 46, 310, 64), bx(1, 1, 0, 113, 310, 134)];
        short_steps.extend([bx(1, 2, 0, -59, 60, -25), bx(1, 2, 60, -59, 125, -19)]);
        assert_eq!(count(r, short_steps), 0, "runs of 60 and 65 are not one of 125");
        // W's top in two steps (21 and 23 across), B under it only 45..165: across W each top step
        // shares 60 with that part, again per pair; G under W
        let split_top = vec![
            bx(1, 1, 0, 0, 105, 21),
            bx(1, 1, 105, 0, 310, 23),
            bx(1, 2, 0, 46, 310, 64),
            bx(1, 2, 45, -43, 165, -25),
            bx(1, 1, 0, -113, 310, -92),
        ];
        assert_eq!(count(r, split_top), 0, "two widths of 60 run each");
        // G under W, facing W's bottom through the lower B
        let under = vec![bx(1, 1, 0, 0, 310, 21), bx(1, 2, 0, 46, 310, 64), bx(1, 2, 0, -43, 310, -25), bx(1, 1, 0, -113, 310, -92)];
        assert_eq!(count(r, under), 1, "G 92 under W");
        // G only 75 long over W, then 76
        let mut g75 = case(21, Some(25), 25, 90);
        g75[2] = bx(1, 1, 0, 113, 75, 134);
        assert_eq!(count(r, g75), 0, "G shares 75");
        let mut g76 = case(21, Some(25), 25, 90);
        g76[2] = bx(1, 1, 0, 113, 76, 134);
        assert_eq!(count(r, g76), 1, "G shares 76");
        assert!(parse("sandwich S 1/1 1/2 23 19 26 76 84 97").is_err(), "an empty width range");
        assert!(parse("sandwich S 1/1 1/2 19 23 26 76 84").is_err(), "seven values");
    }

    #[test]
    fn a_short_notch_over_thin_metal() {
        // a bar 0..400 x 0..100 with a notch 180..220 cut from the top down to y=40: 40 of metal
        // behind, a bottom 40 long, sides 60 long
        let notched = vec![bx(1, 1, 0, 0, 180, 100), bx(1, 1, 180, 0, 220, 40), bx(1, 1, 220, 0, 400, 100)];
        let r = "notch W 1/1 90 130 46";
        assert_eq!(count(r, notched.clone()), 1, "40 behind");
        assert_eq!(count("notch W 1/1 90 130 40", notched.clone()), 0, "40 is not less than 40");
        assert_eq!(count("notch W 1/1 40 130 46", notched.clone()), 0, "the bottom is 40, not shorter than 40");
        assert_eq!(count("notch W 1/1 90 60 46", notched.clone()), 0, "the sides are 60, not shorter than 60");
        assert_eq!(count("notch W 1/1 90 61 46", notched.clone()), 1, "sides shorter than 61");
        let deep = vec![bx(1, 1, 0, 0, 180, 100), bx(1, 1, 180, 0, 220, 50), bx(1, 1, 220, 0, 400, 100)];
        assert_eq!(count(r, deep), 0, "50 behind is not thin");
        // a short shelf (its top has one concave end) is no notch bottom, though 40 lies under it
        let shelf = vec![bx(1, 1, 0, 0, 200, 100), bx(1, 1, 200, 0, 240, 40)];
        assert_eq!(count(r, shelf), 0, "a shelf");
        // one side long, the other short: a side shorter than 130 is enough
        let lop = vec![bx(1, 1, 0, 0, 180, 200), bx(1, 1, 180, 0, 220, 40), bx(1, 1, 220, 0, 400, 100)];
        assert_eq!(count(r, lop), 1, "sides 160 and 60");
        // a floating piece inside a notch with thick metal behind is outside, not behind
        let float = vec![bx(1, 1, 0, 0, 180, 100), bx(1, 1, 180, 0, 220, 50), bx(1, 1, 220, 0, 400, 100), bx(1, 1, 190, 60, 210, 70)];
        assert_eq!(count(r, float), 0, "the floating piece lies outside the metal");
        let mirrored = vec![bx(1, 1, 0, 0, 200, 100), bx(1, 1, -40, 0, 0, 40)];
        assert_eq!(count(r, mirrored), 0, "a shelf on the other side");
        // 50 under the notch, and a slot cut from below beside it leaving 30: not under the notch
        let aside = vec![
            bx(1, 1, 0, 0, 100, 100),
            bx(1, 1, 100, 10, 170, 100),
            bx(1, 1, 170, 0, 180, 100),
            bx(1, 1, 180, 0, 220, 50),
            bx(1, 1, 220, 0, 400, 100),
        ];
        assert_eq!(count(r, aside), 0, "thin metal beside, not behind");
        // metal over the notch mouth is outside, not behind
        let mut lid = notched.clone();
        lid.push(bx(1, 1, 0, 130, 400, 160));
        assert_eq!(count(r, lid), 1, "the bar under the notch, not the wire over it");
        let mut close = notched.clone();
        close.push(bx(1, 1, 0, 110, 400, 140)); // 10 over the mouth: still outside
        assert_eq!(count("notch W 1/1 90 130 41", close), 1, "outside metal 70 away from the bottom is not behind; 40 is");
    }

    /// Rule (rectangle, size): a merged polygon that is not a rectangle; one that is not w by h
    /// (either way round).
    #[test]
    fn rectangle_and_exact_size() {
        let l = vec![bx(1, 1, 0, 0, 260, 100), bx(1, 1, 0, 100, 100, 260)];
        assert_eq!(count("rectangle C 1/1", l.clone()), 1, "an L");
        assert_eq!(count("rectangle C 1/1", vec![bx(1, 1, 0, 0, 260, 100), bx(1, 1, 0, 100, 260, 260)]), 0, "two tiles, one rectangle");
        assert_eq!(count("rectangle C 1/1 1/2", vec![bx(1, 1, 0, 0, 260, 100), bx(1, 2, 0, 100, 100, 260)]), 1, "an L across the union");
        let z = "size S 1/1 1/2 260 130";
        assert_eq!(count(z, vec![bx(1, 1, 0, 0, 260, 130)]), 0);
        assert_eq!(count(z, vec![bx(1, 2, 0, 0, 130, 260)]), 0, "turned");
        assert_eq!(count(z, vec![bx(1, 1, 0, 0, 261, 130)]), 1, "one too long");
        assert_eq!(count(z, vec![bx(1, 1, 0, 0, 260, 129)]), 1, "one too narrow");
        assert_eq!(count(z, l), 1, "not a rectangle");
    }

    /// Rule (oddcycle): a polygon is one node whatever its outline. Two arms of one bent wire closer than d
    /// to each other, and both to a neighbour, are one conflict with it, not a triangle.
    #[test]
    fn a_bent_wire_is_one_node_of_the_cycle_graph() {
        let r = "oddcycle C 1/1 1/2 60";
        let u = || vec![bx(1, 1, 0, 0, 30, 200), bx(1, 1, 30, 0, 80, 30), bx(1, 1, 80, 0, 110, 200)];
        let mut plug = u();
        plug.push(bx(1, 2, 45, 80, 65, 190));
        assert_eq!(count(r, plug), 0, "the plug conflicts with one shape only");
        // the same arms not joined are two shapes: now it is a triangle
        let mut cut = vec![u().remove(0), u().remove(2)];
        cut.push(bx(1, 2, 45, 80, 65, 190));
        assert_eq!(count(r, cut), 1);
    }

    /// Rule (kiss): outer corner on outer corner. A corner along the other's edge, or on its inner corner,
    /// is none.
    #[test]
    fn corners_of_two_masks_at_one_point() {
        let r = "kiss K 1/1 1/2";
        let a = || bx(1, 1, 0, 0, 100, 30);
        assert_eq!(count(r, vec![a(), bx(1, 2, 100, 30, 200, 60)]), 1, "point to point");
        assert_eq!(count(r, vec![a(), bx(1, 2, 40, 0, 200, 30)]), 0, "a flush stitch: corners on edges");
        assert_eq!(count(r, vec![a(), bx(1, 2, 100, 10, 200, 60)]), 0, "a corner on an edge");
        // a notch of B at A's corner: B's inner corner there
        assert_eq!(count(r, vec![a(), bx(1, 2, 100, -20, 200, 60), bx(1, 2, 40, 30, 100, 60)]), 0, "inner corner");
    }

    /// Rule (stitchvertex): an outer corner of A keeps d from the overlap of A and B, or lies on it.
    #[test]
    fn an_outer_corner_close_to_a_stitch() {
        let r = "stitchvertex V 1/1 1/2 18";
        // B overlaps A's bar from x 40 on; A ends at `end`, so its two end corners are end - 80 from the overlap
        let at = |end: i32| vec![bx(1, 1, 0, 0, end, 30), bx(1, 2, 40, 0, 80, 30)];
        assert_eq!(count(r, at(97)), 2, "17 away, both corners");
        assert_eq!(count(r, at(98)), 0, "18 away");
        assert_eq!(count(r, at(80)), 0, "on the overlap");
        // the corner of a riser 12 across and 12 up from the overlap: 17.0 away; 13 and 13: 18.4
        let riser = |s: i32| vec![bx(1, 1, 0, 0, 200, 30), bx(1, 1, 80 + s, 30, 200, 30 + s), bx(1, 2, 40, 0, 80, 30)];
        assert_eq!(count(r, riser(12)), 1, "measured corner to corner");
        assert_eq!(count(r, riser(13)), 0);
        assert_eq!(count("stitchvertex V 1/2 1/1 18", at(97)), 0, "B's corners are all on the overlap");
    }

    /// Rule (stitchstep): where the edge of A steps within a stitch, the step's inner and outer corner keep d.
    #[test]
    fn a_step_of_the_outline_at_a_stitch() {
        let r = "stitchstep T 1/1 1/2 57";
        // A: a bar with a step up of `s` at x 100; B covers the step
        let at = |s: i32, x: i32| vec![bx(1, 1, 0, 0, 200, 60), bx(1, 1, 100, 60, 200, 60 + s), bx(1, 2, x, 0, 150, 200)];
        assert_eq!(count(r, at(56, 60)), 1);
        assert_eq!(count(r, at(57, 60)), 0, "d apart");
        assert_eq!(count(r, at(56, 101)), 0, "the step is outside the overlap");
        assert_eq!(count(r, at(56, 100)), 1, "touching it counts");
        // a stitch on a plain bend of a 34 wide wire: inner and outer corner 48 apart, across the wire
        let bend = vec![bx(1, 1, 0, 0, 34, 200), bx(1, 1, 34, 166, 200, 200), bx(1, 2, 0, 80, 34, 200)];
        assert_eq!(count(r, bend), 0, "a bend is no step");
    }

    /// Rule (oddcycle): three shapes each closer than d to the other two cannot be two-coloured,
    /// whatever their masks; four in a ring can. A stitch (the two masks overlapping) is not a
    /// constraint.
    #[test]
    fn an_odd_cycle_is_found_on_the_union_of_the_masks() {
        let r = "oddcycle C 1/1 1/2 60";
        let tri = vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 0, 80, 100, 110), bx(1, 1, 130, 30, 230, 80)];
        assert_eq!(count(r, tri), 1);
        // one side of the triangle exactly d long is no conflict: no cycle
        let at_d = vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 0, 90, 100, 120), bx(1, 1, 130, 30, 230, 90)];
        assert_eq!(count(r, at_d), 0);
        // 50 apart side by side, 70.7 across the diagonal
        let ring = vec![bx(1, 1, 0, 0, 30, 30), bx(1, 2, 80, 0, 110, 30), bx(1, 1, 80, 80, 110, 110), bx(1, 2, 0, 80, 30, 110)];
        assert_eq!(count(r, ring), 0);
        // a stitched wire (1/1 and 1/2 overlapping) between two shapes: no cycle through it
        let st = vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 90, 0, 200, 30), bx(1, 1, 50, 80, 150, 110)];
        assert_eq!(count(r, st), 0);
    }

    /// Rule (eol toeol with a length band): the space between two facing edges, each convex at both
    /// ends and each longer than the lower bound and no longer than the upper one. An edge outside
    /// the band on either side is no case, whichever of the two comes first.
    #[test]
    fn a_length_band_holds_for_both_facing_line_ends() {
        let r = "eol E 1/1 85 eolmax=130 lenge=111 toeol";
        let pair = |h1: i32, h2: i32, gap: i32| vec![bx(1, 1, 0, 0, 500, h1), bx(1, 1, 500 + gap, 0, 1000 + gap, h2)];
        assert_eq!(count(r, pair(120, 120, 80)), 1);
        assert_eq!(count(r, pair(120, 120, 85)), 0, "at the value is legal");
        assert_eq!((count(r, pair(111, 130, 84)), count(r, pair(110, 120, 80)), count(r, pair(120, 110, 80))), (1, 0, 0), "lower bound, either side");
        assert_eq!((count(r, pair(131, 120, 80)), count(r, pair(120, 131, 80))), (0, 0), "upper bound, either side");
        // side to side only: no shared run, no case
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 500, 120), bx(1, 1, 580, 120, 1000, 240)]), 0);
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 500, 120), bx(1, 1, 580, 119, 1000, 239)]), 1);
    }

    /// Rule (endside): a line end closer than 90 to the side of a wire narrower than 56, its own two
    /// sides (first 40) both facing metal 70 to 79 away. Every condition is dropped in turn.
    #[test]
    fn a_line_end_to_a_side_counts_only_with_both_flanks_in_the_band() {
        let r = "endside E 1/1 90 eolmax=44 adjmin=60 ext=12 depth=40 narrow=56 sideeol=100 sideadj=30 lo=70 hi=80";
        // a wire ending at x = 0 (`h` tall), a vertical wire `w` wide at `gap`, neighbours below and above
        let t = |h: i32, gap: i32, w: i32, below: i32, above: i32| {
            count(r, vec![
                bx(1, 1, -500, 0, 0, h),
                bx(1, 1, gap, -600, gap + w, 600),
                bx(1, 1, -500, -below - 36, 0, -below),
                bx(1, 1, -500, h + above, 0, h + above + 36),
            ])
        };
        assert_eq!(t(36, 85, 50, 75, 75), 1);
        assert_eq!((t(36, 89, 50, 75, 75), t(36, 90, 50, 75, 75)), (1, 0), "the spacing");
        assert_eq!((t(44, 85, 50, 75, 75), t(45, 85, 50, 75, 75)), (1, 0), "the line end's length");
        assert_eq!((t(36, 85, 55, 75, 75), t(36, 85, 56, 75, 75)), (1, 0), "the side of a narrow wire");
        assert_eq!((t(36, 85, 50, 70, 79), t(36, 85, 50, 69, 75), t(36, 85, 50, 75, 80)), (1, 0, 0), "the band");
        assert_eq!((t(36, 85, 50, 200, 75), t(36, 85, 50, 75, 200)), (0, 0), "one flank is not enough");
        // a flank neighbour counts where it faces the first 40 of the side, each widened by 12
        let u = |end: i32| {
            count(r, vec![
                bx(1, 1, -500, 0, 0, 36),
                bx(1, 1, 85, -600, 135, 600),
                bx(1, 1, -500, -111, 0, -75),
                bx(1, 1, -500, 111, end, 147),
            ])
        };
        assert_eq!((u(-63), u(-64)), (1, 0), "reach 40 + 24, open");
        // what faces the end is itself a line end, not a side
        let e = vec![bx(1, 1, -500, 0, 0, 36), bx(1, 1, 85, 0, 500, 36), bx(1, 1, -500, -111, 0, -75), bx(1, 1, -500, 111, 0, 147)];
        assert_eq!(count(r, e), 0, "a line end is not a side");
        assert!(parse(&r.replace("lo=70", "lo=80")).is_err() && parse(&r.replace(" depth=40", "")).is_err());
    }

    /// Rule (stitch): each place the two masks overlap or abut is one result; apart, none.
    #[test]
    fn every_meeting_of_the_masks_is_listed() {
        let r = "stitch M 1/1 1/2";
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 80, 0, 200, 30)]), 1, "overlap");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 100, 0, 200, 30)]), 1, "abut");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 101, 0, 200, 30)]), 0, "apart");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 100, 30, 200, 60)]), 0, "a corner only");
        // one E2 shape over two touching E1 pieces is one meeting
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 1, 100, 0, 200, 30), bx(1, 2, 50, 0, 150, 30)]), 1);
    }

    /// Rule (stitch singular, `A INTERACT B SINGULAR ALSO`): a meeting at a corner point only is
    /// one result too; overlap and abut as without it; apart (one unit), none; the option is
    /// refused on any other kind.
    #[test]
    fn a_singular_stitch_counts_a_corner_point() {
        let r = "stitch M 1/1 1/2 singular";
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 100, 30, 200, 60)]), 1, "a corner only");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 101, 31, 200, 60)]), 0, "apart diagonally");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 100, 0, 200, 30)]), 1, "abut");
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 80, 0, 200, 30)]), 1, "overlap");
        // a corner point that also abuts along an edge elsewhere of the same pair is one meeting
        assert_eq!(count(r, vec![bx(1, 1, 0, 0, 100, 30), bx(1, 2, 100, 0, 200, 30), bx(1, 2, 100, 30, 150, 60)]), 1);
        assert!(parse("space M 1/1 50 singular").is_err(), "singular is stitch only");
    }

    /// Region options: `exclude=` drops a result inside the marker, `only=` keeps only those.
    #[test]
    fn a_marker_region_selects_results() {
        let els = vec![bx(1, 1, 0, 0, 100, 30), bx(1, 1, 0, 70, 100, 100), bx(9, 9, -10, -10, 110, 110)];
        assert_eq!(count("space S 1/1 60 exclude=9/9", els.clone()), 0);
        assert_eq!(count("space S 1/1 60 only=9/9", els.clone()), 1);
        assert_eq!(count("space S 1/1 60 only=9/8", els), 0);
        // a marker that only abuts both shapes (an edge shared with each): they interact with it
        let abut = vec![bx(1, 1, 0, 0, 100, 30), bx(1, 1, 0, 70, 100, 100), bx(9, 9, 100, -10, 200, 110)];
        assert_eq!(count("space S 1/1 60 only=9/9", abut.clone()), 1, "abutting is interacting");
        assert_eq!(count("space S 1/1 60 exclude=9/9", abut), 0);
        // one unit away is not
        let apart = vec![bx(1, 1, 0, 0, 100, 30), bx(1, 1, 0, 70, 100, 100), bx(9, 9, 101, -10, 200, 110)];
        assert_eq!(count("space S 1/1 60 only=9/9", apart), 0, "one unit away");
    }

    /// The file: every line parses or is an error with its line; names are unique; a
    /// notchecked rule is reported, not checked.
    #[test]
    fn the_rule_file_is_strict() {
        assert!(parse("space A 1/1 60\nspace A 1/2 60").unwrap_err().contains("line 2"));
        assert!(parse("spaec A 1/1 60").is_err());
        assert!(parse("space A 1/1").is_err());
        assert!(parse("space A 1/1 60 eolmax=4").is_err(), "an option that does not apply");
        assert!(parse("eol A 1/1 60").is_err(), "eol needs eolmax");
        assert!(parse("notchecked A").is_err(), "a reason is required");
        let r = parse("# c\nnotchecked N.1 stitch geometry, no stitches\nspace S 1/1 60 # tail").unwrap();
        let res = check(&lib(vec![bx(1, 1, 0, 0, 10, 10)]), None, &r).unwrap();
        assert_eq!((res[0].checked, res[0].why_not.as_deref()), (false, Some("stitch geometry, no stitches")));
        assert!(res[1].checked);
    }

    /// The results database: header, one block per checked rule with its count, an edge pair
    /// per spacing result; a rule not checked is absent.
    #[test]
    fn the_results_database_has_one_check_per_rule() {
        let r = parse("space S 1/1 60\nnotchecked N stated only").unwrap();
        let res = check(&lib(vec![bx(1, 1, 0, 0, 100, 30), bx(1, 1, 0, 80, 100, 110)]), None, &r).unwrap();
        let db = write_rdb(&res, "t", 1000);
        let lines: Vec<&str> = db.lines().collect();
        assert_eq!(&lines[..4], ["t 1000", "S", "1 1 1", "space S 60"]);
        assert_eq!(lines[4], "e 1 2");
        assert_eq!(lines.len(), 7);
        assert!(!db.contains("\nN\n"));
    }

    /// Window placement (the deck's `WINDOW w STEP s BACKUP`): origins step by s from the lower
    /// left while the window fits; if the last does not end on the extent, one more window is
    /// backed up to end there; an extent shorter than a window is one window over the extent.
    #[test]
    fn ratio_windows_step_then_back_up() {
        assert_eq!(window_starts(0, 100, 100, 50), vec![(0, 100)]);
        assert_eq!(window_starts(0, 60, 100, 50), vec![(0, 60)], "shorter than a window");
        assert_eq!(window_starts(0, 200, 100, 50), vec![(0, 100), (50, 150), (100, 200)]);
        assert_eq!(window_starts(0, 230, 100, 50), vec![(0, 100), (50, 150), (100, 200), (130, 230)], "backed up");
        assert_eq!(window_starts(10, 210, 100, 100), vec![(10, 110), (110, 210)]);
    }

    /// Rule (ratio): area(union NUM) / area(union DEN) per window, compared exactly; at the bound
    /// is clean, below it (min=) or above it (max=) is one result per window; a window with no
    /// DEN area is not measured.
    #[test]
    fn ratio_is_colour_balance_per_window() {
        let min = "ratio B 1/1 / 1/1 1/2 window=100 step=50 min=0.25";
        let max = "ratio B 1/1 / 1/1 1/2 window=100 step=50 max=0.75";
        // E1 area 1000, E2 3000: exactly 0.25
        let at = vec![bx(1, 1, 0, 0, 100, 10), bx(1, 2, 0, 20, 100, 50)];
        assert_eq!(count(min, at.clone()), 0, "at the bound");
        let below = vec![bx(1, 1, 0, 0, 99, 10), bx(1, 2, 0, 20, 100, 50)];
        assert_eq!(count(min, below.clone()), 1, "990/3990 < 0.25");
        assert_eq!(count(max, below), 0);
        // E1 3000, E2 1000: exactly 0.75, then above it
        assert_eq!(count(max, vec![bx(1, 1, 0, 20, 100, 50), bx(1, 2, 0, 0, 100, 10)]), 0);
        assert_eq!(count(max, vec![bx(1, 1, 0, 20, 100, 51), bx(1, 2, 0, 0, 100, 10)]), 1);
        // an overlap counts once in each union: E1 over E2 entirely is ratio 1
        assert_eq!(count(max, vec![bx(1, 1, 0, 0, 100, 10), bx(1, 2, 0, 0, 100, 10)]), 1);
        // three windows across x (0, 50, 100): the left is balanced, the middle and right hold
        // only E2 (ratio 0)
        let two = vec![bx(1, 1, 0, 0, 50, 50), bx(1, 2, 50, 0, 100, 50), bx(1, 2, 150, 0, 200, 50)];
        let r = check(&lib(two), None, &parse(min).unwrap()).unwrap();
        assert_eq!(r[0].measured, 3);
        // the range over the measured windows: 0 (two E2-only windows) to 0.5 (the left one)
        assert_eq!(r[0].range_ppm, Some((0, 500_000)));
        let w = |x0| Marker::Window { rect: Rect { x0, y0: 0, x1: x0 + 100, y1: 50 }, ppm: 0 };
        assert_eq!(r[0].markers, vec![w(50), w(100)]);
        // only NUM-free, DEN-free windows: nothing measured, so a clean count is vacuous
        let r = check(&lib(vec![bx(2, 0, 0, 0, 10, 10)]), None, &parse(min).unwrap()).unwrap();
        assert_eq!((r[0].measured, r[0].markers.len(), r[0].range_ppm), (0, 0, None));
    }

    /// Rule (ratio): a window touching the exempt layer is not measured; `inside=` sets the
    /// extent the windows tile.
    #[test]
    fn ratio_exempt_and_inside() {
        let below = vec![bx(1, 1, 0, 0, 99, 10), bx(1, 2, 0, 20, 100, 50)];
        let mut ex = below.clone();
        ex.push(bx(9, 0, 90, 90, 95, 95));
        assert_eq!(count("ratio B 1/1 / 1/1 1/2 window=100 step=50 min=0.25 exempt=9/0", ex), 0);
        let mut far = below.clone();
        far.push(bx(9, 0, 300, 300, 310, 310));
        // inside= limits the extent to 0..100: one window, the far exempt shape does not touch it
        assert_eq!(count("ratio B 1/1 / 1/1 1/2 window=100 step=50 min=0.25 exempt=9/0 inside=8/0", {
            let mut v = far.clone();
            v.push(bx(8, 0, 0, 0, 100, 100));
            v
        }), 1);
        // exempt is a union: the second layer of the list exempts the window too
        let mut ex2 = vec![bx(1, 1, 0, 0, 99, 10), bx(1, 2, 0, 20, 100, 50)];
        ex2.push(bx(9, 1, 90, 90, 95, 95));
        assert_eq!(count("ratio B 1/1 / 1/1 1/2 window=100 step=50 min=0.25 exempt=9/0,9/1", ex2.clone()), 0);
        assert_eq!(count("ratio B 1/1 / 1/1 1/2 window=100 step=50 min=0.25 exempt=9/0", ex2), 1);
        // minextent: the 100 x 50 layout is narrower than 51 in y, so nothing is measured
        let r = check(&lib(vec![bx(1, 1, 0, 0, 99, 10), bx(1, 2, 0, 20, 100, 50)]), None, &parse("ratio B 1/1 / 1/1 1/2 window=100 step=50 min=0.25 minextent=51").unwrap()).unwrap();
        assert_eq!((r[0].measured, r[0].markers.len()), (0, 0));
        assert_eq!(count("ratio B 1/1 / 1/1 1/2 window=100 step=50 min=0.25 minextent=50", vec![bx(1, 1, 0, 0, 99, 10), bx(1, 2, 0, 20, 100, 50)]), 1);
        // a guard layer far from the metal: windows inside it hold no DEN area
        let mut g = below;
        g.push(bx(8, 0, 1000, 1000, 1100, 1100));
        let r = check(&lib(g), None, &parse("ratio B 1/1 / 1/1 1/2 window=100 step=50 min=0.25 inside=8/0").unwrap()).unwrap();
        assert_eq!((r[0].measured, r[0].markers.len()), (0, 0));
    }

    #[test]
    fn ratio_parse_errors() {
        for bad in [
            "ratio B 1/1 1/2 window=100 step=50 min=0.25",
            "ratio B / 1/2 window=100 step=50 min=0.25",
            "ratio B 1/1 / window=100 step=50 min=0.25",
            "ratio B 1/1 / 1/2 window=100 step=50",
            "ratio B 1/1 / 1/2 window=100 step=50 min=0.25 max=0.75",
            "ratio B 1/1 / 1/2 window=100 step=50 min=1.5",
            "ratio B 1/1 / 1/2 step=50 min=0.25",
            "ratio B 1/1 / 1/2 window=100 min=0.25",
            "ratio B 1/1 / 1/2 window=100 step=50 min=0.25 eolmax=3",
            "space S 1/1 60 min=0.25",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
        assert!(parse("ratio B 1/1 / 1/1 1/2 window=100 step=50 max=0.75 exempt=9/0,9/1 inside=8/0 minextent=100").is_ok());
        assert!(parse("ratio B 1/1 / 1/2 window=100 step=50 min=0.25 exempt=9/0,x").is_err());
    }

}
