//! `deck-to-klayout`: chosen rules of a rule deck written as a KLayout Python script, so that the reference
//! flow's checker can be run on the same layout and compared with deck-check rule by rule.
//!
//! The deck is read by the same reader deck-check uses; each definition a rule needs is written once, in the
//! order the rules need them. Only forms with an exact counterpart in KLayout's region operations are written;
//! any other form leaves its rule out, with the reason, and nothing is guessed. A translated rule therefore
//! carries our reading of the deck with it: an agreement checks the geometry engine, not the reading.
//!
//! The script reads the layout (`-rd gds=... -rd out=... [-rd top=...]`), brings it to the deck's grid
//! (`PRECISION`), and writes one line per result: `rule  x0 y0 x1 y1` in microns, the result's bounding box
//! (a polygon of a region output, merged; an edge pair; an edge).

use std::collections::HashMap;

use crate::deck::{items, Item, Stmt, Symbols, Tok};
use crate::deck_eval::{assignment, bare_group, check_head, connectivity, constant, definitions, expand_deck_macros, layer_map, level_form, measurement, net_source, respelt, LayerSources};

/// The script, and per selected rule `None` (translated) or the reason it is not.
pub struct Emitted {
    pub script: String,
    pub rules: Vec<(String, Option<String>)>,
}

/// What an expression gives in KLayout: a polygon region, edge pairs (a check), or edges.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Region,
    Pairs,
    Edges,
}

struct Tr<'a> {
    sy: &'a Symbols,
    defs: &'a HashMap<String, Vec<Tok>>,
    map: &'a LayerSources,
    vars: &'a HashMap<String, f64>,
    per_um: f64,
    /// Whether the deck gives its grid (`PRECISION`); OFFGRID is read only then.
    precision: bool,
    lines: Vec<String>,
    done: HashMap<String, Result<(String, Kind), String>>,
    locals: HashMap<String, Vec<Tok>>,
    local_done: HashMap<String, Result<(String, Kind), String>>,
    /// The CONNECT statements, how many a definition sees, and how many what is being written sees.
    connects: Vec<Vec<String>>,
    def_conn: HashMap<String, usize>,
    conn: usize,
    /// The nets written for each number of statements seen: the variable and the layers in them.
    nets: HashMap<usize, Result<(String, Vec<String>), String>>,
    n: usize,
}

impl Tr<'_> {
    fn fresh(&mut self, code: String) -> String {
        self.n += 1;
        let v = format!("v{}", self.n);
        self.lines.push(format!("{v} = {code}"));
        v
    }

    /// A limit in microns, in deck units: to the nearest unit, half up (as deck-check and the reference flow's
    /// checker read a limit between grid steps).
    fn units(&self, um: f64) -> i64 {
        (um * self.per_um + 0.5).floor() as i64
    }

    /// One comparison or a range at the end of a form, as KLayout takes one: from `lo` up to but not at `hi`, in whole
    /// steps of a deck unit (`scale` of them to a micron, or to a square micron for an area).
    fn limits(&self, form: &str, nums: &[f64], scale: f64) -> Result<(String, String), String> {
        let w: Vec<&str> = form.split(' ').collect();
        let tail = w.len().saturating_sub(2 * nums.len());
        let (mut lo, mut hi): (Option<i64>, Option<i64>) = (None, None);
        for (k, v) in nums.iter().enumerate() {
            let (c, n) = (w.get(tail + 2 * k), w.get(tail + 2 * k + 1));
            let l = (v * scale + 0.5).floor() as i64;
            match (c.copied(), n.copied()) {
                (Some("<"), Some("n")) => hi = Some(l),
                (Some("<="), Some("n")) => hi = Some(l + 1),
                (Some(">"), Some("n")) => lo = Some(l + 1),
                (Some(">="), Some("n")) => lo = Some(l),
                (Some("=="), Some("n")) if nums.len() == 1 => (lo, hi) = (Some(l), Some(l + 1)),
                _ => return Err(format!("not translated: {form}")),
            }
        }
        if nums.is_empty() || nums.len() > 2 || (nums.len() == 2 && (lo.is_none() || hi.is_none())) || w[..tail].iter().any(|x| ["<", "<=", ">", ">=", "==", "n"].contains(x)) {
            return Err(format!("not translated: {form}"));
        }
        let p = |x: Option<i64>| x.map_or("None".to_string(), |v| v.to_string());
        Ok((p(lo), p(hi)))
    }

    fn num(&self, it: &Item) -> Option<f64> {
        match it {
            Item::Num(v) => Some(*v),
            Item::Var(n) => self.vars.get(n).copied(),
            _ => None,
        }
    }

    /// A named layer: local to the rule, drawn (declared), or derived at deck level; each written once.
    fn layer(&mut self, name: &str) -> Result<(String, Kind), String> {
        if let Some(toks) = self.locals.get(name).cloned() {
            if let Some(v) = self.local_done.get(name) {
                return v.clone();
            }
            let its = items(&toks, self.sy);
            let got = self.expr(&its).map(|(c, k)| (self.fresh(c), k));
            self.local_done.insert(name.to_string(), got.clone());
            return got;
        }
        if let Some(v) = self.done.get(name) {
            return v.clone();
        }
        // a deck-level layer sees no rule's local names, and the CONNECTs before its own place
        self.done.insert(name.to_string(), Err(format!("layer {name} reads itself")));
        let (locals, conn) = (std::mem::take(&mut self.locals), self.conn);
        self.conn = self.def_conn.get(name).copied().unwrap_or(conn);
        let got = if let Some(srcs) = self.map.get(name) {
            let s: Vec<String> = srcs.iter().map(|(l, dt)| format!("({l}, {})", dt.map_or(-1, i32::from))).collect();
            Ok((self.fresh(format!("inp([{}])", s.join(", "))), Kind::Region))
        } else if let Some(toks) = self.defs.get(name).cloned() {
            let its = items(&toks, self.sy);
            self.expr(&its).map(|(c, k)| (self.fresh(c), k))
        } else {
            Err(format!("layer {name} not found"))
        };
        (self.locals, self.conn) = (locals, conn);
        // each deck layer under its deck name, to look at one definition when the two tools differ
        if let Ok((v, _)) = &got {
            self.lines.push(format!("L[\"{}\"] = {v}", name.replace('\\', "\\\\").replace('"', "\\\"")));
        }
        self.done.insert(name.to_string(), got.clone());
        got
    }

    fn operand(&mut self, it: &Item) -> Result<(String, Kind), String> {
        match it {
            Item::Layer(n) => self.layer(n),
            // a layer whose name starts with a digit is written in quotes (deck-check reads it so)
            Item::Str(n) if self.is_layer(n) => self.layer(n),
            Item::Group(g) => self.expr(g).map(|(c, k)| (self.fresh(c), k)),
            _ => Err("an operand that is not a layer or a group".into()),
        }
    }

    /// The nets of the CONNECT statements seen here (after the last DISCONNECT among them), written once.
    fn nets_here(&mut self) -> Result<(String, Vec<String>), String> {
        let k = self.conn;
        if let Some(v) = self.nets.get(&k) {
            return v.clone();
        }
        self.nets.insert(k, Err("not translated: nets that read themselves".into()));
        let got = self.write_nets(k);
        self.nets.insert(k, got.clone());
        got
    }

    fn write_nets(&mut self, k: usize) -> Result<(String, Vec<String>), String> {
        let from = self.connects[..k].iter().rposition(Vec::is_empty).map_or(0, |i| i + 1);
        let (mut names, mut joins): (Vec<String>, Vec<(String, String)>) = (Vec::new(), Vec::new());
        for c in &self.connects[from..k] {
            match c.iter().position(|w| w == "BY") {
                Some(p) if p + 1 < c.len() => joins.extend(c[..p].iter().map(|a| (a.clone(), c[p + 1].clone()))),
                _ => joins.extend(c.windows(2).map(|w| (w[0].clone(), w[1].clone()))),
            }
            for w in c.iter().filter(|w| *w != "BY") {
                if !names.contains(w) {
                    names.push(w.clone());
                }
            }
        }
        // the connected layers are the deck's, never a rule's local names
        let locals = std::mem::take(&mut self.locals);
        let vs: Vec<_> = names.iter().map(|n| (n, self.layer(n))).collect();
        self.locals = locals;
        let mut of = Vec::new();
        for (n, v) in vs {
            match v {
                Ok((v, Kind::Region)) => of.push(format!("\"{n}\": {v}")),
                Ok(_) => return Err(format!("not translated: CONNECT of {n}, not a polygon layer")),
                Err(e) => return Err(format!("not translated: CONNECT of {n}: {e}")),
            }
        }
        let js: Vec<String> = joins.iter().map(|(a, b)| format!("(\"{a}\", \"{b}\")")).collect();
        Ok((self.fresh(format!("Nets({{{}}}, [{}])", of.join(", "), js.join(", "))), names))
    }

    /// The connected layer whose nets the shapes of an operand take, through the definitions that select or cut them.
    fn net_layer(&self, it: &Item, names: &[String]) -> Option<String> {
        let mut at = it.clone();
        for _ in 0..12 {
            if let Some(n) = net_source(&at, &|n| names.iter().any(|x| x == n)) {
                return Some(n);
            }
            let Item::Layer(n) = &at else { return None };
            at = Item::Group(items(self.locals.get(n).or_else(|| self.defs.get(n))?, self.sy));
        }
        None
    }

    fn is_layer(&self, n: &str) -> bool {
        self.locals.contains_key(n) || self.map.contains_key(n) || self.defs.contains_key(n)
    }

    /// One expression level; a form not written as it stands is tried again with each word that is a layer's name in
    /// other capitals read as that layer, as deck-check does ([`respelt`]).
    fn expr(&mut self, its: &[Item]) -> Result<(String, Kind), String> {
        let first = self.expr_as_spelt(its);
        if first.is_err() {
            if let Some(again) = respelt(its, &self.sy.layers) {
                // refused again below this level: that is the reason to report
                let at_this_level = format!("not translated: {}", level_form(&again));
                return self.expr_as_spelt(&again).or_else(|e| if e.starts_with(&at_this_level) { first } else { Err(e) });
            }
        }
        first
    }

    /// One expression level. The forms written, each with the KLayout operation it is:
    /// - `A AND B`, `A OR B`, `A NOT B`, `A XOR B`: the merged booleans `&`, `|`, `-`, `^`.
    /// - `A [NOT] INTERACT B`, `A [NOT] INSIDE B`, `A [NOT] OUTSIDE B`, `A [NOT] ENCLOSE B`: `interacting`,
    ///   `inside`, `outside`, `covering`, and their `not_` forms (polygons of A selected whole).
    /// - `SIZE A BY d`: `sized(d)` (its default corner mode, the one deck-check's sizing matches).
    /// - `EXT A < d`, `EXT A B < d`, `INT A < d`, `ENC A B < d`: `space_check`, `separation_check`, `width_check`,
    ///   `A.enclosed_check(B)`, Euclidean; with OPPOSITE the Projection metric (square across, projecting pairs
    ///   only). `<= d` only with OPPOSITE, as `< d + 1` (a projected distance is a whole number of units; a
    ///   Euclidean one need not be).
    /// - `AREA A cmp n [cmp n]`: `with_area`, in square deck units.
    /// - `[NOT] RECTANGLE A [ORTHOGONAL ONLY]`: `rects`, with sides (`cmp a [BY cmp b]`) `sided`; `[NOT] INSIDE CELL "p" WITH LAYER W`: `absent`;
    ///   `ANGLE A > a < b`: `with_angle`. Each at its arm.
    /// - edges (a polygon layer read as its boundary): `ANGLE A == n`, `LENGTH A cmp n [cmp n]`, `A COIN EDGE B`,
    ///   `A INSIDE EDGE B`, `A OUTSIDE EDGE B` and what `NOT` leaves of A; `EXPAND EDGE`: `extended`.
    /// - `HOLES A [cmp n]`: `holes`; `A WITH WIDTH cmp n [cmp n]`: `wide`, an opening by a square.
    fn expr_as_spelt(&mut self, its: &[Item]) -> Result<(String, Kind), String> {
        let quoted: Vec<Item> = its.iter().map(|i| match i {
            Item::Str(n) if self.is_layer(n) => Item::Layer(n.clone()),
            other => other.clone(),
        }).collect();
        // a number written as a sum or a product is that number
        let mut quoted: Vec<Item> = quoted
            .into_iter()
            .map(|i| if let Item::Group(g) = &i { constant(g, &|x| self.num(x)).map_or(i, Item::Num) } else { i })
            .collect();
        while let Some(k) = quoted.windows(3).position(|w| matches!(w, [Item::Num(_), Item::Sym(o), Item::Num(_)] if ["+", "-", "*", "/"].contains(&o.as_str()))) {
            let end = (k + 1..quoted.len()).step_by(2).take_while(|&j| matches!(quoted[j..], [Item::Sym(_), Item::Num(_), ..])).last().map_or(k, |j| j + 1);
            let Some(v) = constant(&quoted[k..=end], &|x| self.num(x)) else { break };
            quoted.splice(k..=end, [Item::Num(v)]);
        }
        // `A LENGTH == n` is `LENGTH A == n`
        if let [a @ (Item::Layer(_) | Item::Group(_)), Item::Words(w), Item::Cmp(_), ..] = &quoted[..] {
            if matches!(w.iter().map(String::as_str).collect::<Vec<_>>()[..], ["ANGLE" | "LENGTH" | "AREA"] | ["NOT", "LENGTH"]) {
                let (a, w) = (a.clone(), Item::Words(w.clone()));
                (quoted[0], quoted[1]) = (w, a);
            }
        }
        // the operation written first: `COIN OUTSIDE EDGE A B` is `A COIN OUTSIDE EDGE B`
        if let [Item::Words(w), Item::Layer(_) | Item::Group(_), Item::Layer(_) | Item::Group(_), ..] = &quoted[..] {
            let k = w.join(" ");
            let k = k.strip_prefix("NOT ").unwrap_or(&k);
            if ["COIN OUTSIDE EDGE", "COIN INSIDE EDGE", "ENCLOSE", "CUT", "WITH EDGE", "INSIDE", "OUTSIDE", "TOUCH", "OR EDGE", "COIN EDGE", "INTERACT"].contains(&k) {
                quoted.swap(0, 1);
            }
        }
        // EXPAND EDGE A IN BY n, OUT BY n: INSIDE, OUTSIDE
        if matches!(quoted.first(), Some(Item::Words(w)) if w.join(" ") == "EXPAND EDGE") {
            for i in &mut quoted {
                if let Item::Words(w) = i {
                    for x in w.iter_mut() {
                        match x.as_str() {
                            "IN" => *x = "INSIDE".into(),
                            "OUT" => *x = "OUTSIDE".into(),
                            _ => {}
                        }
                    }
                }
            }
        }
        let its = &quoted[..];
        let form = level_form(its);
        if form.contains("INTERSECTING ONLY") {
            return self.at_corners(its, &form);
        }
        // a measured layer's bare name in parentheses asks for its edges that are NOT measured, one in brackets for those that are
        if measurement(its).is_some() && its.iter().any(|i| bare_group(i) || matches!(i, Item::Bracket(_))) {
            return self.marked(its, &form);
        }
        let ops: Vec<&Item> = its.iter().filter(|i| matches!(i, Item::Layer(_) | Item::Group(_))).collect();
        let nums: Vec<f64> = its.iter().filter_map(|i| self.num(i)).collect();
        if its.iter().any(|i| matches!(i, Item::Var(_))) && nums.len() != its.iter().filter(|i| matches!(i, Item::Num(_) | Item::Var(_))).count() {
            return Err(format!("not translated: {form} (a variable with no value)"));
        }
        let region = |tr: &mut Self, i: usize| -> Result<String, String> {
            let (c, k) = tr.operand(ops[i])?;
            if k != Kind::Region {
                return Err(format!("not translated: {form} on a check's output"));
            }
            Ok(c)
        };
        // an edge layer, or the boundary of a polygon layer, edge by edge as it stands
        let edges = |tr: &mut Self, i: usize| -> Result<String, String> {
            let (c, k) = tr.operand(ops[i])?;
            if k == Kind::Pairs {
                return Err(format!("not translated: {form} on a check's output"));
            }
            Ok(tr.fresh(format!("edges_of({c})")))
        };
        let binary = |tr: &mut Self, op: &str| -> Result<(String, Kind), String> {
            let (a, b) = (region(tr, 0)?, region(tr, 1)?);
            Ok((format!("({a} {op} {b})"), Kind::Region))
        };
        // a polygon of a selection, EXTENTS or AREA: polygons that meet at a corner only are two, as deck-check
        // reads them (KLayout's own merge joins them, unless asked for minimum coherence)
        let select = |tr: &mut Self, m: &str| -> Result<(String, Kind), String> {
            let (a, b) = (region(tr, 0)?, region(tr, 1)?);
            Ok((format!("{a}.merged(True, 0).{m}({b})"), Kind::Region))
        };
        match form.as_str() {
            "L" | "COPY L" => self.operand(ops[0]),
            "L AND L" => binary(self, "&"),
            "L OR L" => binary(self, "|"),
            "L NOT L" => binary(self, "-"),
            "L XOR L" | "XOR L L" => binary(self, "^"),
            // INTERACT: overlapping, or sharing a length of edge; a point-touch only with SINGULAR ALSO (KLayout's
            // `interacting` takes point-touches in; the AND of two edge sets holds no part where they meet at a point)
            "L INTERACT L SINGULAR ALSO" => select(self, "interacting"),
            "L NOT INTERACT L SINGULAR ALSO" => select(self, "not_interacting"),
            "L INTERACT L" | "L NOT INTERACT L" => {
                let (a, b) = (region(self, 0)?, region(self, 1)?);
                let shared = self.fresh(format!("({a}.edges() & {b}.edges())"));
                let a = self.fresh(format!("{a}.merged(True, 0)"));
                Ok((if form.contains("NOT") {
                    format!("{a}.not_overlapping({b}).not_interacting({shared})")
                } else {
                    format!("({a}.overlapping({b}) + {a}.interacting({shared})).merged(True, 0)")
                }, Kind::Region))
            }
            f if f.starts_with("OR L L") && f.split(' ').skip(1).all(|t| t == "L") => {
                let mut vs = Vec::new();
                for i in 0..ops.len() {
                    vs.push(region(self, i)?);
                }
                Ok((format!("({})", vs.join(" | ")), Kind::Region))
            }
            // the box of each polygon, merged
            "EXTENTS L" => {
                let a = region(self, 0)?;
                Ok((format!("{a}.merged(True, 0).extents()"), Kind::Region))
            }
            // a square of side n at the middle of each polygon's box
            "EXTENTS L CENTERS n" => {
                let (a, side) = (region(self, 0)?, self.units(nums[0]));
                if side <= 0 {
                    return Err(format!("not translated: {form} (no size)"));
                }
                Ok((format!("centres({a}, {side})"), Kind::Region))
            }
            // the polygons with a hole
            "DONUT L" | "NOT DONUT L" => {
                let a = region(self, 0)?;
                let c = if form == "DONUT L" { ">" } else { "==" };
                Ok((format!("db.Region([p for p in {a}.merged(True, 0).each() if p.holes() {c} 0])"), Kind::Region))
            }
            // ANGLE > 0 < 90: the edges neither horizontal nor vertical
            "ANGLE L > n < n" if nums == [0.0, 90.0] => {
                let a = region(self, 0)?;
                Ok((format!("{a}.edges().with_angle(db.Edges.OrthoEdges, True)"), Kind::Edges))
            }
            // ANGLE > a < b with a, b of 0, 45, 90: the angle of an edge to the x axis, without its sign, where
            // KLayout's runs from -90 to 90; both ends left out
            "ANGLE L > n < n" if nums == [0.0, 45.0] || nums == [45.0, 90.0] => {
                let a = region(self, 0)?;
                let e = self.fresh(format!("{a}.edges()"));
                let (lo, hi) = (nums[0] as i64, nums[1] as i64);
                Ok((format!("({e}.with_angle({lo}, {hi}, False, False, False) + {e}.with_angle(-{hi}, -{lo}, False, False, False))"), Kind::Edges))
            }
            "ANGLE L == n" if [0.0, 45.0, 90.0].contains(&nums[0]) => {
                let e = edges(self, 0)?;
                Ok((if nums[0] == 45.0 { format!("{e}.with_angle(db.Edges.DiagonalEdges, False)") } else { format!("{e}.with_angle({}, False)", nums[0] as i64) }, Kind::Edges))
            }
            f if f.starts_with("LENGTH L ") || f.starts_with("NOT LENGTH L ") => {
                let (lo, hi) = self.limits(f, &nums, self.per_um)?;
                let e = edges(self, 0)?;
                Ok((format!("{e}.with_length({lo}, {hi}, {})", if f.starts_with("NOT") { "True" } else { "False" }), Kind::Edges))
            }
            // the whole edges of A on an edge of B over a run; with ENDPOINT also (only) those that meet one end to end
            // (deck-check does not run an end on the middle of an edge)
            "L TOUCH EDGE L" | "L NOT TOUCH EDGE L" | "L TOUCH EDGE L ENDPOINT ONLY" | "L TOUCH EDGE L ENDPOINT ALSO" | "L NOT TOUCH EDGE L ENDPOINT ALSO" => {
                let (a, b) = (edges(self, 0)?, edges(self, 1)?);
                let want = if form.starts_with("L NOT") { "False" } else { "True" };
                let ends = if form.ends_with("ONLY") { "\"only\"" } else if form.ends_with("ALSO") { "\"also\"" } else { "None" };
                Ok((format!("touching({a}, {b}, {want}, {ends})"), Kind::Edges))
            }
            "L OR EDGE L" => {
                let (a, b) = (edges(self, 0)?, edges(self, 1)?);
                Ok((format!("({a} + ({b} - {a}))"), Kind::Edges))
            }
            // the polygons of A with an edge of B on their boundary over a run
            "L WITH EDGE L" | "L NOT WITH EDGE L" => {
                let (a, b) = (region(self, 0)?, edges(self, 1)?);
                Ok((format!("with_edge({a}, {b}, {})", if form.starts_with("L NOT") { "False" } else { "True" }), Kind::Region))
            }
            // ... by the number of B's edges there
            f if f.starts_with("L WITH EDGE L ") || f.starts_with("L NOT WITH EDGE L ") => {
                let w: Vec<&str> = f.split(' ').filter(|x| !["L", "NOT", "WITH", "EDGE"].contains(x)).collect();
                let [c @ ("<" | "<=" | ">" | ">=" | "==" | "!="), "n"] = w[..] else { return Err(format!("not translated: {form}")) };
                let (a, b) = (region(self, 0)?, edges(self, 1)?);
                Ok((format!("edge_count({a}, {b}, \"{c}\", {}, {})", nums[0].round() as i64, if f.starts_with("L NOT") { "False" } else { "True" }), Kind::Region))
            }
            "FLATTEN L" | "PUSH L" => self.operand(ops[0]),
            f if f.starts_with("PUSH L LOCATE ") => self.operand(ops[0]),
            // partly inside: some area in common, not all
            "L CUT L" | "L NOT CUT L" => {
                let (a, b) = (region(self, 0)?, region(self, 1)?);
                let cut = self.fresh(format!("{a}.merged(True, 0).not_outside({b}).not_inside({b})"));
                Ok((if form == "L CUT L" { cut } else { format!("({a} - {cut})") }, Kind::Region))
            }
            f if f.starts_with("CONVEX EDGE L ") => {
                let c = self.convex(its).ok_or_else(|| format!("not translated: {form}"))?;
                // of an edge layer a free end is at angle 0: those that turn into another of the layer
                if let (e, Kind::Edges) = self.operand(ops[0])? {
                    if ["[(\">=\", 0.0)], [(\">\", 0.0)], [], [], [], []", "[(\">\", 0.0)], [(\">=\", 0.0)], [], [], [], []"].contains(&c.as_str()) {
                        return Ok((format!("turning({e})"), Kind::Edges));
                    }
                    return Err(format!("not translated: {form} (of an edge layer)"));
                }
                let a = region(self, 0)?;
                Ok((format!("convex({a}, {c})"), Kind::Edges))
            }
            // the polygons of A with so many others whose box's middle is so near theirs
            f if f.starts_with("WITH NEIGHBOR L ") => {
                let t: Vec<&str> = f.split(' ').skip(3).collect();
                let t = if t.first() == Some(&"L") { &t[1..] } else { &t[..] };
                let (t, apart) = match t {
                    [t @ .., "NOT", "CONNECTED"] => (t, true),
                    t => (t, false),
                };
                let [c, "n", "SPACE", near @ ("<" | "<="), "n", "CENTERS"] = t else { return Err(format!("not translated: {form}")) };
                let a = region(self, 0)?;
                let b = if ops.len() > 1 { region(self, 1)? } else { "None".into() };
                // twice the distance, to a thousandth of a unit, as deck-check takes it
                let lim = (2.0 * nums[1] * self.per_um * 1000.0).round() / 1000.0;
                // NOT CONNECTED: only those on another net
                let nets = if apart {
                    let (nets, names) = self.nets_here()?;
                    let of = |o: &Item| self.net_layer(o, &names).ok_or_else(|| format!("not translated: {form} (shapes whose nets are not known)"));
                    format!(", {nets}, \"{}\", \"{}\"", of(ops[0])?, of(ops[ops.len().min(2) - 1])?)
                } else {
                    String::new()
                };
                Ok((format!("neighbours({a}, {b}, \"{c}\", {}, \"{near}\", {lim:?}{nets})", nums[0].round() as i64), Kind::Region))
            }
            // the parts of A's edges on an edge of B; NOT: the rest
            "L COIN EDGE L" | "L NOT COIN EDGE L" => {
                let (a, b) = (edges(self, 0)?, edges(self, 1)?);
                Ok((format!("({a} {} {b})", if form.starts_with("L NOT") { "-" } else { "&" }), Kind::Edges))
            }
            // ... with B on the same side of the edge as A (INSIDE), or on the other (OUTSIDE)
            "L COIN INSIDE EDGE L" | "L NOT COIN INSIDE EDGE L" | "L COIN OUTSIDE EDGE L" | "L NOT COIN OUTSIDE EDGE L" => {
                let (a, b) = (edges(self, 0)?, edges(self, 1)?);
                let py = |b: bool| if b { "True" } else { "False" };
                Ok((format!("coin_side({a}, {b}, {}, {})", py(form.contains("INSIDE")), py(!form.starts_with("L NOT"))), Kind::Edges))
            }
            // the parts of A's edges with B on both sides, or on neither (one on B's boundary is neither; KLayout's
            // outside_part takes some of those in, so they are taken off by name). B merged: a seam between shapes as drawn is no
            // boundary. NOT: the rest
            "L INSIDE EDGE L" | "L NOT INSIDE EDGE L" | "L OUTSIDE EDGE L" | "L NOT OUTSIDE EDGE L" => {
                let (a, b) = (edges(self, 0)?, region(self, 1)?);
                let part = self.fresh(format!("{a}.inside_part({b}.merged())"));
                let part = if form.contains("INSIDE") { part } else { self.fresh(format!("(({a} - {part}) - edges_of({b}))")) };
                Ok((if form.starts_with("L NOT") { format!("({a} - {part})") } else { part }, Kind::Edges))
            }
            "EXPAND EDGE L BY n" => {
                let (e, d) = (edges(self, 0)?, self.units(nums[0]));
                Ok((format!("{e}.extended(0, 0, {d}, {d}, False)"), Kind::Region))
            }
            "EXPAND EDGE L OUTSIDE BY n" | "EXPAND EDGE L INSIDE BY n" | "EXPAND EDGE L INSIDE BY n OUTSIDE BY n"
            | "EXPAND EDGE L OUTSIDE BY n EXTEND BY n" | "EXPAND EDGE L INSIDE BY n EXTEND BY n"
            | "EXPAND EDGE L INSIDE BY n OUTSIDE BY n EXTEND BY n" | "EXPAND EDGE L OUTSIDE BY n CORNER FILL"
            | "EXPAND EDGE L INSIDE BY n CORNER FILL" | "EXPAND EDGE L INSIDE BY n OUTSIDE BY n CORNER FILL" => {
                let e = edges(self, 0)?;
                let mut by = nums.iter().map(|&n| self.units(n));
                let mut of = |w: &str| if form.contains(w) { by.next().unwrap_or(0) } else { 0 };
                let (i, o, x) = (of(" INSIDE "), of(" OUTSIDE "), of(" EXTEND "));
                if form.ends_with("FILL") {
                    return Ok((format!("filled({e}, {o}, {i})"), Kind::Region));
                }
                Ok((format!("{e}.extended({x}, {x}, {o}, {i}, False)"), Kind::Region))
            }
            // each hole filled; deck-check does not run a layer whose hole holds an island of it
            f if f == "HOLES L" || (f.starts_with("HOLES L ") && !nums.is_empty()) => {
                let (lo, hi) = if nums.is_empty() { ("None".into(), "None".into()) } else { self.limits(f, &nums, self.per_um * self.per_um)? };
                let a = region(self, 0)?;
                let h = self.fresh(format!("{a}.merged(True, 0).holes()"));
                Ok((if nums.is_empty() { h } else { format!("{h}.merged(True, 0).with_area({lo}, {hi}, False)") }, Kind::Region))
            }
            // the part at least (or under) so wide; `==`: the rectangles whose short side is n (deck-check runs no other
            // polygon holding a part that wide)
            "L WITH WIDTH == n" | "WITH WIDTH L == n" => {
                let a = region(self, 0)?;
                Ok((format!("short_side({a}, {})", self.units(nums[0])), Kind::Region))
            }
            f if (f.starts_with("L WITH WIDTH ") || f.starts_with("WITH WIDTH L ")) && !nums.is_empty() => {
                let (lo, hi) = self.limits(f, &nums, self.per_um)?;
                let a = region(self, 0)?;
                Ok((format!("wide({a}, {lo}, {hi})"), Kind::Region))
            }
            f if f.starts_with("L NOT WITH WIDTH ") && nums.len() == 1 && !f.contains("==") => {
                let (lo, hi) = self.limits(f, &nums, self.per_um)?;
                let a = region(self, 0)?;
                Ok((format!("({a}.merged(True, 0) - wide({a}, {lo}, {hi}))"), Kind::Region))
            }
            // INSIDE CELL "p" WITH LAYER W, W a drawn layer: as deck-check reads it, only where W is absent from the
            // layout, so that no cell qualifies: INSIDE CELL is empty, NOT INSIDE CELL all of A. With W present
            // deck-check does not run the rule and the script says so on its log (compare with `ran` given).
            "L INSIDE CELL s WITH LAYER L" | "L NOT INSIDE CELL s WITH LAYER L" => {
                let Item::Layer(w) = ops[1] else {
                    return Err(format!("not translated: {form} (a WITH LAYER expression)"));
                };
                if self.locals.contains_key(w) || !self.map.contains_key(w) {
                    return Err(format!("not translated: {form} ({w} is not a drawn layer)"));
                }
                let name = w.replace('\\', "\\\\").replace('"', "\\\"");
                let (a, b) = (region(self, 0)?, region(self, 1)?);
                let absent = self.fresh(format!("absent({b}, \"{name}\")"));
                Ok((if form.starts_with("L NOT") { format!("({a} if {absent} else db.Region())") } else { "db.Region()".into() }, Kind::Region))
            }
            // RECTANGLE: the polygons that are rectangles, at any angle unless ORTHOGONAL ONLY
            "RECTANGLE L" | "NOT RECTANGLE L" | "RECTANGLE L ORTHOGONAL ONLY" | "NOT RECTANGLE L ORTHOGONAL ONLY" => {
                let a = region(self, 0)?;
                let py = |b: bool| if b { "True" } else { "False" };
                Ok((format!("rects({a}, {}, {})", py(!form.starts_with("NOT")), py(form.ends_with("ORTHOGONAL ONLY"))), Kind::Region))
            }
            // with sides: one pair meets the first comparison, the other pair the second, whichever way the rectangle lies;
            // with one `==` alone, one pair meets it
            f if (f.starts_with("RECTANGLE L ") || f.starts_with("NOT RECTANGLE L ")) && !f.contains("ASPECT") => {
                let g = f.strip_prefix("NOT ").unwrap_or(f);
                let w: Vec<&str> = g.strip_suffix(" ORTHOGONAL ONLY").unwrap_or(g).split(' ').collect();
                let second = match w[..] {
                    ["RECTANGLE", "L", "==", "n"] => "None, 0".to_string(),
                    ["RECTANGLE", "L", "<" | "<=" | ">" | ">=" | "==", "n", "BY", c2 @ ("<" | "<=" | ">" | ">=" | "=="), "n"] => {
                        format!("\"{c2}\", {}", self.units(nums[1]))
                    }
                    _ => return Err(format!("not translated: {form}")),
                };
                let a = region(self, 0)?;
                let py = |b: bool| if b { "True" } else { "False" };
                Ok((format!("sided({a}, {}, {}, \"{}\", {}, {second})", py(!f.starts_with("NOT")), py(f.ends_with("ORTHOGONAL ONLY")), w[2], self.units(nums[0])), Kind::Region))
            }
            // the vertices off a grid of n deck steps
            "OFFGRID L n" => {
                let a = region(self, 0)?;
                if !self.precision || nums[0] < 1.0 || nums[0].fract() != 0.0 {
                    return Err(format!("not translated: {form} (grid)"));
                }
                Ok((format!("{a}.grid_check({0}, {0})", nums[0] as i64), Kind::Pairs))
            }
            // the polygons of A sharing a run of edge with B from outside, none of its area (deck-check does not run a polygon
            // that does both, nor a touch at a point)
            "L TOUCH L" | "TOUCH L L" | "L NOT TOUCH L" => {
                let (a, b) = (region(self, 0)?, region(self, 1)?);
                let on = self.fresh(format!("with_edge({a}, edges_of({b}), True).not_overlapping({b})"));
                Ok((if form == "L NOT TOUCH L" { format!("({a}.merged(True, 0) - {on})") } else { on }, Kind::Region))
            }
            // the polygons of A by the number of polygons of B met, touched or held
            f if ["L INTERACT L ", "L NOT INTERACT L ", "L TOUCH L ", "L NOT TOUCH L ", "L ENCLOSE L ", "L NOT ENCLOSE L "].iter().any(|h| f.starts_with(h)) => {
                let w: Vec<&str> = f.split(' ').filter(|x| !["L", "NOT"].contains(x)).collect();
                let (how, c, points) = match w[..] {
                    [how, c @ ("<" | "<=" | ">" | ">=" | "==" | "!="), "n"] => (how, c, false),
                    ["INTERACT", c @ ("<" | "<=" | ">" | ">=" | "=="), "n", "SINGULAR", "ALSO"] => ("INTERACT", c, true),
                    _ => return Err(format!("not translated: {form}")),
                };
                let (a, b) = (region(self, 0)?, region(self, 1)?);
                let want = if f.starts_with("L NOT") { "False" } else { "True" };
                let how = if points { "POINTS" } else { how };
                Ok((format!("counted({a}, {b}, \"{how}\", \"{c}\", {}, {want})", nums[0].round() as i64), Kind::Region))
            }
            "EXTENT" => Ok(("everything()".into(), Kind::Region)),
            "L INSIDE L" => select(self, "inside"),
            "L NOT INSIDE L" => select(self, "not_inside"),
            "L OUTSIDE L" => select(self, "outside"),
            "L NOT OUTSIDE L" => select(self, "not_outside"),
            // (KLayout's `covering` misses a polygon that holds one of B while another of B crosses its edge: only those inside
            // are given to it)
            "L ENCLOSE L" | "L NOT ENCLOSE L" => {
                let (a, b) = (region(self, 0)?, region(self, 1)?);
                let held = self.fresh(format!("{b}.merged(True, 0).inside({a})"));
                Ok((format!("{a}.merged(True, 0).{}({held})", if form == "L ENCLOSE L" { "covering" } else { "not_covering" }), Kind::Region))
            }
            // grown a step at a time, each step cut back to the other layer (deck-check runs it where a lies inside b)
            "SIZE L BY n INSIDE OF L STEP n" => {
                let (a, b) = (region(self, 0)?, region(self, 1)?);
                let (d, st) = (self.units(nums[0]), self.units(nums[1]));
                if d < 0 || st <= 0 {
                    return Err(format!("not translated: {form} (step)"));
                }
                Ok((format!("grown_inside({a}, {b}, {d}, {st})"), Kind::Region))
            }
            // the sides facing one way moved out or in
            f if ["GROW L ", "SHRINK L ", "L GROW ", "L SHRINK "].iter().any(|h| f.starts_with(h)) => {
                let w: Vec<&str> = f.split(' ').skip(2).collect();
                let mut by = [None; 4];
                for (c, n) in w.chunks(3).zip(&nums) {
                    let at = ["LEFT", "BOTTOM", "RIGHT", "TOP"].iter().position(|s| *s == c[0]);
                    let (["BY", "n"], Some(k), true) = (&c[1..], at, *n >= 0.0) else { return Err(format!("not translated: {form}")) };
                    if by[k].replace(self.units(*n)).is_some() {
                        return Err(format!("not translated: {form}"));
                    }
                }
                let [l, b, r, t] = by.map(|d| d.unwrap_or(0));
                let a = region(self, 0)?;
                Ok((format!("sides_moved({a}, {}, {l}, {b}, {r}, {t})", if f.contains("GROW") { "True" } else { "False" }), Kind::Region))
            }
            // TRUNCATE acts on acute corners only, and deck-check does not run it on angled shapes. UNDEROVER: in, then out
            f if f.starts_with("SIZE L BY ") || f.starts_with("L SIZE BY ") => {
                let w: Vec<&str> = f.split(' ').skip(3).collect();
                let (neg, w) = if w.first() == Some(&"-") { (true, &w[1..]) } else { (false, &w[..]) };
                let d = self.units(nums.first().copied().unwrap_or(0.0)) * if neg { -1 } else { 1 };
                let w = if let ["n", "TRUNCATE", "n", r @ ..] = w { r } else if let ["n", r @ ..] = w { r } else { return Err(format!("not translated: {form}")) };
                let steps = match w {
                    [] => format!(".sized({d})"),
                    ["UNDEROVER"] if !neg => format!(".sized({}).sized({d})", -d),
                    ["OVERUNDER"] if !neg => format!(".sized({d}).sized({})", -d),
                    _ => return Err(format!("not translated: {form}")),
                };
                let a = region(self, 0)?;
                Ok((format!("{a}{steps}"), Kind::Region))
            }
            f if f.starts_with("AREA L ") || f.starts_with("NOT AREA L ") => {
                let (lo, hi) = self.limits(f, &nums, self.per_um * self.per_um)?;
                let a = region(self, 0)?;
                Ok((format!("{a}.merged(True, 0).with_area({lo}, {hi}, {})", if f.starts_with("NOT") { "True" } else { "False" }), Kind::Region))
            }
            // a strip w wide in the middle between the two edges of each pair, whose shared run may have limits
            f if f.starts_with("INT L ") && f.contains(" n OPPOSITE REGION CENTERLINE n") && nums.len() >= 2 => {
                let plain = f.replacen(" REGION CENTERLINE n", "", 1);
                let (plain, run) = plain.split_once(" PROJ ").map_or((plain.as_str(), None), |(p, r)| (p, Some(r)));
                let plain = plain.strip_suffix(" PARA ONLY").unwrap_or(plain);
                let (lo, hi) = match run {
                    Some(r) => self.limits(r, &nums[2..], self.per_um)?,
                    None if nums.len() == 2 => ("None".into(), "None".into()),
                    None => return Err(format!("not translated: {form}")),
                };
                let (pairs, _) = self.check(plain, &ops, &nums[..1]).unwrap_or_else(|| Err(format!("not translated: {form}")))?;
                Ok((format!("strips({pairs}, {}, {lo}, {hi})", self.units(nums[1])), Kind::Region))
            }
            // the pairs between two distances, square across, that share a run at least so long
            "EXT L L >= n <= n OPPOSITE PROJ >= n" => {
                let (pairs, kind) = self.check("EXT L L <= n OPPOSITE", &ops, &nums[1..2]).unwrap_or_else(|| Err(format!("not translated: {form}")))?;
                Ok((format!("longer_run({pairs}.with_distance({}, {}, False), {})", self.units(nums[0]).max(1), self.units(nums[1]) + 1, self.units(nums[2])), kind))
            }
            // the pairs square across whose shared run is within limits (they are parallel already)
            f if (f.starts_with("EXT L ") || f.starts_with("INT L ")) && f.contains(" OPPOSITE") && f.contains(" PROJ ") && !f.contains(" NOT PROJ ") => {
                let refuse = || Err(format!("not translated: {form}"));
                let Some((plain, run)) = f.split_once(" PROJ ") else { return refuse() };
                let plain = plain.strip_suffix(" PARA ONLY").unwrap_or(plain);
                let k = run.split(' ').filter(|x| *x == "n").count();
                if run.split(' ').count() != 2 * k || k >= nums.len() {
                    return refuse();
                }
                let (first, last) = nums.split_at(nums.len() - k);
                let (lo, hi) = self.limits(run, last, self.per_um)?;
                let (pairs, kind) = self.check(plain, &ops, first).unwrap_or_else(refuse)?;
                let (pairs, end) = pairs.strip_suffix(".polygons()").map_or((&pairs[..], ""), |p| (p, ".polygons()"));
                Ok((format!("longer_run({pairs}, {lo}, {hi}){end}"), kind))
            }
            f => self.check(f, &ops, &nums).unwrap_or_else(|| Err(format!("not translated: {form}"))),
        }
    }

    /// `EXT|INT A < n ABUT == 90 INTERSECTING ONLY`: the square corners themselves, EXT the inner ones (open to the outside), INT
    /// the outer ones. `[A]` gives the two edge ends at each, no longer than n; REGION EXTENTS the square between them, REGION
    /// the triangle.
    fn at_corners(&mut self, its: &[Item], form: &str) -> Result<(String, Kind), String> {
        let refuse = || Err(format!("not translated: {form}"));
        let has = |w: &str| form.split(' ').any(|x| x == w);
        let spelt = form.replace("INTERSECTING ONLY ABUT == n", "ABUT == n INTERSECTING ONLY");
        let t: Vec<&str> = spelt.split(' ').filter(|x| !["REGION", "EXTENTS"].contains(x)).collect();
        let [kind @ ("EXT" | "INT"), of @ ("L" | "[..]"), "<" | "<=", "n", "ABUT", "==", "n", "INTERSECTING", "ONLY"] = t[..] else { return refuse() };
        let nums: Vec<f64> = its.iter().filter_map(|i| self.num(i)).collect();
        let what = match (of == "[..]", has("REGION"), has("EXTENTS")) {
            (true, false, false) => "ends",
            (false, true, true) => "squares",
            (false, true, false) => "triangles",
            (false, false, false) => "corners",
            _ => return refuse(),
        };
        if nums.len() != 2 || nums[1] != 90.0 {
            return refuse();
        }
        let a = match its.iter().find(|i| matches!(i, Item::Layer(_) | Item::Group(_) | Item::Bracket(_))) {
            Some(Item::Group(g) | Item::Bracket(g)) => self.expr(g).map(|(c, k)| (self.fresh(c), k))?,
            Some(o) => self.operand(o)?,
            None => return refuse(),
        };
        let (a, Kind::Region) = a else { return Err(format!("not translated: {form} (on an edge layer)")) };
        let kind_out = match what {
            "ends" => Kind::Edges,
            "corners" => Kind::Pairs,
            _ => Kind::Region,
        };
        Ok((format!("at_corners({a}, \"{kind}\", {}, \"{what}\")", self.units(nums[0]).max(1)), kind_out))
    }

    /// EXT, INT or ENC with one operand marked, giving edges of that operand: `[A]` the measured parts, `(A)` the rest. With
    /// OPPOSITE only, one limit, and the options deck-check reads for it.
    fn marked(&mut self, its: &[Item], form: &str) -> Result<(String, Kind), String> {
        let refuse = |why: &str| Err(format!("not translated: {form} ({why})"));
        let (kind, ops) = measurement(its).expect("the caller checked");
        let (_, opts) = check_head(its).expect("a measurement has a comparison");
        let on: Vec<usize> = (0..ops.len()).filter(|&k| bare_group(ops[k]) || matches!(ops[k], Item::Bracket(_))).collect();
        let [target] = on[..] else { return refuse("both operands marked") };
        let mut opts = opts;
        // [NOT] CONNECTED: only pairs whose two shapes are on one net (NOT: on two)
        let mut of_nets = String::new();
        if let Some(k) = opts.iter().position(|o| o == "CONNECTED").filter(|_| kind == "EXT") {
            let not = k > 0 && opts[k - 1] == "NOT";
            opts.drain(k - usize::from(not)..=k);
            let (nets, names) = self.nets_here()?;
            let mut of = Vec::new();
            for o in [ops[0], ops[ops.len() - 1]] {
                let o = if let Item::Bracket(g) = o { Item::Group(g.clone()) } else { o.clone() };
                let Some(n) = self.net_layer(&o, &names) else { return refuse("shapes whose nets are not known") };
                of.push(n);
            }
            of_nets = format!(", nets=({nets}, \"{}\", \"{}\", {})", of[0], of[1], if not { "False" } else { "True" });
        }
        // ENC under a limit without OPPOSITE: to the nearest point (`<=` has no counterpart: the distance is no whole number)
        let near = kind == "ENC" && !opts.iter().any(|o| o == "OPPOSITE");
        if near && (its.iter().any(|i| matches!(i, Item::Cmp(c) if c != "<")) || opts.iter().any(|o| o != "ABUT < 90")) || !near && !opts.iter().any(|o| o == "OPPOSITE") {
            return refuse("marked, without OPPOSITE");
        }
        // a least shared run
        let mut run = None;
        if let Some(k) = opts.iter().position(|o| o.starts_with("PROJ >= ")) {
            run = opts.remove(k)["PROJ >= ".len()..].parse::<f64>().ok().map(|v| self.units(v));
            if run.is_none() {
                return refuse("marked, the limit of PROJ");
            }
        }
        if let Some(o) = opts.iter().find(|o| !["OPPOSITE", "SYMMETRIC", "MEASURE", "ALL", "ABUT > 0 < 90", "ABUT < 90", "ABUT == 0"].contains(&o.as_str())) {
            return refuse(&format!("marked, option {o}"));
        }
        // the distances: under d, and at least `lo`
        let (mut lo, mut d) = (0, None);
        let mut at = its.iter().position(|i| matches!(i, Item::Cmp(_))).expect("check_head found one");
        while let Some(Item::Cmp(c)) = its.get(at) {
            let Some(n) = its.get(at + 1).and_then(|i| self.num(i)).map(|n| self.units(n)) else { return refuse("the limit") };
            match c.as_str() {
                "<" => d = Some(n),
                "<=" => d = Some(n + 1),
                ">" => lo = n + 1,
                ">=" => lo = n,
                "==" => (lo, d) = (n, Some(n + 1)),
                _ => return refuse("the comparison"),
            }
            at += 2;
        }
        let Some(d) = d else { return refuse("no upper limit") };
        // a bracket first in EXT or INT is measured by the path of the pairs themselves, which takes no edges at distance 0
        let pairs_path = kind != "ENC" && matches!(ops[0], Item::Bracket(_)) && !opts.iter().any(|o| o == "ABUT == 0" || o == "ABUT > 0 < 90");
        let every = pairs_path && opts.iter().any(|o| o == "MEASURE");
        let abut = !pairs_path && lo <= 0 && opts.iter().any(|o| o == "ABUT < 90" || o == "ABUT == 0");
        let mut vs = Vec::new();
        for o in &ops {
            let (v, k) = match o {
                Item::Group(g) | Item::Bracket(g) => self.expr(g).map(|(c, k)| (self.fresh(c), k))?,
                o => self.operand(o)?,
            };
            if k == Kind::Pairs {
                return refuse("on a check's output");
            }
            vs.push(v);
        }
        let py = |b: bool| if b { "True" } else { "False" };
        Ok((
            format!(
                "measured(\"{kind}\", {}, {}, {target}, {}, {d}, {}, {}, {}{}{}{of_nets})",
                vs[0],
                vs.get(1).map_or("None", |v| v),
                py(bare_group(ops[target])),
                if lo > 0 { lo.to_string() } else { "None".into() },
                py(abut),
                py(every),
                run.map_or(String::new(), |r| format!(", {r}")),
                if near { ", near=True" } else { "" }
            ),
            Kind::Edges,
        ))
    }

    /// The constraints of CONVEX EDGE as Python lists: the two angles, the two neighbours' lengths, the edge's own, the number
    /// of convex ends.
    fn convex(&self, its: &[Item]) -> Option<String> {
        let at = its.iter().position(|i| matches!(i, Item::Layer(_) | Item::Group(_)))? + 1;
        let mut by: HashMap<String, Vec<String>> = HashMap::new();
        let mut key = "COUNT".to_string();
        let mut i = at;
        while i < its.len() {
            match (&its[i], its.get(i + 1).and_then(|x| self.num(x))) {
                (Item::Words(w), _) => {
                    key = w.join(" ");
                    if !["ANGLE1", "ANGLE2", "LENGTH1", "LENGTH2", "WITH LENGTH"].contains(&key.as_str()) {
                        return None;
                    }
                    i += 1;
                }
                (Item::Cmp(c), Some(v)) if ["<", "<=", ">", ">=", "=="].contains(&c.as_str()) => {
                    let v = if key.contains("LENGTH") { self.units(v).to_string() } else { format!("{v:?}") };
                    by.entry(key.clone()).or_default().push(format!("(\"{c}\", {v})"));
                    i += 2;
                }
                _ => return None,
            }
        }
        let has = |k: &str| by.contains_key(k);
        let ends = ["ANGLE1", "ANGLE2", "LENGTH1", "LENGTH2"].iter().any(|k| has(k));
        if has("COUNT") == (has("ANGLE1") || has("ANGLE2")) || (has("COUNT") && ends) {
            return None;
        }
        let l = |k: &str| format!("[{}]", by.get(k).map_or(String::new(), |v| v.join(", ")));
        Some(["ANGLE1", "ANGLE2", "LENGTH1", "LENGTH2", "WITH LENGTH", "COUNT"].map(l).join(", "))
    }

    /// The EXT / INT / ENC checks listed at [`Self::expr`]; `None` for any other form. The options read, as deck-check
    /// reads them on orthogonal shapes (where two touching edges meet at 0 or 90 degrees only):
    /// - `OPPOSITE`: the Projection metric.
    /// - `ABUT < a` (0 < a <= 90): pairs of abutting edges (distance 0, along a length) taken in; `ABUT > 0 < a`:
    ///   none taken in, the check without ABUT. `SINGULAR`: corner point-touches taken in too, with ABUT only.
    ///   KLayout's zero-distance mode says the same: a check measures only edges that face each other, and a pair
    ///   at distance 0 is kept never, when the edges share more than a point (`Overlapping`), or when they share any
    ///   point (`Touching`; its other case, an end on the other edge's line, is a perpendicular pair on orthogonal
    ///   shapes, which does not face).
    /// - `SYMMETRIC` without `EXTENDED`: how an extension is shared, so with none it changes nothing.
    /// - `INSIDE ALSO` (ENC): the pairs found without it.
    /// - `MEASURE ALL` (EXT or INT of two layers): shape by shape, nothing between in the way: shielding off.
    /// - `== d`, with OPPOSITE: the pairs under `d + 1` less those not `d` apart, measured through anything (a nearer
    ///   edge does not hide a pair at exactly d).
    /// - `EXTENDED SYMMETRIC v`, with OPPOSITE: both edges longer by v / 2 at each end before they are paired; and an edge
    ///   layer as an operand, with OPPOSITE: `facing`, on the edges themselves, measured through anything.
    /// - `REGION`, with OPPOSITE: the area between each pair over the run they share, measured through anything too. `SPACE` (EXT of one layer): only
    ///   pairs between two polygons; `NOTCH`: only pairs within one.
    ///
    /// EXT of two layers without MEASURE ALL is three parts, as deck-check reads it: the pairs between the edge parts
    /// of each layer that the other leaves open on their outer side (an edge buried in the other layer, as at a
    /// stitch, faces metal and no space), which are the parts of its edges on the boundary of the union of the two;
    /// with ABUT, the pairs abutting along an edge; with SINGULAR (and no OPPOSITE: a corner touch does not
    /// project), the points where the two meet at a corner only (`kisses`).
    ///
    /// ENC (A inside B) takes in at distance 0, with ABUT, an edge of A on B's edge from inside (KLayout's overlapping
    /// mode), and with SINGULAR the points where A meets the outside of B at a corner only. KLayout's touching mode
    /// would also take in two collinear edges meeting end to end (A beside B, its edge in line with B's).
    fn check(&mut self, f: &str, ops: &[&Item], nums: &[f64]) -> Option<Result<(String, Kind), String>> {
        // [NOT] CONNECTED: of the pairs of the check without it, those whose two shapes are on one net (NOT: on two)
        if f.starts_with("EXT ") && f.contains(" CONNECTED") {
            let not = f.contains(" NOT CONNECTED");
            let plain = f.replacen(if not { " NOT CONNECTED" } else { " CONNECTED" }, "", 1);
            if plain.contains("CONNECTED") || plain.contains("SPACE") || plain.contains("NOTCH") {
                return Some(Err(format!("not translated: {f} (option CONNECTED)")));
            }
            let (pairs, kind) = match self.check(&plain, ops, nums)? {
                Ok(v) => v,
                Err(e) => return Some(Err(e.replacen(&plain, f, 1))),
            };
            let (nets, names) = match self.nets_here() {
                Ok(v) => v,
                Err(e) => return Some(Err(e)),
            };
            let (Some(a), Some(b)) = (self.net_layer(ops[0], &names), self.net_layer(ops[ops.len() - 1], &names)) else {
                return Some(Err(format!("not translated: {f} (shapes whose nets are not known)")));
            };
            // the region of a pair is made of those kept
            let (pairs, end) = pairs.strip_suffix(".polygons()").map_or((&pairs[..], ""), |p| (p, ".polygons()"));
            return Some(Ok((format!("{nets}.pairs({pairs}, \"{a}\", \"{b}\", {}){end}", if not { "False" } else { "True" }), kind)));
        }
        let (head, opts) = [" < n", " <= n", " == n"]
            .iter()
            .filter_map(|c| f.split_once(c).map(|(h, o)| (h.len(), format!("{h}{c}"), o.trim().to_string())))
            .min()
            .map(|(_, h, o)| (h, o))?;
        let equal = head.ends_with(" == n");
        let base = head.trim_end_matches(" <= n").trim_end_matches(" < n").trim_end_matches(" == n");
        let call = match base {
            "EXT L" if opts.split(' ').any(|o| o == "SPACE") => "isolated_check",
            "EXT L" if opts.split(' ').any(|o| o == "NOTCH") => "notch_check",
            "EXT L" => "space_check",
            "INT L" => "width_check",
            "EXT L L" => "separation_check",
            "INT L L" | "L INT L" => "overlap_check",
            "ENC L L" | "L ENC L" => "enclosed_check",
            _ => return None,
        };
        let refuse = |why: &str| Some(Err(format!("not translated: {f} ({why})")));
        let incl = head.ends_with("<= n");
        let w: Vec<&str> = opts.split(' ').filter(|x| !x.is_empty()).collect();
        let n_at = |k: usize| nums.get(k).copied();
        let (mut opposite, mut abut, mut singular, mut extended, mut all, mut area) = (false, false, false, false, false, false);
        let (mut widen, mut symmetric) = (None, false);
        let (mut i, mut k) = (0, 1);
        while i < w.len() {
            match &w[i..] {
                ["OPPOSITE", ..] => opposite = true,
                ["SINGULAR", ..] => singular = true,
                ["SYMMETRIC", "n", ..] | ["EXTENDED", "SYMMETRIC", "n", ..] if extended || w[i] == "EXTENDED" => {
                    let Some(v) = n_at(k) else { return refuse("EXTENDED") };
                    widen = Some(self.units(v) / 2);
                    (extended, symmetric) = (true, true);
                    (i, k) = (i + usize::from(w[i] == "EXTENDED") + 1, k + 1);
                }
                ["SYMMETRIC", ..] => symmetric = true,
                ["SPACE", ..] if call == "isolated_check" => {}
                ["NOTCH", ..] if call == "notch_check" => {}
                ["REGION", ..] => area = true,
                // what it adds is not public, so deck-check gives the pairs found without it, and does not run a rule that has
                // none and a shape partly outside (ENC) or layers that overlap (EXT)
                ["INSIDE", "ALSO", ..] if ["enclosed_check", "separation_check"].contains(&call) => i += 1,
                ["EXTENDED", ..] => extended = true,
                ["MEASURE", "ALL", ..] => {
                    all = true;
                    i += 1;
                }
                ["ABUT", "<", "n", ..] => {
                    if !n_at(k).is_some_and(|a| a > 0.0 && a <= 90.0) {
                        return refuse("ABUT limit");
                    }
                    abut = true;
                    (i, k) = (i + 2, k + 1);
                }
                ["ABUT", ">", "n", "<", "n", ..] => {
                    let (Some(lo), Some(hi)) = (n_at(k), n_at(k + 1)) else { return refuse("ABUT limits") };
                    if lo != 0.0 || hi <= 0.0 || hi > 90.0 {
                        return refuse("ABUT limits");
                    }
                    (i, k) = (i + 4, k + 2);
                }
                [o, ..] => return refuse(&format!("option {o}")),
                [] => unreachable!("i < w.len()"),
            }
            i += 1;
        }
        if extended && (!symmetric || widen.is_none() || !opposite || area || !["space_check", "separation_check"].contains(&call)) {
            return refuse("EXTENDED");
        }
        if all && call != "separation_check" && !(call == "overlap_check" && opposite) {
            return refuse("MEASURE ALL");
        }
        // at exactly n the pairs are those square across (deck-check does not run a layout with a corner pair at n)
        if equal && w == ["REGION"] {
            opposite = true;
        }
        // (without OPPOSITE the region of a pair is settled only in part: deck-check runs what does not depend on the rest)
        if equal && (!opposite || self.units(nums[0]) <= 0) {
            return refuse("== without OPPOSITE");
        }
        let zero = match (abut, singular) {
            // INT of two layers with OPPOSITE: deck-check measures no pair at distance 0 (shapes that only abut)
            _ if call == "overlap_check" && opposite => "NeverIncludeZeroDistance",
            (false, false) => "NeverIncludeZeroDistance",
            (true, false) => "IncludeZeroDistanceWhenOverlapping",
            (true, true) => "IncludeZeroDistanceWhenTouching",
            // the corner point-touches alone: one layer has no abutting edges to tell apart; of two they are added below
            (false, true) if ["space_check", "width_check"].contains(&call) => "IncludeZeroDistanceWhenTouching",
            (false, true) if call == "separation_check" => "NeverIncludeZeroDistance",
            (false, true) => return refuse("SINGULAR without ABUT"),
        };
        if incl && !opposite {
            return refuse("<= with the Euclidean metric");
        }
        if k != nums.len() {
            return refuse("numbers");
        }
        let d = self.units(nums[0]) + i64::from(incl || equal);
        // what is kept of the pairs, and what is given of them
        let end = format!("{}{}", if equal { format!(".with_distance({}, False)", d - 1) } else { String::new() }, if area { ".polygons()" } else { "" });
        let kind = if area { Kind::Region } else { Kind::Pairs };
        let metric = if opposite { "db.Region.Projection" } else { "db.Region.Euclidian" };
        let (mut vs, mut of_edges) = (Vec::new(), false);
        for o in ops {
            match self.operand(o) {
                Ok((c, Kind::Region)) => vs.push(c),
                Ok((c, Kind::Edges)) if opposite && ["space_check", "width_check", "separation_check", "overlap_check"].contains(&call) => {
                    of_edges = true;
                    vs.push(c);
                }
                // ENC square across, and EXT to the nearest points: on the edges as they stand
                Ok((c, Kind::Edges)) if !area && !singular && !equal && !extended && ((call == "enclosed_check" && opposite) || (["space_check", "separation_check"].contains(&call) && !opposite)) => {
                    of_edges = true;
                    vs.push(c);
                }
                Ok((_, Kind::Edges)) => return refuse("on an edge layer"),
                Ok(_) => return refuse("on a check's output"),
                Err(e) => return Some(Err(e)),
            }
        }
        if of_edges && call == "enclosed_check" {
            return Some(Ok((format!("inside_edges({}, {}, {d}, {})", vs[0], vs[1], if abut { "True" } else { "False" }), kind)));
        }
        if of_edges && !opposite {
            let b = vs.get(1).map_or(String::new(), |b| format!("edges_of({b}), "));
            return Some(Ok((format!("apart(edges_of({}).{call}({b}{d}, metrics={metric}, zero_distance_mode=db.Region.{zero}), {}, {})", vs[0], vs[0], vs[vs.len() - 1]), kind)));
        }
        if of_edges || widen.is_some() {
            let every = if all { "True" } else { "False" };
            return Some(Ok((
                format!("facing(\"{call}\", {}, {}, {d}, {}, {every}){end}", vs[0], vs.get(1).map_or("None", |v| v), widen.unwrap_or(0)),
                kind,
            )));
        }
        if call == "separation_check" && !all {
            let (a, b) = (vs[0].clone(), vs[1].clone());
            let u = self.fresh(format!("({a} | {b})"));
            let ea = self.fresh(format!("({a}.edges() & {u}.edges())"));
            let eb = self.fresh(format!("({b}.edges() & {u}.edges())"));
            // (a check between edge layers shields nothing)
            let mut parts = vec![format!("{ea}.separation_check({eb}, {d}, metrics={metric}, zero_distance_mode=db.Region.NeverIncludeZeroDistance)")];
            if abut {
                parts.push(format!(
                    "{a}.separation_check({b}, 1, metrics=db.Region.Euclidian, shielded=False, zero_distance_mode=db.Region.IncludeZeroDistanceWhenOverlapping)"
                ));
            }
            if singular && !opposite {
                parts.push(format!("kisses({a}, {b})"));
            }
            // to the nearest points: not two corners joined through the solid of the two layers
            let pairs = parts.join(" + ");
            return Some(Ok((if opposite { format!("({pairs}){end}") } else { format!("apart({pairs}, {a}, {b}){end}") }, kind)));
        }
        if call == "enclosed_check" && singular && !opposite {
            let (a, b) = (vs[0].clone(), vs[1].clone());
            let outside = self.fresh(format!("(db.Region({a}.bbox().enlarged(2, 2)) - {b})"));
            return Some(Ok((
                format!(
                    "({a}.enclosed_check({b}, {d}, metrics={metric}, shielded=True, zero_distance_mode=db.Region.IncludeZeroDistanceWhenOverlapping) + kisses({a}, {outside}))"
                ),
                Kind::Pairs,
            )));
        }
        let through = all || equal || area || call == "overlap_check";
        let other = match vs.get(1) {
            Some(b) if through => format!("{b}.merged(True, 0), "),
            Some(b) => format!("{b}, "),
            None => String::new(),
        };
        let shielded = if through { "False" } else { "True" };
        // INT of two layers: only across an overlap of the two (with OPPOSITE deck-check keeps every pair)
        if call == "overlap_check" && !opposite {
            let (a, b) = (vs[0].clone(), vs[1].clone());
            return Some(Ok((
                format!(
                    "across({a}.merged(True, 0).overlap_check({other}{d}, metrics={metric}, shielded=False, zero_distance_mode=db.Region.{zero}), {a}, {b}){end}"
                ),
                kind,
            )));
        }
        if call == "separation_check" && !opposite {
            let (a, b) = (vs[0].clone(), vs[1].clone());
            return Some(Ok((
                format!("apart({a}.merged(True, 0).separation_check({other}{d}, metrics={metric}, shielded=False, zero_distance_mode=db.Region.{zero}){}, {a}, {b}, {d}){end}", if singular && !abut { format!(" + kisses({a}, {b})") } else { String::new() }),
                kind,
            )));
        }
        Some(Ok((
            format!(
                "{}.{call}({other}{d}, metrics={metric}, shielded={shielded}, zero_distance_mode=db.Region.{zero}){end}",
                // with shielding off, or between polygons only, KLayout takes the shapes as drawn: merged first
                if call == "isolated_check" || call == "notch_check" || through { format!("{}.merged(True, 0)", vs[0]) } else { vs[0].clone() }
            ),
            kind,
        )))
    }
}

const PRELUDE: &str = r#"from bisect import bisect_left
from math import atan2, ceil, degrees, gcd, sqrt

import klayout.db as db

ly = db.Layout()
ly.read(gds)  # noqa: F821  (-rd gds=...)
try:
    want_top = top  # noqa: F821
except NameError:
    want_top = ""
cell = ly.cell(want_top) if want_top else ly.top_cell()
# the layout brought to the deck's grid, as deck-check brings it
k = ly.dbu * PREC
if abs(k - round(k)) > 1e-6 or round(k) < 1:
    raise SystemExit(f"layout grid {ly.dbu} um is not a whole number of deck steps")
k = int(round(k))
T = db.ICplxTrans(k)


def inp(srcs):
    r = db.Region()
    for li in ly.layer_indexes():
        i = ly.get_info(li)
        if any(i.layer == l and (dt < 0 or i.datatype == dt) for l, dt in srcs):
            r.insert(cell.begin_shapes_rec(li))
    return r.transformed(T) if k != 1 else r


L = {}
outf = open(out, "w")  # noqa: F821  (-rd out=...)


def box(rule, b):
    outf.write(f"{rule}\t{b.left / PREC}\t{b.bottom / PREC}\t{b.right / PREC}\t{b.top / PREC}\n")


def kisses(a, b):
    """The points where a and b meet at a corner only: a fills one quadrant around the point, b the opposite one,
    and neither fills the other two. The candidates are the collinear pairs touching at a point."""
    a, b = a.merged(), b.merged()
    out, seen = db.EdgePairs(), set()
    near = a.separation_check(b, 1, metrics=db.Region.Euclidian, shielded=False,
                              zero_distance_mode=db.Region.IncludeZeroDistanceWhenCollinearAndTouching)

    def fills(m, p, q):
        return not (m & db.Region(db.Box(p.x, p.y, p.x + q[0], p.y + q[1]))).is_empty()

    for ep in near.each():
        for p in (ep.first.p1, ep.first.p2):
            if p not in (ep.second.p1, ep.second.p2) or (p.x, p.y) in seen:
                continue
            for qa, qb, o1, o2 in (((1, 1), (-1, -1), (-1, 1), (1, -1)), ((-1, 1), (1, -1), (1, 1), (-1, -1))):
                diag = (fills(a, p, qa) and fills(b, p, qb)) or (fills(a, p, qb) and fills(b, p, qa))
                off = fills(a, p, o1) or fills(a, p, o2) or fills(b, p, o1) or fills(b, p, o2)
                if diag and not off:
                    seen.add((p.x, p.y))
                    out.insert(db.EdgePair(db.Edge(p, p), db.Edge(p, p)))
                    break
    return out


def edges_of(x):
    """The edges of a layer: the boundary of a polygon layer, or an edge layer, each edge as it stands."""
    e = x.merged(True, 0).edges() if isinstance(x, db.Region) else x.dup()
    e.merged_semantics = False
    return e


def by_way(e):
    """The edges of e by the direction they run in."""
    out = {}
    for x in e.each():
        d = x.d()
        k = ((d.x > 0) - (d.x < 0), (d.y > 0) - (d.y < 0))
        if k not in out:
            out[k] = db.Edges()
            out[k].merged_semantics = False
        out[k].insert(x)
    return out


def open_edges(e, m, whole):
    """The parts of e with no m on their outer side; whole: each edge open anywhere, as it stands."""
    turned = by_way(edges_of(m))
    covered = e.inside_part(m.merged())
    for k, x in by_way(e).items():
        if (-k[0], -k[1]) in turned:
            covered += x & turned[(-k[0], -k[1])]
    part = e - covered
    if not whole:
        part.merged_semantics = False
        return part
    lines = Lines(part)
    return raw_edges(x for x in e.each() if lines.shares(x))


def facing(check, a, b, d, x, every):
    """The pairs of edges under d apart, square across, that face each other over a run; each edge longer by x at each end
    first. EXT of two layers: only edges the other layer leaves open on their outer side, unless every one is asked for."""
    ea, eb = edges_of(a), None if b is None else edges_of(b)
    if check == "separation_check" and not every:
        oa = open_edges(ea, b, x > 0) if isinstance(b, db.Region) else ea
        eb = open_edges(eb, a, x > 0) if isinstance(a, db.Region) else eb
        ea = oa

    def longer(e):
        r = db.Edges([y.extended(x) for y in e.each()]) if x else e
        r.merged_semantics = False
        return r

    more = {"metrics": db.Region.Projection, "zero_distance_mode": db.Region.NeverIncludeZeroDistance}
    if b is None:
        return getattr(longer(ea), check)(d, **more)
    return getattr(longer(ea), check)(longer(eb), d, **more)


def apart(pairs, a, b, alone=None):
    """The pairs of an EXT of a and b with some space between: not two corners joined through solid all the way, by a line that
    starts in the solid of its own layer (a jog). Edge layers have no solid. alone, the limit: each two shapes are measured
    with nothing else there, and where they touch only from the parts of their edges the other leaves open."""
    out, done, ids, solid = db.EdgePairs(), set(), None, []
    for x in (a, b):
        solid.append(db.Shapes())
        if isinstance(x, db.Region) and alone is None:
            solid[-1].insert(x.merged(True, 0))

    def joined(q, near):
        p, r = q.first.bbox(), q.second.bbox()
        run = min(p.right, r.right) - max(p.left, r.left) if p.height() == 0 else min(p.top, r.top) - max(p.bottom, r.bottom)
        m, n = min(((m, n) for m in (q.first.p1, q.first.p2) for n in (q.second.p1, q.second.p2)), key=lambda v: v[0].sq_distance(v[1]))
        if run > 0 or m == n:
            return False
        ra, rb = near(db.Box(m, n))
        line = db.Edges([db.Edge(m, n)])
        # (a line along the boundary enters no solid)
        starts = any(v in (i.p1, i.p2) for v, x in ((m, ra), (n, rb)) for i in line.inside_part(x).each())
        return starts and (line - (ra + rb)).is_empty()

    for q in pairs.each():
        if alone is None:
            if not joined(q, lambda box: [db.Region([o.polygon for o in s.each_touching(box)]) for s in solid]):
                out.insert(q)
            continue
        if q.first.bbox().touches(q.second.bbox()):
            out.insert(q)
            continue
        ids = ids or Nets({"a": a, "b": b}, [])
        k = ids.at("a", q.first), ids.at("b", q.second)
        ra, rb = (db.Region(ids.polygons[i]) for i in k)
        if ra.interacting(rb).is_empty():
            if not joined(q, lambda box: (ra, rb)):
                out.insert(q)
        elif k not in done:
            done.add(k)
            more = {"metrics": db.Region.Euclidian, "zero_distance_mode": db.Region.NeverIncludeZeroDistance}
            for x in open_edges(edges_of(ra), rb, False).separation_check(open_edges(edges_of(rb), ra, False), alone, **more).each():
                if not joined(x, lambda box: (ra, rb)):
                    out.insert(x)
    return out


def inside_edges(a, b, d, abut):
    """ENC square across on edges: a's edges (where they lie in b, if b is a polygon layer) under d inside an edge of b, over the run
    they share; abut: also the stretches where they lie on one another, both shapes on one side."""
    ea, eb = edges_of(a), edges_of(b)
    inner = ea - open_edges(ea, b, False) if isinstance(b, db.Region) else ea
    inner.merged_semantics = False
    out = inner.enclosed_check(eb, d, metrics=db.Region.Projection, zero_distance_mode=db.Region.NeverIncludeZeroDistance)
    if abut:
        turned = by_way(eb)
        for k, x in by_way(ea).items():
            for e in (x & turned[k]).each() if k in turned else ():
                out.insert(db.EdgePair(e, e))
    return out


HOLDS = {"<": lambda a, b: a < b, "<=": lambda a, b: a <= b, ">": lambda a, b: a > b, ">=": lambda a, b: a >= b, "==": lambda a, b: a == b, "!=": lambda a, b: a != b}


def on_line(x):
    """The line an edge lies on, and where on it."""
    d = x.d()
    g = gcd(d.x, d.y)
    u, v = d.x // g, d.y // g
    if (u, v) < (0, 0):
        u, v = -u, -v
    return (u, v, u * x.p1.y - v * x.p1.x), sorted((u * x.p1.x + v * x.p1.y, u * x.p2.x + v * x.p2.y))


class Lines:
    """Edges by the line they lie on: whether one shares a run with any of them."""

    def __init__(self, e):
        self.at = {}
        for x in e.each():
            k, (lo, hi) = on_line(x)
            self.at.setdefault(k, []).append((lo, hi))
        for k, v in self.at.items():
            v.sort()
            m = [list(v[0])]
            for lo, hi in v[1:]:
                if lo <= m[-1][1]:
                    m[-1][1] = max(m[-1][1], hi)
                else:
                    m.append([lo, hi])
            self.at[k] = m

    def shares(self, x):
        k, (lo, hi) = on_line(x)
        v = self.at.get(k, ())
        i = bisect_left(v, [hi]) - 1
        return i >= 0 and v[i][1] > lo


def raw_edges(xs):
    r = db.Edges(list(xs))
    r.merged_semantics = False
    return r


def touching(a, b, want, ends):
    """The edges of a that share a run with one of b; ends "also": or meet one end to end, "only": meet one so and share none."""
    lines, at = Lines(b), {}
    if ends:
        for y in b.each():
            for p in (y.p1, y.p2):
                at.setdefault((p.x, p.y), []).append(y)

    def runs_with(x, y):
        (k, (a0, a1)), (m, (b0, b1)) = on_line(x), on_line(y)
        return k == m and a0 < b1 and b0 < a1

    def yes(x):
        run = lines.shares(x)
        if not ends:
            return run
        met = any(not runs_with(x, y) for p in (x.p1, x.p2) for y in at.get((p.x, p.y), ()))
        return (met and not run) if ends == "only" else (met or run)

    return raw_edges(x for x in a.each() if yes(x) == want)


def with_edge(a, e, want):
    lines = Lines(e)
    return db.Region([p for p in a.merged(True, 0).each() if any(lines.shares(x) for x in p.each_edge()) == want])


def edge_count(a, e, cmp, n, want):
    """The polygons of a by how many edges of e share a run with their boundary."""
    se, out = db.Shapes(), []
    for x in e.each():
        se.insert(x)
    for p in a.merged(True, 0).each():
        lines = Lines(db.Region(p).edges())
        if HOLDS[cmp](sum(lines.shares(s.edge) for s in se.each_touching(p.bbox())), n) == want:
            out.append(p)
    return db.Region(out)


def centres(a, side):
    """A square at the middle of the box of each polygon of a. One that does not land on the grid is said on the log."""
    out = db.Region()
    for p in a.merged(True, 0).each():
        b = p.bbox()
        x, y = b.left + b.right - side, b.bottom + b.top - side
        if x % 2 or y % 2:
            print(f"EXTENTS ... CENTERS: the square in {b} is off the grid, left out")
            continue
        out.insert(db.Box(x // 2, y // 2, x // 2 + side, y // 2 + side))
    return out.merged()


def across(pairs, a, b):
    """The pairs with some of the overlap of a and b between their edges: over the run they share, else between their nearest ends."""
    s, out = db.Shapes(), db.EdgePairs()
    s.insert((a & b).merged())
    for q in pairs.each():
        p, r = q.first.bbox(), q.second.bbox()
        x, y = sorted((max(p.left, r.left), min(p.right, r.right))), sorted((max(p.bottom, r.bottom), min(p.top, r.top)))
        x, y = [(v[0] - 1, v[1] + 1) if v[0] == v[1] else v for v in (x, y)]
        box = db.Box(x[0], y[0], x[1], y[1])
        near = db.Region([o.polygon for o in s.each_overlapping(box)])
        if not (near & db.Region(box)).is_empty():
            out.insert(q)
    return out


def coin_side(a, b, same, want):
    """The parts of a's edges on an edge of b running the same way (both shapes on one side) or the other way; or the rest."""
    wa, wb, out = {}, {}, db.Edges()
    for e, w in ((a, wa), (b, wb)):
        for x in e.each():
            d = x.d()
            g = gcd(d.x, d.y)
            w.setdefault((d.x // g, d.y // g), []).append(x)
    for (u, v), xs in wa.items():
        ys = db.Edges(wb.get((u, v) if same else (-u, -v), []))
        out += (db.Edges(xs) & ys) if want else (db.Edges(xs) - ys)
    return out


def longer_run(pairs, least, under=None):
    """The pairs of edges square across from each other that share a run of at least so much, and under so much."""
    out = db.EdgePairs()
    for q in pairs.each():
        a, b = q.first.bbox(), q.second.bbox()
        run = min(a.right, b.right) - max(a.left, b.left) if a.height() == 0 else min(a.top, b.top) - max(a.bottom, b.bottom)
        if (least is None or run >= least) and (under is None or run < under):
            out.insert(q)
    return out


def strips(pairs, w, least=None, under=None):
    """A strip w wide halfway between the edges of each pair, over the run they share, where that is at least and under so long.
    One off the grid is said on the log."""
    out = db.Region()
    for q in pairs.each():
        a, b = q.first.bbox(), q.second.bbox()
        flat = a.height() == 0
        lo, hi = (max(a.left, b.left), min(a.right, b.right)) if flat else (max(a.bottom, b.bottom), min(a.top, b.top))
        m = a.bottom + b.bottom if flat else a.left + b.left
        if hi <= lo or (least is not None and hi - lo < least) or (under is not None and hi - lo >= under):
            continue
        if (m - w) % 2:
            print(f"CENTERLINE: the strip between {q} is off the grid, left out")
            continue
        s, e = (m - w) // 2, (m + w) // 2
        out.insert(db.Box(lo, s, hi, e) if flat else db.Box(s, lo, e, hi))
    return out.merged()


def counted(a, b, how, cmp, n, want):
    """The polygons of a by how many of b each meets (area or a run of edge in common; POINTS: a point too), touches, encloses."""
    sb, out = db.Shapes(), []
    sb.insert(b.merged(True, 0))

    def meets(p, q):
        u, v = p.bbox(), q.bbox()
        if p.is_box() and q.is_box():
            ox, oy = min(u.right, v.right) - max(u.left, v.left), min(u.top, v.top) - max(u.bottom, v.bottom)
            area, run = min(ox, oy) > 0, min(ox, oy) == 0 and max(ox, oy) > 0
        else:
            area = not (db.Region(p) & db.Region(q)).is_empty()
            lines = None if area else Lines(db.Region(q).edges())
            run = not area and any(lines.shares(x) for x in p.each_edge())
        if how == "TOUCH":
            return run
        return area or run or (how == "POINTS" and not db.Region(p).interacting(db.Region(q)).is_empty())

    for p in a.merged(True, 0).each():
        near = [s.polygon for s in sb.each_touching(p.bbox())]
        if how == "ENCLOSE":
            k = sum(q.bbox().inside(p.bbox()) and (db.Region(q) - db.Region(p)).is_empty() for q in near)
        else:
            k = sum(meets(p, q) for q in near)
        if HOLDS[cmp](k, n) == want:
            out.append(p)
    return db.Region(out)


def turning(e):
    """The edges that meet another of the layer at an angle, at one end or both."""
    at = {}
    for x in e.each():
        for p in (x.p1, x.p2):
            at.setdefault((p.x, p.y), set()).add(on_line(x)[0][:2])
    return raw_edges(x for x in e.each() if any(len(at[p.x, p.y]) > 1 for p in (x.p1, x.p2)))


def filled(e, o, i):
    """Each edge as a strip, o out of the shape it bounds and i into it, and where two meet at a right angle the square facing
    neither. (KLayout's own joined strips lie on the wrong side of the edges around a hole.)"""
    out, at = e.extended(0, 0, o, i, False), {}
    for x in e.each():
        at.setdefault((x.p1.x, x.p1.y), []).append((x.p2 - x.p1, x))
        at.setdefault((x.p2.x, x.p2.y), []).append((x.p1 - x.p2, x))
    for (px, py), v in at.items():
        if len(v) != 2 or v[0][0].x * v[1][0].x + v[0][0].y * v[1][0].y != 0:
            continue
        away = v[0][0] + v[1][0]
        qx, qy = -1 if away.x > 0 else 1, -1 if away.y > 0 else 1
        # the shape lies on the right of each edge: is the square outside it?
        s = o if v[0][1].side_of(db.Point(px + qx, py + qy)) > 0 else i
        if s > 0:
            out.insert(db.Box(px, py, px + qx * s, py + qy * s))
    return out.merged()


def at_corners(a, kind, d, what):
    """At each square corner of a, inner (EXT) or outer (INT): the ends of its two edges up to d long, or what lies between them."""
    ends, shapes = [], []
    for p in a.merged(True, 0).each():
        for r in [list(p.each_edge(0))] + [list(p.each_edge(h + 1)) for h in range(p.holes())]:
            for i, y in enumerate(r):
                x = r[i - 1]
                u, v = x.d(), y.d()
                # the shape lies on the right of each edge: a left turn is an inner corner
                if u.x * v.x + u.y * v.y != 0 or (u.x * v.y - u.y * v.x > 0) != (kind == "EXT") or (u.x and u.y):
                    continue
                c = y.p1
                m, n = min(d, abs(u.x) + abs(u.y)), min(d, abs(v.x) + abs(v.y))
                s = lambda k: (k > 0) - (k < 0)
                e = db.Point(c.x - s(u.x) * m, c.y - s(u.y) * m)
                f = db.Point(c.x + s(v.x) * n, c.y + s(v.y) * n)
                ends += [db.Edge(e, c), db.Edge(c, f)]
                shapes.append(db.Polygon([e, c, f]) if what == "triangles" else db.Polygon(db.Box(e, f)))
    if what == "ends":
        return raw_edges(ends)
    if what == "corners":  # one result each
        return db.EdgePairs([db.EdgePair(x, y) for x, y in zip(ends[::2], ends[1::2])])
    return db.Region(shapes).merged()


def everything():
    """The box around every shape drawn, on a layer of the deck or not."""
    b = db.Box()
    for li in ly.layer_indexes():
        b += db.Region(cell.begin_shapes_rec(li)).bbox()
    return db.Region(b.transformed(T)) if not b.empty() else db.Region()


def measured(kind, a, b, target, rest, d, least, abut, every, run=None, near=False, nets=None):
    """The parts of the edges of the target operand in a pair under d apart (and at least so far), square across (near: to the
    nearest point); rest: the others; nets: only pairs of two shapes on one net, or on two."""
    ea, eb = edges_of(a), None if b is None else edges_of(b)
    whole = eb if target else ea
    more = {"metrics": db.Region.Euclidian if near else db.Region.Projection, "zero_distance_mode": db.Region.NeverIncludeZeroDistance}
    fa, fb = ea, eb
    if kind == "EXT" and b is not None and not every:
        fa = open_edges(ea, b, False) if isinstance(b, db.Region) else ea
        fb = open_edges(eb, a, False) if isinstance(a, db.Region) else eb
    if kind == "ENC":
        # the outside of a facing the inside of b: as EXT with the edges of b turned round, a where it lies in b
        fa = ea - open_edges(ea, b, False) if isinstance(b, db.Region) else ea
        fb = raw_edges(x.swapped_points() for x in eb.each())
    if b is not None:
        p = fa.overlap_check(fb, d, **more) if kind == "INT" else fa.separation_check(fb, d, **more)
    elif kind == "INT" and isinstance(a, db.Region):
        p = a.merged(True, 0).width_check(d, shielded=False, **more)
    else:
        p = fa.width_check(d, **more) if kind == "INT" else fa.space_check(d, **more)
    if least is not None:
        p = p.with_distance(least, d, False)
    if run is not None:
        p = longer_run(p, run)
    if nets is not None:
        p = nets[0].pairs(p, *nets[1:])
    parts = p.edges() if b is None else p.second_edges() if target else p.first_edges()
    if abut and b is not None and kind != "INT":
        s, on = (1 if kind == "ENC" else -1), by_way(eb)
        for k, x in by_way(ea).items():
            if (s * k[0], s * k[1]) in on:
                shared = x & on[(s * k[0], s * k[1])]
                if nets is not None and not shared.is_empty():
                    raise RuntimeError("the nets of abutting shapes")
                parts += shared
    return whole - parts if rest else whole & parts


def convex(a, angle1, angle2, len1, len2, own, count):
    """The edges of a by the angle inside the shape at each end and the length of the edge there; which end is the first is
    not settled, so an edge that meets different constraints one way round only is said on the log."""
    def ok(v, cs):
        return all(HOLDS[c](v, n) for c, n in cs)

    def inside(x, y):
        u, v = x.d(), y.d()
        t = degrees(atan2(u.x * v.y - u.y * v.x, u.x * v.x + u.y * v.y))
        return round(180.0 + t, 6)  # KLayout keeps the shape on the right of each edge

    out = []
    for p in a.merged(True, 0).each():
        for r in [list(p.each_edge(0))] + [list(p.each_edge(h + 1)) for h in range(p.holes())]:
            for i, x in enumerate(r):
                if not ok(x.length(), own):
                    continue
                before, after = r[i - 1], r[(i + 1) % len(r)]
                p1, p2 = inside(before, x), inside(x, after)
                if count:
                    if ok((p1 < 180) + (p2 < 180), count):
                        out.append(x)
                    continue
                e1, e2 = (p1, before.length()), (p2, after.length())
                one, two = [ok(s[0], angle1) and ok(s[1], len1) and ok(t[0], angle2) and ok(t[1], len2) for s, t in ((e1, e2), (e2, e1))]
                if one != two:
                    print(f"CONVEX EDGE at {x}: meets its constraints one way round only, not settled")
                if one or two:
                    out.append(x)
    return raw_edges(out)


class Nets:
    """The nets of the connected layers: two polygons sharing an area of two layers joined are on one net."""

    def __init__(self, layers, joins):
        self.up, self.tiles, self.polygons = [], {}, []
        for name, r in layers.items():
            s = self.tiles[name] = db.Shapes()
            for p in r.merged(True, 0).each():
                for t in p.decompose_trapezoids():
                    s.insert(t.bbox() if t.is_box() else t, len(self.up) + 1)
                self.up.append(len(self.up))
                self.polygons.append(p)
        for a, b in joins:
            for t in self.tiles[a].each():
                for i in self.met(b, t.polygon):
                    self.up[self.net(t.prop_id - 1)] = self.net(i)

    def net(self, i):
        while self.up[i] != i:
            self.up[i] = self.up[self.up[i]]
            i = self.up[i]
        return i

    def met(self, name, p):
        """The polygons of a layer sharing an area with p."""
        for o in self.tiles[name].each_overlapping(p.bbox()):
            if (o.is_box() and p.is_box()) or not (db.Region(o.polygon) & db.Region(p)).is_empty():
                yield o.prop_id - 1

    def one(self, name, p):
        got = {self.net(i) for i in self.met(name, p)}
        if len(got) != 1:
            raise RuntimeError(f"a shape on {len(got)} nets of {name}")
        return got.pop()

    def around(self, name, p):
        """The nets of the polygons with the point p in or on them."""
        b = db.Polygon(db.Box(p.x - 1, p.y - 1, p.x + 1, p.y + 1))
        return {self.net(i) for i in self.met(name, b)}

    def at(self, name, e):
        """The net of the polygon with the edge e: the one a unit inside the middle of it."""
        d = e.d()
        x, y = (e.p1.x + e.p2.x) // 2, (e.p1.y + e.p2.y) // 2
        if d.x and d.y:
            k = 3 / sqrt(d.x ** 2 + d.y ** 2)
            x, y = round(x + d.y * k), round(y - d.x * k)
            return self.one(name, db.Polygon(db.Box(x, y, x + 1, y + 1)))
        x, y = x - (d.y < 0), y - (d.x > 0)
        return self.one(name, db.Polygon(db.Box(x, y, x + 1, y + 1)))

    def pairs(self, pairs, a, b, same):
        """The pairs with an edge of a and one of b on one net (same), or on two."""
        def nets(q):
            if q.first.is_degenerate() or q.second.is_degenerate():   # a corner point-touch: the polygons there
                return {n for name in (a, b) for n in self.around(name, q.first.p1)}
            return {self.at(a, q.first), self.at(b, q.second)}
        return db.EdgePairs([q for q in pairs.each() if (len(nets(q)) == 1) == same])


def neighbours(a, b, cmp, n, near, lim, nets=None, of_a=None, of_b=None):
    """The polygons of a with a number of others (of b, or of a) whose box's middle is within lim, all lengths doubled;
    with nets, only of others on another net."""
    def middle(p):
        q = p.bbox()
        return q.left + q.right, q.bottom + q.top

    pa = list(a.merged(True, 0).each())
    pb = pa if b is None else list(b.merged(True, 0).each())
    na = nb = None
    if nets is not None:
        na = [nets.one(of_a, p.decompose_trapezoids()[0]) for p in pa]
        nb = na if b is None else [nets.one(of_b, p.decompose_trapezoids()[0]) for p in pb]
    s, at = max(1, ceil(lim)), {}
    for i, p in enumerate(pb):
        x, y = middle(p)
        at.setdefault((x // s, y // s), []).append((x, y, i))
    out = []
    for k, p in enumerate(pa):
        x, y = middle(p)
        c = 0
        for gx in range(x // s - 1, x // s + 2):
            for gy in range(y // s - 1, y // s + 2):
                for u, v, i in at.get((gx, gy), ()):
                    if not (b is None and i == k) and (na is None or na[k] != nb[i]):
                        c += HOLDS[near](sqrt((u - x) ** 2 + (v - y) ** 2), lim)
        if HOLDS[cmp](c, n):
            out.append(p)
    return db.Region(out)


def opened(a, w):
    """The parts of a over w wide: opened by a square, on a grid of half units so that any w has a half."""
    if w <= 0:
        return a.merged()
    return a.merged(True, 0).transformed(db.ICplxTrans(2)).sized(-w).sized(w).merged().transformed(db.ICplxTrans(0.5))


def wide(a, lo, hi):
    """The parts of a at least lo and under hi wide (either may be None)."""
    r = a.merged() if lo is None else opened(a, lo - 1)
    return r if hi is None else r - opened(a, hi - 1)


def short_side(a, w):
    """The rectangles whose short side is w."""
    r = a.merged(True, 0).rectangles()
    r.merged_semantics = False
    return db.Region([p for p in r.each() if min(p.bbox().width(), p.bbox().height()) == w])


def absent(w, name):
    """Whether nothing is drawn on w. If something is, the rules reading it are not settled: said on the log."""
    if w.is_empty():
        return True
    print(f"layer {name} is in the layout: rules reading INSIDE CELL ... WITH LAYER {name} are not settled here")
    return False


def tilted_sides(p):
    """The squared sides of a rectangle that is not along the axes, or None."""
    if p.holes() or p.num_points_hull() != 4:
        return None
    q = list(p.each_point_hull())
    v = [q[(i + 1) % 4] - q[i] for i in range(4)]
    if any(v[i].x * v[(i + 1) % 4].x + v[i].y * v[(i + 1) % 4].y for i in range(4)):
        return None
    return v[0].x ** 2 + v[0].y ** 2, v[1].x ** 2 + v[1].y ** 2


def rects(a, want, orthogonal):
    """The polygons of a that are rectangles, or the others."""
    a = a.merged(True, 0)
    yes, no = a.rectangles(), a.non_rectangles()
    for r in (yes, no):
        r.merged_semantics = False
    if not orthogonal:
        rest = db.Region()
        for p in no.each():
            (yes if tilted_sides(p) is not None else rest).insert(p)
        no = rest
    return (yes if want else no).merged(True, 0)


def sided(a, want, orthogonal, c1, x, c2, y):
    """The rectangles of a with one pair of sides meeting (c1 x) and the other (c2 y, when given), or every other polygon."""
    def hit(p):
        if p.is_box():
            b = p.bbox()
            s = (b.width() ** 2, b.height() ** 2)
        else:
            s = None if orthogonal else tilted_sides(p)
        return s is not None and any(HOLDS[c1](u, x * x) and (c2 is None or HOLDS[c2](v, y * y)) for u, v in (s, s[::-1]))

    return db.Region([p for p in a.merged(True, 0).each() if hit(p) == want])


def grown_inside(a, b, d, step):
    """a grown by d, a step at a time, each step cut back to b."""
    a = a.merged(True, 0)
    while d > 0:
        k = min(step, d)
        grown = (a.sized(k) & b).merged(True, 0)
        if (grown ^ a).is_empty():
            break
        a, d = grown, d - k
    return a


def sides_moved(a, out, l, b, r, t):
    """a with the sides facing left, down, right and up moved out (or in) by l, b, r and t."""
    a = a.merged(True, 0)
    if out:
        return a.minkowski_sum(db.Box(-l, -b, r, t)).merged(True, 0)
    if a.is_empty():
        return a
    m = max(l, b, r, t) + 1
    outside = db.Region(a.bbox().enlarged(m, m)) - a
    return (a - outside.minkowski_sum(db.Box(-r, -t, l, b))).merged(True, 0)


def emit(rule, v):
    if isinstance(v, db.Region):
        for p in v.merged(True, 0).each():
            box(rule, p.bbox())
    else:
        for e in v.each():
            box(rule, e.bbox())
"#;

/// The script for the rules whose names start with one of `prefixes` (all rules when empty).
pub fn emit(stmts: &[Stmt], prefixes: &[String]) -> Emitted {
    let (stmts, _) = expand_deck_macros(stmts);
    let sy = crate::deck::symbols(&stmts);
    let (map, _) = layer_map(&stmts);
    let defs = definitions(&stmts);
    let mut vars = HashMap::new();
    let mut per_um = 1000.0;
    let mut precision = false;
    for st in &stmts {
        if let Stmt::Plain { toks, .. } = st {
            match &toks[..] {
                [Tok::Word(h), Tok::Word(n), Tok::Num(v)] if h.eq_ignore_ascii_case("VARIABLE") => {
                    vars.insert(n.clone(), *v);
                }
                [Tok::Word(h), Tok::Num(v)] if h.eq_ignore_ascii_case("PRECISION") => {
                    per_um = *v;
                    precision = true;
                }
                _ => {}
            }
        }
    }
    let (connects, def_conn, at) = connectivity(&stmts);
    let mut tr = Tr {
        conn: connects.len(),
        connects,
        def_conn,
        nets: HashMap::new(),
        sy: &sy,
        defs: &defs,
        map: &map,
        vars: &vars,
        per_um,
        precision,
        lines: Vec::new(),
        done: HashMap::new(),
        locals: HashMap::new(),
        local_done: HashMap::new(),
        n: 0,
    };
    let mut rules = Vec::new();
    let mut seen = at.into_iter();
    for st in &stmts {
        let Stmt::Rule { name, body, .. } = st else { continue };
        tr.conn = seen.next().expect("one number a rule");
        if !prefixes.is_empty() && !prefixes.iter().any(|p| name.starts_with(p.as_str())) {
            continue;
        }
        tr.locals = body.iter().filter_map(|t| assignment(t)).map(|(n, rhs)| (n.clone(), rhs.to_vec())).collect();
        tr.local_done.clear();
        let mut outs = Vec::new();
        let mut why = None;
        for toks in body {
            if assignment(toks).is_some() {
                continue;
            }
            let w: Vec<&str> = toks.iter().take(4).filter_map(|t| if let Tok::Word(w) = t { Some(w.as_str()) } else { None }).collect();
            if w.first() == Some(&"RDB") || w == ["NET", "AREA", "RATIO", "PRINT"] {
                continue;
            }
            match tr.expr(&items(toks, &sy)) {
                Ok((c, _)) => outs.push(c),
                Err(e) => {
                    why = Some(e);
                    break;
                }
            }
        }
        if why.is_none() && outs.is_empty() {
            why = Some("no output statement".into());
        }
        match why {
            // what was written for it stays: a deck-level definition is shared with the rules after it
            Some(e) => rules.push((name.clone(), Some(e))),
            None => {
                let rule = name.replace('\\', "\\\\").replace('"', "\\\"");
                for c in outs {
                    tr.lines.push(format!("emit(\"{rule}\", {c})"));
                }
                rules.push((name.clone(), None));
            }
        }
    }
    let mut script = String::from("# Written by vyges-drc deck-to-klayout: the deck's rules, in KLayout region operations.\n");
    for (r, why) in &rules {
        script += &format!("# {r}: {}\n", why.as_deref().unwrap_or("translated"));
    }
    script += &format!("PREC = {}\n", per_um as i64);
    script += PRELUDE;
    for l in &tr.lines {
        script += l;
        script.push('\n');
    }
    script += "outf.write(\"DONE\\n\")\noutf.close()\n";
    Emitted { script, rules }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn emit_deck(deck: &str, only: &[&str]) -> Emitted {
        let dir = std::env::temp_dir().join(format!("deck-klayout-{}-{}", std::process::id(), deck.len()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("d.cal"), deck).unwrap();
        let (st, _, _) = crate::deck::read_deck(&dir.join("d.cal"), &HashMap::new()).unwrap();
        emit(&st, &only.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    }

    /// Each form written is the KLayout operation named at [`Tr::expr`]; a definition two rules share is
    /// written once; a form with no exact counterpart (here `<=` under the Euclidean metric, and an option)
    /// leaves its rule out with the reason; `--only` selects by name prefix.
    #[test]
    fn rules_become_region_operations_or_are_left_out() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER MAP 2 DATATYPE 5 1002\nLAYER B 1002\nVARIABLE W 0.05\n\
                    C = (A AND B) OR (SIZE A BY 0.01)\n\
                    X.1 { EXT C < W }\nX.2 { INT C < 0.04 OPPOSITE }\nX.3 { ENC A B <= 0.02 OPPOSITE }\n\
                    X.4 { EXT A B <= 0.03 }\nX.5 { EXT A < 0.03 NOTCH }\nX.6 { AREA (C NOT INTERACT B) < 0.01 }\nX.7 { EXT A < 0.03 ABUT < 89 }\n\
                    X.8 { EXT A B < 0.03 ABUT < 90 SINGULAR MEASURE ALL }\nX.9 { INT A < 0.03 SINGULAR }\nY.1 { A }\n\
                    LAYER 3Q 3\nX.10 { OFFGRID \"3Q\" 5 }\nX.11 { ANGLE (OR A B 3Q) > 0 < 90 }\nX.12 { A INTERACT B }\n\
                    X.13 { A NOT INTERACT B SINGULAR ALSO }\nX.14 { EXTENTS A }\nX.15 { ANGLE A > 0 < 30 }\n\
                    X.16 { EXT A B < 0.03 ABUT < 90 SINGULAR }\nX.17 { ENC A B < 0.02 ABUT < 90 SINGULAR }\n";
        let got = emit_deck(deck, &["X."]);
        let s = &got.script;
        assert_eq!(s.matches("inp([(1, -1)])").count(), 1, "{s}");
        assert!(s.contains("inp([(2, 5)])"), "{s}");
        assert!(s.contains(".sized(10)") && s.contains(" & ") && s.contains(" | "), "{s}");
        assert!(s.contains(".space_check(50, metrics=db.Region.Euclidian, shielded=True,"), "{s}");
        assert!(s.contains(".width_check(40, metrics=db.Region.Projection, shielded=True,"), "{s}");
        assert!(s.contains(".enclosed_check(v2, 21, metrics=db.Region.Projection"), "{s}");
        // with no ABUT, no pair at distance 0 (KLayout's own default takes kissing corners in)
        assert_eq!(s.matches("zero_distance_mode=db.Region.NeverIncludeZeroDistance)").count(), 6, "{s}");
        // ABUT < 90 alone: abutting edges; with SINGULAR, corner point-touches too; MEASURE ALL: shielding off
        assert!(s.contains("shielded=True, zero_distance_mode=db.Region.IncludeZeroDistanceWhenOverlapping)"), "{s}");
        assert!(s.contains("shielded=False, zero_distance_mode=db.Region.IncludeZeroDistanceWhenTouching)"), "{s}");
        assert!(s.contains(".not_interacting(") && s.contains(".with_area(None, 10000, False)"), "{s}");
        let why: HashMap<&str, Option<&str>> = got.rules.iter().map(|(r, w)| (r.as_str(), w.as_deref())).collect();
        assert_eq!(why.len(), 17, "{why:?}");
        // ENC with SINGULAR: on B's edge from inside, and A meeting the outside of B at a corner
        assert!(s.contains(".bbox().enlarged(2, 2)) - v") && s.contains("IncludeZeroDistanceWhenOverlapping) + kisses(v"), "{s}");
        // EXT of two layers: the open edge parts (on the boundary of the union), the abutting pairs, the corner touches
        assert!(s.contains(".edges() & v") && s.contains("kisses(v") && s.contains("1, metrics=db.Region.Euclidian, shielded=False, zero_distance_mode=db.Region.IncludeZeroDistanceWhenOverlapping)"), "{s}");
        assert!(s.contains("inp([(3, -1)])") && s.contains(".grid_check(5, 5)"), "{s}");
        assert!(s.contains(".edges().with_angle(db.Edges.OrthoEdges, True)") && s.contains(" | "), "{s}");
        // plain INTERACT leaves a point-touch out: overlap, or a shared length of edge
        assert!(s.contains(".edges() & ") && s.contains(".overlapping(") && s.contains(".not_interacting(v"), "{s}");
        assert!(s.contains(".extents()"), "{s}");
        assert!(why["X.15"].is_some(), "{why:?}");
        assert!(why["X.9"].is_none() && s.contains(".width_check(30, metrics=db.Region.Euclidian, shielded=True, zero_distance_mode=db.Region.IncludeZeroDistanceWhenTouching)"), "{why:?}");
        assert!(why["X.4"].is_some_and(|w| w.contains("Euclidean")), "{why:?}");
        assert!(why["X.5"].is_none() && s.contains(".notch_check(30, metrics=db.Region.Euclidian"), "{why:?}");
        for r in ["X.1", "X.2", "X.3", "X.6", "X.7", "X.8", "X.10", "X.11", "X.12", "X.13", "X.14", "X.16", "X.17"] {
            assert_eq!(why[r], None, "{r}: {why:?}");
        }
    }

    /// The forms that read a cell's layers, a rectangle and an angle range, each as deck-check reads it; the same words
    /// where deck-check has another reading or none (a WITH LAYER that is derived, INSIDE ALSO on INT, an angle
    /// range not of 0, 45 and 90) leave the rule out.
    #[test]
    fn cell_rectangle_and_angle_forms() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\nLAYER W 3\nWD = W AND B\n\
                    R.1 { A NOT INSIDE CELL \"*\" WITH LAYER W }\nR.2 { A INSIDE CELL \"*\" WITH LAYER W }\n\
                    R.3 { A NOT INSIDE CELL \"*\" WITH LAYER WD }\nR.4 { NOT RECTANGLE A ORTHOGONAL ONLY }\n\
                    R.5 { RECTANGLE A == 0.02 BY == 0.03 }\nR.6 { ENC A B < 0.02 ABUT < 90 SINGULAR INSIDE ALSO }\n\
                    R.7 { EXT A B < 0.02 ABUT < 90 SINGULAR INSIDE ALSO }\nR.8 { ANGLE A > 0 < 45 }\nR.9 { ANGLE A > 10 < 45 }\n\
                    R.10 { ENC A B < 0.02 ABUT < 90 SINGULAR }\nR.11 { INT A B < 0.02 ABUT < 90 INSIDE ALSO }\n";
        let got = emit_deck(deck, &["R."]);
        let s = &got.script;
        let why: HashMap<&str, Option<&str>> = got.rules.iter().map(|(r, w)| (r.as_str(), w.as_deref())).collect();
        for r in ["R.1", "R.2", "R.4", "R.5", "R.6", "R.7", "R.8", "R.10"] {
            assert_eq!(why[r], None, "{r}: {why:?}");
        }
        assert!(why["R.3"].is_some_and(|w| w.contains("WD is not a drawn layer")), "{why:?}");
        assert!(why["R.11"].is_some_and(|w| w.contains("option INSIDE")), "{why:?}");
        assert!(why["R.9"].is_some_and(|w| w.contains("ANGLE")), "{why:?}");
        assert!(s.contains("= absent(v2, \"W\")") && s.contains("emit(\"R.1\", (v1 if v3 else db.Region()))"), "{s}");
        assert!(s.contains("emit(\"R.2\", db.Region())"), "{s}");
        assert!(s.contains("rects(v1, False, True)") && s.contains("sided(v1, True, False, \"==\", 20, \"==\", 30)"), "{s}");
        assert!(s.contains(".with_angle(0, 45, False, False, False) + ") && s.contains(".with_angle(-45, -0, False, False, False)"), "{s}");
        // INSIDE ALSO writes the check without it
        let calls = |r: &str| s.lines().find(|l| l.starts_with(&format!("emit(\"{r}\""))).unwrap().split_once(", ").unwrap().1.split("kisses").next().unwrap().to_string();
        assert_eq!(calls("R.6"), calls("R.10"), "{s}");
    }

    /// Edge forms, holes, widths and the options of a check with OPPOSITE; a name spelt in other capitals is that layer.
    #[test]
    fn edge_width_and_region_forms() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\npc_x = A AND B\n\
                    R.01 { ANGLE A == 90 }\nR.02 { NOT LENGTH A == 0.02 }\nR.03 { LENGTH A >= 0.02 < 0.03 }\nR.04 { A NOT COIN EDGE B }\n\
                    R.05 { A NOT INSIDE EDGE B }\nR.06 { HOLES A <= 0.1 }\nR.07 { A WITH WIDTH >= 0.02 < 0.03 }\nR.08 { EXPAND EDGE A INSIDE BY 0.01 OUTSIDE BY 0.02 }\n\
                    R.09 { INT A == 0.02 ABUT < 90 OPPOSITE }\nR.10 { INT A < 0.02 ABUT < 90 OPPOSITE REGION }\nR.11 { EXT A < 0.02 SPACE ABUT < 90 SINGULAR }\n\
                    R.12 { A INT B < 0.02 ABUT < 90 OPPOSITE MEASURE ALL }\nR.13 { A OR PC_X }\n\
                    R.21 { ANGLE A == 30 }\nR.22 { INT A == 0.02 ABUT < 90 SINGULAR }\nR.14 { INT A < 0.02 ABUT < 90 SINGULAR REGION }\nR.24 { HOLES A INNER }\n";
        let got = emit_deck(deck, &["R."]);
        let s = &got.script;
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in [
            ".with_angle(90, False)", ".with_length(20, 21, True)", ".with_length(20, 30, False)", ".inside_part(", ".with_area(None, 100001, False)",
            "wide(v1, 20, 30)", ".extended(0, 0, 20, 10, False)", "shielded=False, zero_distance_mode=db.Region.IncludeZeroDistanceWhenOverlapping).with_distance(20, False)",
            ".width_check(20, metrics=db.Region.Projection, shielded=False, zero_distance_mode=db.Region.IncludeZeroDistanceWhenOverlapping).polygons()",
            "v1.merged(True, 0).isolated_check(20, ", ".overlap_check(v6.merged(True, 0), 20, metrics=db.Region.Projection, shielded=False, zero_distance_mode=db.Region.NeverIncludeZeroDistance)",
        ] {
            assert!(s.contains(has), "{has}\n{s}");
        }
    }

    /// EXTENDED SYMMETRIC and edge-layer operands, with OPPOSITE; a bare name in parentheses is another question.
    #[test]
    fn widened_and_edge_layer_checks() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\nE = LENGTH A < 0.05\n\
                    R.01 { EXT A < 0.04 ABUT < 90 OPPOSITE EXTENDED SYMMETRIC 0.018 }\nR.02 { EXT A B < 0.04 ABUT < 90 OPPOSITE EXTENDED SYMMETRIC 0.018 }\n\
                    R.03 { INT E == 0.02 ABUT < 90 OPPOSITE }\nR.04 { EXT E B < 0.02 ABUT < 90 OPPOSITE MEASURE ALL }\nR.05 { EXPAND EDGE E BY 0.01 }\n\
                    R.21 { EXT A < 0.04 OPPOSITE EXTENDED 0.018 }\nR.22 { EXT A < 0.04 ABUT < 90 OPPOSITE EXTENDED SYMMETRIC 0.018 REGION }\n\
                    R.23 { INT (A) == 0.02 ABUT < 90 SINGULAR }\nR.24 { EXT E < 0.02 ABUT < 90 SINGULAR }\nR.25 { EXT (A) (B) < 0.02 ABUT < 90 OPPOSITE }\n";
        let got = emit_deck(deck, &["R."]);
        let s = &got.script;
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in [
            "facing(\"space_check\", v1, None, 40, 9, False)", "facing(\"separation_check\", v1, v2, 40, 9, False)", ", None, 21, 0, False).with_distance(20, False)",
            ", v2, 20, 0, True)", ".extended(0, 0, 10, 10, False)",
        ] {
            assert!(s.contains(has), "{has}\n{s}");
        }
    }

    /// Edges that touch, marked operands, CONVEX EDGE, the ways to size, WITH NEIGHBOR, a number written as a sum.
    #[test]
    fn touching_marked_convex_and_sizing_forms() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\n\
                    R.01 { A TOUCH EDGE B ENDPOINT ONLY }\nR.02 { A NOT TOUCH EDGE B }\nR.03 { A NOT WITH EDGE B }\nR.04 { INT (A) == 0.02 ABUT < 90 OPPOSITE }\n\
                    R.05 { ENC [A] B < 0.02 ABUT < 90 OPPOSITE }\nR.06 { EXT [A] B < 0.02 ABUT < 90 OPPOSITE MEASURE ALL }\n\
                    R.07 { CONVEX EDGE A ANGLE1 < 180 LENGTH1 >= 0.02 ANGLE2 < 180 LENGTH2 >= 0.02 WITH LENGTH <= 0.05 }\nR.08 { CONVEX EDGE A == 2 WITH LENGTH <= 0.05 }\n\
                    R.09 { SIZE A BY ((0.05-0.01)/2) TRUNCATE ((0.05-0.01)/2) UNDEROVER }\nR.10 { A SIZE BY - 0.01 }\nR.11 { WITH NEIGHBOR A > 1 SPACE < 0.1 CENTERS }\n\
                    R.12 { EXT A < 0.02 NOTCH ABUT < 90 SINGULAR }\nR.13 { A LENGTH == 0.02 }\nR.14 { A CUT B }\nR.15 { A OR EDGE B }\n\
                    R.21 { CONVEX EDGE A LENGTH1 < 0.02 }\nR.22 { SIZE A BY 0.01 INSIDE OF B }\nR.23 { WITH NEIGHBOR A > 1 SPACE == 0.1 CENTERS }\n\
                    R.24 { EXT [A] < 0.02 ABUT < 90 OPPOSITE EXTENDED SYMMETRIC 0.01 }\n\
                    R.16 { ENC (A) B < 0.02 }\nR.25 { ENC (A) B <= 0.02 }\n";
        let got = emit_deck(deck, &["R."]);
        let s = &got.script;
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in [
            ", True, \"only\")", ", False, None)", "measured(\"INT\", ", ", None, 0, True, 21, 20, False, False)", "0, False, 20, None, True, False)",
            "0, False, 20, None, False, True)", "convex(v1, [(\"<\", 180.0)], [(\"<\", 180.0)], [(\">=\", 20)], [(\">=\", 20)], [(\"<=\", 50)], [])",
            "convex(v1, [], [], [], [], [(\"<=\", 50)], [(\"==\", 2.0)])", "v1.sized(-20).sized(20)", "v1.sized(-10)", "neighbours(v1, None, \">\", 1, \"<\", 200.0)",
            "0, True, 20, None, False, False, near=True)", ".notch_check(20, ", ".with_length(20, 21, False)",
        ] {
            assert!(s.contains(has), "{has}\n{s}");
        }
    }

    /// TOUCH, the forms that count, EXTENT, and CONVEX EDGE of an edge layer.
    #[test]
    fn touch_and_counted_forms() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\n\
                    R.01 { A TOUCH B }\nR.02 { A NOT TOUCH B }\nR.03 { A INTERACT B == 2 }\nR.04 { A NOT INTERACT B > 1 }\nR.05 { A TOUCH B >= 1 }\n\
                    R.06 { A ENCLOSE B < 3 }\nR.07 { A INTERACT B == 1 SINGULAR ALSO }\nR.08 { EXTENT }\n\
                    R.09 { CONVEX EDGE (A LENGTH < 0.05) ANGLE1 >= 0 ANGLE2 > 0 }\nR.10 { EXPAND EDGE A INSIDE BY 0.01 CORNER FILL }\n\
                    R.11 { SIZE A BY 0.06 / 2 - 0.01 OVERUNDER }\nR.21 { CONVEX EDGE (A LENGTH < 0.05) ANGLE1 > 90 ANGLE2 > 0 }\n";
        let got = emit_deck(deck, &["R."]);
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in [
            "with_edge(v1, edges_of(v2), True).not_overlapping(v2)", "counted(v1, v2, \"INTERACT\", \"==\", 2, True)", "\"INTERACT\", \">\", 1, False)",
            "\"TOUCH\", \">=\", 1, True)", "\"ENCLOSE\", \"<\", 3, True)", "\"POINTS\", \"==\", 1, True)", "emit(\"R.08\", everything())", "turning(",
            "filled(", ", 0, 10)", "v1.sized(20).sized(-20)",
        ] {
            assert!(got.script.contains(has), "{has}\n{}", got.script);
        }
    }

    /// INTERSECTING ONLY: the corners themselves, in each way they can be given.
    #[test]
    fn corners_alone() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\n\
                    R.01 { EXT [A] < 0.01 ABUT == 90 INTERSECTING ONLY }\nR.02 { INT A <= 0.01 ABUT == 90 INTERSECTING ONLY REGION EXTENTS }\n\
                    R.03 { INT A < 0.01 ABUT == 90 REGION INTERSECTING ONLY }\nR.04 { EXT A < 0.01 ABUT == 90 INTERSECTING ONLY }\n\
                    R.21 { EXT A < 0.01 ABUT < 90 INTERSECTING ONLY }\nR.22 { EXT A B < 0.01 ABUT == 90 INTERSECTING ONLY }\n";
        let got = emit_deck(deck, &["R."]);
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in ["\"EXT\", 10, \"ends\")", "\"INT\", 10, \"squares\")", "\"INT\", 10, \"triangles\")", "\"EXT\", 10, \"corners\")"] {
            assert!(got.script.contains(has), "{has}\n{}", got.script);
        }
    }

    /// The middle of each box, holes, sizes by comparison, counts of edges and counts other than n.
    #[test]
    fn centres_holes_sizes_and_edge_counts() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\n\
                    R.01 { EXTENTS A CENTERS 2*0.01 }\nR.02 { DONUT A }\nR.03 { RECTANGLE A <= 0.05 BY >= 0.03 }\n\
                    R.04 { A NOT WITH EDGE B == 2 }\nR.05 { A ENCLOSE B != 1 }\nR.06 { INT A < 0.01 INTERSECTING ONLY ABUT == 90 REGION }\n\
                    R.21 { RECTANGLE A ASPECT == 1 }\n";
        let got = emit_deck(deck, &["R."]);
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in [", 20)", ".holes() > 0", "\"<=\", 50, \">=\", 30)", "\"==\", 2, False)", "\"ENCLOSE\", \"!=\", 1, True)", "\"INT\", 10, \"triangles\")"] {
            assert!(got.script.contains(has), "{has}");
        }
    }

    /// Shapes moved by side, grown inside another layer, picked by the lengths of their sides.
    #[test]
    fn moved_sides_and_sided_rectangles() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\n\
                    R.01 { SHRINK A LEFT BY 0.02 TOP BY 0.03 }\nR.02 { A GROW RIGHT BY 0.02 }\nR.03 { SIZE A BY 0.1 INSIDE OF B STEP (floor(70/sqrt(2))/1000) }\n\
                    R.04 { NOT RECTANGLE A == 0.02 ORTHOGONAL ONLY }\nR.05 { RECTANGLE A >= 0.02 BY == 0.01 }\n\
                    R.21 { GROW A LEFT BY 0.01 LEFT BY 0.02 }\nR.22 { RECTANGLE A > 0.02 }\n";
        let got = emit_deck(deck, &["R."]);
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in [", False, 20, 0, 0, 30)", ", True, 0, 0, 20, 0)", ", 100, 49)", "False, True, \"==\", 20, None, 0)", "True, False, \">=\", 20, \"==\", 10)"] {
            assert!(got.script.contains(has), "{has}");
        }
    }

    /// Edges by side, the operation written first, strips, regions of pairs not square across.
    #[test]
    fn sides_strips_and_regions() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\n\
                    R.01 { COIN OUTSIDE EDGE A B }\nR.02 { A NOT COIN INSIDE EDGE B }\nR.03 { OR EDGE A B }\nR.04 { NOT AREA A <= 0.01 }\n\
                    R.05 { INT A == 0.02 OPPOSITE REGION CENTERLINE 0.004 }\nR.06 { INT A == 0.02 REGION }\nR.07 { EXT A B < 0.02 ABUT < 90 SINGULAR REGION }\n\
                    R.08 { PUSH A LOCATE B }\nR.21 { INT A == 0.02 }\n";
        let got = emit_deck(deck, &["R."]);
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in ["False, True)", "True, False)", "with_area(None, 10001, True)", "strips(", ", 4, None, None)", ".with_distance(20, False).polygons()", ").polygons()"] {
            assert!(got.script.contains(has), "{has}");
        }
    }

    /// Checks with an edge layer as an operand: ENC square across, EXT to the nearest points; other options stay left out.
    #[test]
    fn checks_on_edge_layers() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\nE = LENGTH A < 0.05\n\
                    R.01 { ENC E B < 0.02 ABUT < 90 OPPOSITE SYMMETRIC }\nR.02 { A ENC E < 0.02 OPPOSITE }\nR.03 { EXT E < 0.02 ABUT < 90 }\nR.04 { EXT E B < 0.02 ABUT < 90 }\n\
                    R.21 { ENC E B < 0.02 ABUT < 90 OPPOSITE REGION }\nR.22 { ENC E B < 0.02 ABUT < 90 }\nR.23 { INT E < 0.02 ABUT < 90 }\nR.24 { EXT E B < 0.02 REGION }\n";
        let got = emit_deck(deck, &["R."]);
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in [", 20, True)", ", 20, False)", ".space_check(20, metrics=db.Region.Euclidian", ".separation_check(edges_of("] {
            assert!(got.script.contains(has), "{has}");
        }
    }

    /// Ranges of a marked operand, a strip with a limit on its run, the rest of a width, a range with a least run, and
    /// spellings: the operation first, IN and OUT.
    #[test]
    fn ranges_runs_and_spellings() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\n\
                    R.01 { INT [A] >= 0.02 < 0.03 OPPOSITE }\nR.02 { EXT [A] B > 0.02 <= 0.03 ABUT < 90 OPPOSITE MEASURE ALL }\n\
                    R.03 { INT A == 0.02 OPPOSITE REGION CENTERLINE 0.004 PARA ONLY PROJ < 0.05 }\nR.04 { A NOT WITH WIDTH >= 0.03 }\n\
                    R.05 { EXT A B >= 0.02 <= 0.03 OPPOSITE PROJ >= 0.01 }\nR.06 { NOT COIN EDGE A B }\nR.07 { NOT INTERACT A B }\nR.08 { EXPAND EDGE A IN BY 0.01 }\n\
                    R.21 { INT [A] >= 0.02 OPPOSITE }\n";
        let got = emit_deck(deck, &["R."]);
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in ["0, False, 30, 20, False, False)", "0, False, 31, 21, False, True)", ", 4, None, 50)", ".with_distance(20, 31, False), 10)", ".not_interacting("] {
            assert!(got.script.contains(has), "{has}\n{}", got.script);
        }
    }

    /// [NOT] CONNECTED: the nets of the CONNECTs before the rule (after the last DISCONNECT), written once; a cut or a
    /// selection of a connected layer has its nets; a layer in no CONNECT leaves the rule out.
    #[test]
    fn checks_between_nets() {
        let deck = "PRECISION 1000\nDRC INCREMENTAL CONNECT YES\nLAYER A 1\nLAYER B 2\nLAYER C 3\nCONNECT A B\n\
                    R.01 { EXT A < 0.02 ABUT < 90 NOT CONNECTED }\nR.02 { EXT A B < 0.02 OPPOSITE REGION CONNECTED }\nR.03 { EXT (A NOT C) < 0.02 NOT CONNECTED }\n\
                    CONNECT A B BY C\nD = A AND C\nR.04 { WITH NEIGHBOR A >= 1 SPACE < 0.1 CENTERS NOT CONNECTED }\nDISCONNECT\nCONNECT B C\nR.05 { EXT B < 0.02 NOT CONNECTED }\n\
                    R.21 { EXT A < 0.02 NOT CONNECTED }\nR.22 { EXT (B OR C) < 0.02 NOT CONNECTED }\nR.23 { EXT B < 0.02 NOTCH NOT CONNECTED }\n";
        let got = emit_deck(deck, &["R."]);
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        assert_eq!(got.script.matches("= Nets({").count(), 3, "{}", got.script);
        for has in ["[(\"A\", \"B\")])", "[(\"A\", \"B\"), (\"A\", \"C\"), (\"B\", \"C\")])", "[(\"B\", \"C\")])", "\"A\", \"A\", False)", "\"A\", \"B\", True).polygons()"] {
            assert!(got.script.contains(has), "{has}\n{}", got.script);
        }
    }

    /// SINGULAR on its own (no ABUT, or one leaving abutting edges out) adds the corner point-touches and nothing abutting;
    /// with OPPOSITE it adds nothing; ENC and INT of two layers stay left out.
    #[test]
    fn corner_touches_without_abut() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\n\
                    R.01 { EXT A B < 0.02 ABUT > 0 < 90 SINGULAR }\nR.02 { EXT A B < 0.02 SINGULAR MEASURE ALL }\nR.03 { EXT A < 0.02 SINGULAR }\n\
                    R.04 { EXT A B < 0.02 ABUT > 0 < 90 SINGULAR OPPOSITE MEASURE ALL }\nR.21 { ENC A B < 0.02 SINGULAR }\nR.22 { INT A B < 0.02 SINGULAR }\n";
        let got = emit_deck(deck, &["R."]);
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        let line = |r: &str| got.script.lines().find(|l| l.starts_with(&format!("emit(\"{r}"))).unwrap().to_string();
        for (r, kiss) in [("R.01", true), ("R.02", true), ("R.04", false)] {
            assert_eq!(line(r).contains(" + kisses("), kiss, "{}", line(r));
            assert!(line(r).contains("NeverIncludeZeroDistance") && !line(r).contains("WhenOverlapping"), "{}", line(r));
        }
        assert!(line("R.03").contains("IncludeZeroDistanceWhenTouching"), "{}", line("R.03"));
    }

    /// PROJ after OPPOSITE: limits on the run a pair shares, for the pairs, their region, and the parts of a marked operand.
    #[test]
    fn limits_on_the_shared_run() {
        let deck = "PRECISION 1000\nLAYER A 1\nLAYER B 2\n\
                    R.01 { INT A == 0.02 OPPOSITE REGION PARA ONLY PROJ < 0.05 }\nR.02 { INT [A] >= 0.02 <= 0.03 OPPOSITE PROJ >= 0.1 }\n\
                    R.03 { EXT A B < 0.03 OPPOSITE PROJ >= 0.02 < 0.05 }\nR.21 { EXT A B < 0.03 OPPOSITE NOT PROJ }\nR.22 { EXT A < 0.03 PROJ > 0 }\n";
        let got = emit_deck(deck, &["R."]);
        for (r, why) in &got.rules {
            assert_eq!(why.is_some(), r.starts_with("R.2"), "{r}: {why:?}");
        }
        for has in [", None, 50).polygons())", "0, False, 31, 20, False, False, 100)", ", 20, 50))"] {
            assert!(got.script.contains(has), "{has}\n{}", got.script);
        }
    }
}
