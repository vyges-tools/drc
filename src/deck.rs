//! Rule-deck reader: the first two stages of running a foundry rule deck as written.
//!
//! 1. [`preprocess`] — conditional directives (`#DEFINE name [value]`, `#UNDEFINE`, `#IFDEF` / `#IFNDEF name
//!    [value]`, `#ELSE`, `#ENDIF`), where a name starting `$` reads an option from the caller's environment map,
//!    and `INCLUDE path` (with `$NAME` expanded) read in place, the directive state carried across files in
//!    include order. Comments (`//` to end of line, `/* ... */`) are dropped first.
//! 2. [`statements`] — the active text cut into statements: a statement ends at a newline unless a parenthesis
//!    is still open; `NAME {` opens a rule check whose body runs to the matching `}`; inside a body a line
//!    starting `@` is the rule's description.
//!
//! Each stage is one function and the driver ([`read_deck`]) only calls them in order.

#![cfg_attr(not(test), deny(clippy::unwrap_used))]

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

/// One active line of the deck, with where it came from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Line {
    pub file: String,
    pub no: usize,
    pub text: String,
}

/// What the preprocessor could not settle, reported rather than guessed.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Unsettled {
    /// `$NAME` options tested but not in the environment map (each tests as unset), with how often.
    pub unset_options: BTreeMap<String, usize>,
    /// `INCLUDE` targets that do not exist (after `$NAME` expansion).
    pub missing_includes: Vec<String>,
    /// Directives left open at the end of a file (an `#IFDEF` without its `#ENDIF`).
    pub unclosed: Vec<String>,
    /// Files that are scripts (first line `#! tvf`): a Tcl program that writes rules, not rule text. Not read
    /// here; listed so a caller knows the deck is incomplete without a script front end.
    pub scripts: Vec<String>,
}

/// A statement of the active deck.
#[derive(Debug, Clone, PartialEq)]
pub enum Stmt {
    /// A rule check: its name, description lines, and the statements of its body.
    Rule { name: String, desc: Vec<String>, body: Vec<Vec<Tok>>, at: (String, usize) },
    /// Any other statement, as tokens (`LAYER ...`, `X = ...`, specification statements).
    Plain { toks: Vec<Tok>, at: (String, usize) },
}

/// A token of a statement.
#[derive(Debug, Clone, PartialEq)]
pub enum Tok {
    Word(String),
    Num(f64),
    Str(String),
    Open,
    Close,
    /// `==`, `!=`, `<`, `<=`, `>`, `>=`, `=`, `[`, `]`, `,`, `+`, `-`, `*`, `/`, `!`, `&&`, `||`, `:`
    Sym(String),
}

/// Strip `//` and `/* */` comments, keeping quoted strings intact; `in_block` carries an open block comment
/// from one line to the next.
fn strip_comments(line: &str, in_block: &mut bool) -> String {
    let b: Vec<char> = line.chars().collect();
    let mut out = String::with_capacity(line.len());
    let (mut i, mut in_str) = (0, false);
    while i < b.len() {
        let next = b.get(i + 1).copied();
        if *in_block {
            if b[i] == '*' && next == Some('/') {
                *in_block = false;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if in_str {
            out.push(b[i]);
            in_str = b[i] != '"';
            i += 1;
            continue;
        }
        match (b[i], next) {
            ('/', Some('/')) => break,
            ('/', Some('*')) => {
                *in_block = true;
                i += 2;
            }
            (c, _) => {
                in_str = c == '"';
                out.push(c);
                i += 1;
            }
        }
    }
    out
}

/// `#IFDEF` argument truth: `name` alone is "defined"; `name value` compares, case-insensitively and with
/// quotes dropped. A `$NAME` reads the environment map; an unset option tests false and is recorded.
fn truth(args: &str, env: &HashMap<String, String>, defs: &HashMap<String, Option<String>>, un: &mut Unsettled) -> bool {
    let mut t = args.split_whitespace();
    let Some(name) = t.next() else { return false };
    let want = t.next().map(|v| v.trim_matches('"').to_ascii_uppercase());
    let have: Option<Option<String>> = if let Some(opt) = name.strip_prefix('$') {
        match env.get(opt) {
            Some(v) => Some(Some(v.clone())),
            None => {
                *un.unset_options.entry(opt.to_string()).or_default() += 1;
                return false;
            }
        }
    } else {
        defs.get(name).cloned()
    };
    match (have, want) {
        (None, _) => false,
        (Some(_), None) => true,
        (Some(v), Some(w)) => v.unwrap_or_default().trim_matches('"').to_ascii_uppercase() == w,
    }
}

fn expand(p: &str, env: &HashMap<String, String>) -> String {
    let mut out = String::new();
    let mut it = p.trim_matches('"').chars().peekable();
    while let Some(c) = it.next() {
        if c != '$' {
            out.push(c);
            continue;
        }
        let mut n = String::new();
        while let Some(&d) = it.peek() {
            if d.is_ascii_alphanumeric() || d == '_' {
                n.push(d);
                it.next();
            } else {
                break;
            }
        }
        match env.get(&n) {
            Some(v) => out.push_str(v),
            None => {
                out.push('$');
                out.push_str(&n);
            }
        }
    }
    out
}

/// Directive keyword of a line (`#ifdef` -> "IFDEF"), and its argument text.
fn directive(s: &str) -> Option<(String, &str)> {
    let r = s.strip_prefix('#')?;
    let end = r.find(char::is_whitespace).unwrap_or(r.len());
    Some((r[..end].to_ascii_uppercase(), r[end..].trim()))
}

/// Stage 1: the active lines of the deck rooted at `top`, includes read in place.
pub fn preprocess(top: &Path, env: &HashMap<String, String>) -> std::io::Result<(Vec<Line>, Unsettled)> {
    let mut st = Pre { env, defs: HashMap::new(), out: Vec::new(), un: Unsettled::default() };
    st.file(top, true)?;
    Ok((st.out, st.un))
}

struct Pre<'a> {
    env: &'a HashMap<String, String>,
    defs: HashMap<String, Option<String>>,
    out: Vec<Line>,
    un: Unsettled,
}

impl Pre<'_> {
    fn file(&mut self, path: &Path, top: bool) -> std::io::Result<()> {
        let bytes = std::fs::read(path)?;
        let text = String::from_utf8_lossy(&bytes);
        let name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        let first = text.lines().map(str::trim).find(|l| !l.is_empty()).unwrap_or("");
        if first.strip_prefix("#!").is_some_and(|r| r.trim().eq_ignore_ascii_case("tvf")) {
            self.un.scripts.push(name);
            return Ok(());
        }
        // (parent active, this branch taken)
        let mut stack: Vec<(bool, bool)> = Vec::new();
        let (mut act, mut depth, mut in_block) = (true, 0i64, false);
        for (no, raw) in text.lines().enumerate() {
            let line = strip_comments(raw, &mut in_block);
            let s = line.trim();
            if s.is_empty() {
                continue;
            }
            if let Some((d, arg)) = directive(s) {
                match d.as_str() {
                    "IFDEF" | "IFNDEF" => {
                        let v = truth(arg, self.env, &self.defs, &mut self.un) == (d == "IFDEF");
                        stack.push((act, v));
                        act = act && v;
                        continue;
                    }
                    "ELSE" => {
                        if let Some(top) = stack.last_mut() {
                            let (par, taken) = *top;
                            *top = (par, true);
                            act = par && !taken;
                        }
                        continue;
                    }
                    "ENDIF" => {
                        if let Some((par, _)) = stack.pop() {
                            act = par;
                        }
                        continue;
                    }
                    _ => {}
                }
                if !act {
                    continue;
                }
                match d.as_str() {
                    "DEFINE" => {
                        let mut t = arg.splitn(2, char::is_whitespace);
                        if let Some(n) = t.next().filter(|n| !n.is_empty()) {
                            let v = t.next().map(str::trim).filter(|v| !v.is_empty()).map(String::from);
                            self.defs.insert(n.to_string(), v);
                        }
                    }
                    "UNDEFINE" => {
                        if let Some(n) = arg.split_whitespace().next() {
                            self.defs.remove(n);
                        }
                    }
                    _ => {} // other directives (#PRAGMA ...) carry no state here
                }
                continue;
            }
            if !act {
                continue;
            }
            let head = s.split_whitespace().next().unwrap_or("");
            if depth == 0 && head.eq_ignore_ascii_case("INCLUDE") {
                let p = expand(s[head.len()..].trim(), self.env);
                let pb = PathBuf::from(&p);
                if pb.exists() {
                    self.file(&pb, false)?;
                } else {
                    self.un.missing_includes.push(p);
                }
                continue;
            }
            depth = (depth + s.matches('{').count() as i64 - s.matches('}').count() as i64).max(0);
            self.out.push(Line { file: name.clone(), no: no + 1, text: line.trim_end().to_string() });
        }
        if !stack.is_empty() {
            self.un.unclosed.push(format!("{name}: {} open", stack.len()));
        }
        let _ = top;
        Ok(())
    }
}

/// Cut one statement's text into tokens.
pub fn tokens(s: &str) -> Vec<Tok> {
    let b: Vec<char> = s.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c.is_whitespace() {
            i += 1;
        } else if c == '(' {
            out.push(Tok::Open);
            i += 1;
        } else if c == ')' {
            out.push(Tok::Close);
            i += 1;
        } else if c == '"' {
            let j = (i + 1..b.len()).find(|&j| b[j] == '"').unwrap_or(b.len());
            out.push(Tok::Str(b[i + 1..j].iter().collect()));
            i = j + 1;
        } else if c.is_ascii_digit() || (c == '.' && b.get(i + 1).is_some_and(char::is_ascii_digit)) {
            let mut j = i;
            while j < b.len() && (b[j].is_ascii_digit() || b[j] == '.') {
                j += 1;
            }
            // an exponent: 1e-3
            if j < b.len() && (b[j] == 'e' || b[j] == 'E') && b.get(j + 1).is_some_and(|d| d.is_ascii_digit() || *d == '-' || *d == '+') {
                j += 2;
                while j < b.len() && b[j].is_ascii_digit() {
                    j += 1;
                }
            }
            // a name that starts with a digit (`3PU_x`) is a word, not a number
            if j < b.len() && (b[j].is_ascii_alphabetic() || b[j] == '_') {
                let mut k = j;
                while k < b.len() && (b[k].is_ascii_alphanumeric() || b[k] == '_' || b[k] == '.') {
                    k += 1;
                }
                out.push(Tok::Word(b[i..k].iter().collect()));
                i = k;
                continue;
            }
            let t: String = b[i..j].iter().collect();
            out.push(t.parse::<f64>().map(Tok::Num).unwrap_or(Tok::Word(t)));
            i = j;
        } else if c.is_ascii_alphabetic() || c == '_' || c == '$' {
            let mut j = i + 1;
            while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == '_' || b[j] == '.' || b[j] == ':') {
                j += 1;
            }
            out.push(Tok::Word(b[i..j].iter().collect()));
            i = j;
        } else {
            let two: String = b[i..(i + 2).min(b.len())].iter().collect();
            if ["==", "!=", "<=", ">=", "&&", "||"].contains(&two.as_str()) {
                out.push(Tok::Sym(two));
                i += 2;
            } else {
                out.push(Tok::Sym(c.to_string()));
                i += 1;
            }
        }
    }
    out
}

fn opens(s: &str) -> i64 {
    // parentheses outside quoted strings
    let mut d = 0;
    let mut in_str = false;
    for c in s.chars() {
        match c {
            '"' => in_str = !in_str,
            '(' if !in_str => d += 1,
            ')' if !in_str => d -= 1,
            _ => {}
        }
    }
    d
}

/// The rule-check opener `NAME {` (optionally followed by an `@` description on the same line).
/// What follows `NAME {` on its own line.
enum Rest {
    Nothing,
    Desc(String),
    /// A body statement on the opener line (and the rule may close on it too).
    Body(String),
}

fn rule_open(s: &str) -> Option<(String, Rest)> {
    let (name, rest) = s.split_once('{')?;
    let name = name.trim();
    if name.is_empty() || name.contains(char::is_whitespace) || !name.chars().all(|c| c.is_ascii_alphanumeric() || "_.:-".contains(c)) {
        return None;
    }
    let rest = rest.trim();
    Some((name.to_string(), match rest.strip_prefix('@') {
        _ if rest.is_empty() => Rest::Nothing,
        Some(d) => Rest::Desc(d.trim().to_string()),
        None => Rest::Body(rest.to_string()),
    }))
}

/// Stage 2: the active lines cut into statements and rule checks.
pub fn statements(lines: &[Line]) -> (Vec<Stmt>, Vec<String>) {
    let mut out = Vec::new();
    let mut problems = Vec::new();
    let mut i = 0;
    // collect one statement starting at line i, joining lines while a parenthesis is open
    let gather = |i: &mut usize| -> (String, (String, usize)) {
        let at = (lines[*i].file.clone(), lines[*i].no);
        let mut s = lines[*i].text.trim().to_string();
        while opens(&s) > 0 && *i + 1 < lines.len() && !lines[*i + 1].text.trim().starts_with('}') {
            *i += 1;
            s.push(' ');
            s.push_str(lines[*i].text.trim());
        }
        *i += 1;
        (s, at)
    };
    while i < lines.len() {
        let s = lines[i].text.trim();
        if let Some((name, rest)) = rule_open(s) {
            let at = (lines[i].file.clone(), lines[i].no);
            let mut desc: Vec<String> = Vec::new();
            let mut body = Vec::new();
            let mut closed = false;
            match rest {
                Rest::Nothing => {}
                Rest::Desc(d) => desc.push(d),
                Rest::Body(b) => {
                    let st = b.strip_suffix('}').map(str::trim_end);
                    closed = st.is_some();
                    let st = st.unwrap_or(&b);
                    if opens(st) != 0 {
                        problems.push(format!("{}:{} rule {name}: statement on the opener line spans lines", at.0, at.1));
                    }
                    if !st.is_empty() {
                        body.push(tokens(st));
                    }
                }
            }
            i += 1;
            if closed {
                out.push(Stmt::Rule { name, desc, body, at });
                continue;
            }
            while i < lines.len() {
                let t = lines[i].text.trim();
                if t == "}" {
                    i += 1;
                    closed = true;
                    break;
                }
                if let Some(d) = t.strip_prefix('@') {
                    desc.push(d.trim().to_string());
                    i += 1;
                    continue;
                }
                let (st, _) = gather(&mut i);
                let st = st.trim_end_matches('}').trim_end().to_string();
                let ended = st.len() < lines[i - 1].text.trim().len() && lines[i - 1].text.trim().ends_with('}');
                if !st.is_empty() {
                    body.push(tokens(&st));
                }
                if ended {
                    closed = true;
                    break;
                }
            }
            if !closed {
                problems.push(format!("{}:{} rule {name}: no closing brace", at.0, at.1));
            }
            out.push(Stmt::Rule { name, desc, body, at });
            continue;
        }
        let (st, at) = gather(&mut i);
        if opens(&st) != 0 {
            problems.push(format!("{}:{} unbalanced parentheses", at.0, at.1));
        }
        out.push(Stmt::Plain { toks: tokens(&st), at });
    }
    (out, problems)
}

/// The names an expression may use as operands: layers declared by `LAYER name ...`, derived layers (the left
/// side of `name = ...`, in the deck or inside any rule body), and `VARIABLE name value` numbers.
#[derive(Debug, Default, Clone)]
pub struct Symbols {
    pub layers: std::collections::HashSet<String>,
    pub variables: std::collections::HashSet<String>,
}

fn word(t: &Tok) -> Option<&str> {
    if let Tok::Word(w) = t { Some(w) } else { None }
}

/// Stage 3a: the operand names of the whole deck.
pub fn symbols(stmts: &[Stmt]) -> Symbols {
    let mut sy = Symbols::default();
    let mut take = |toks: &[Tok]| match (toks.first().and_then(word), toks.get(1)) {
        (Some(n), Some(Tok::Sym(e))) if e == "=" => {
            sy.layers.insert(n.to_string());
        }
        (Some(h), Some(Tok::Word(n))) if h.eq_ignore_ascii_case("LAYER") && !n.eq_ignore_ascii_case("MAP") => {
            sy.layers.insert(n.clone());
        }
        (Some(h), Some(Tok::Word(n))) if h.eq_ignore_ascii_case("VARIABLE") => {
            sy.variables.insert(n.clone());
        }
        _ => {}
    };
    for st in stmts {
        match st {
            Stmt::Plain { toks, .. } => take(toks),
            Stmt::Rule { body, .. } => body.iter().for_each(|t| take(t)),
        }
    }
    sy
}

/// One item of an expression, classified by the symbol table rather than by a keyword list: a word that names
/// a layer is an operand, a word that names a variable is a value, and a run of any other words is one
/// keyword phrase (`NOT INSIDE`, `SINGULAR REGION`, `COIN INSIDE EDGE`).
#[derive(Debug, Clone, PartialEq)]
pub enum Item {
    Layer(String),
    Num(f64),
    Var(String),
    /// A quoted string (a cell or property name, or a layer named in quotes).
    Str(String),
    Words(Vec<String>),
    /// `<`, `<=`, `>`, `>=`, `==`, `!=`
    Cmp(String),
    /// A parenthesised sub-expression.
    Group(Vec<Item>),
    /// `[ ... ]` (edge and property brackets), kept as items.
    Bracket(Vec<Item>),
    /// Any other symbol (`,`, `+`, `-`, ...).
    Sym(String),
}

/// A keyword in its short spelling: the long and short spellings name the same operation (observed in public
/// decks and in a public translator's table).
fn canonical_word(w: &str) -> String {
    match w {
        "EXTERNAL" => "EXT",
        "INTERNAL" => "INT",
        "ENCLOSURE" => "ENC",
        "COINCIDENT" => "COIN",
        "PROJECTING" => "PROJ",
        "PARALLEL" => "PARA",
        "PERPENDICULAR" => "PERP",
        other => other,
    }
    .to_string()
}

/// Stage 3b: the items of one expression (tokens after `name =`, or a rule-body statement).
pub fn items(toks: &[Tok], sy: &Symbols) -> Vec<Item> {
    fn level(toks: &[Tok], i: &mut usize, sy: &Symbols, close: Option<&str>) -> Vec<Item> {
        let mut out: Vec<Item> = Vec::new();
        while *i < toks.len() {
            let t = &toks[*i];
            *i += 1;
            match t {
                Tok::Close if close == Some(")") => return out,
                Tok::Sym(c) if c == "]" && close == Some("]") => return out,
                Tok::Open => out.push(Item::Group(level(toks, i, sy, Some(")")))),
                Tok::Sym(c) if c == "[" => out.push(Item::Bracket(level(toks, i, sy, Some("]")))),
                Tok::Num(n) => out.push(Item::Num(*n)),
                Tok::Str(s) => out.push(Item::Str(s.clone())),
                Tok::Word(w) if sy.layers.contains(w) => out.push(Item::Layer(w.clone())),
                Tok::Word(w) if sy.variables.contains(w) => out.push(Item::Var(w.clone())),
                Tok::Word(w) => {
                    let k = canonical_word(&w.to_ascii_uppercase());
                    match out.last_mut() {
                        Some(Item::Words(run)) => run.push(k),
                        _ => out.push(Item::Words(vec![k])),
                    }
                }
                Tok::Sym(c) if ["<", "<=", ">", ">=", "==", "!="].contains(&c.as_str()) => out.push(Item::Cmp(c.clone())),
                Tok::Sym(c) => out.push(Item::Sym(c.clone())),
                Tok::Close => out.push(Item::Sym(")".into())), // unbalanced: kept visible
            }
        }
        out
    }
    let mut i = 0;
    level(toks, &mut i, sy, None)
}

/// The shape of an expression: layers as `L`, values as `n`, groups as `(..)` (their own shape inside).
pub fn signature(items: &[Item]) -> String {
    let mut v = Vec::new();
    for it in items {
        v.push(match it {
            Item::Layer(_) => "L".to_string(),
            Item::Num(_) | Item::Var(_) => "n".to_string(),
            Item::Str(_) => "s".to_string(),
            Item::Words(w) => w.join(" "),
            Item::Cmp(c) => c.clone(),
            Item::Group(g) => format!("({})", signature(g)),
            Item::Bracket(g) => format!("[{}]", signature(g)),
            Item::Sym(c) => c.clone(),
        });
    }
    v.join(" ")
}

/// The two stages in order.
pub fn read_deck(top: &Path, env: &HashMap<String, String>) -> std::io::Result<(Vec<Stmt>, Unsettled, Vec<String>)> {
    let (lines, un) = preprocess(top, env)?;
    let (stmts, problems) = statements(&lines);
    Ok((stmts, un, problems))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn deck(files: &[(&str, &str)]) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("deck-test-{}-{}", std::process::id(), files[0].1.len()));
        std::fs::create_dir_all(&dir).unwrap();
        for (n, t) in files {
            std::fs::write(dir.join(n), t.replace("@DIR", dir.to_str().unwrap())).unwrap();
        }
        dir.join(files[0].0)
    }

    fn env(kv: &[(&str, &str)]) -> HashMap<String, String> {
        kv.iter().map(|(k, v)| (k.to_string(), v.to_string())).collect()
    }

    fn rules(top: &Path, e: &HashMap<String, String>) -> Vec<String> {
        read_deck(top, e).unwrap().0.into_iter().filter_map(|s| if let Stmt::Rule { name, .. } = s { Some(name) } else { None }).collect()
    }

    /// Rule: `#IFDEF $OPT value` compares the option case-insensitively; `#ELSE` takes the other branch;
    /// nested blocks inside an inactive branch stay inactive whatever their own test says; an unset option
    /// tests false and is reported.
    #[test]
    fn conditionals_follow_options_and_nesting() {
        let top = deck(&[("top.cal", "#IFDEF $STACK a\nRA {\n}\n#ELSE\nRB {\n}\n#IFDEF $OTHER\nRX {\n}\n#ENDIF\n#ENDIF\n#IFNDEF $STACK\nRC {\n}\n#ENDIF\n")]);
        assert_eq!(rules(&top, &env(&[("STACK", "A")])), ["RA"], "value compare is case-insensitive");
        assert_eq!(rules(&top, &env(&[("STACK", "b"), ("OTHER", "1")])), ["RB", "RX"]);
        assert_eq!(rules(&top, &env(&[("STACK", "a"), ("OTHER", "1")])), ["RA"], "RX sits in the inactive #ELSE branch");
        let (_, un, _) = read_deck(&top, &env(&[])).unwrap();
        assert_eq!(un.unset_options.get("STACK"), Some(&2));
        // an #ELSE inside an inactive outer block stays inactive
        let t2 = deck(&[("t1b.cal", "#IFDEF $NO\n#IFDEF $ALSO_NO\nR1 {\n}\n#ELSE\nR2 {\n}\n#ENDIF\n#ENDIF\nR3 {\n}\n")]);
        assert_eq!(rules(&t2, &env(&[])), ["R3"], "R2's #ELSE sits under an inactive #IFDEF");
    }

    /// Rule: `#DEFINE` state set in one file is seen by the files included after it (include order), and
    /// `#UNDEFINE` clears it; `INCLUDE` expands `$NAME` from the environment.
    #[test]
    fn defines_carry_across_includes_in_order() {
        let top = deck(&[
            ("t2.cal", "#DEFINE FAST\nINCLUDE $D/a.cal\n#UNDEFINE FAST\nINCLUDE \"$D/a.cal\"\n"),
            ("a.cal", "#IFDEF FAST\nR1 {\n}\n#ELSE\nR2 {\n}\n#ENDIF\n"),
        ]);
        let d = top.parent().unwrap().to_str().unwrap().to_string();
        assert_eq!(rules(&top, &env(&[("D", &d)])), ["R1", "R2"]);
        let (_, un, _) = read_deck(&top, &env(&[])).unwrap();
        assert_eq!(un.missing_includes.len(), 2, "unexpanded $D: both includes reported missing");
    }

    /// Rule: comments go before anything else (a `{` in a comment opens nothing; `//` inside a string is text);
    /// a statement continues while a parenthesis is open; a rule body ends at its `}`; `@` lines are the
    /// description.
    #[test]
    fn statements_join_open_parens_and_bodies() {
        let top = deck(&[("t3.cal", "X = (A AND // {\n B)\nR1 { @ first\n  @ second\n  Y = A OR B\n  INT Y < 0.05 ABUT < 90 /* { */\n}\nLAYER M1 \"m1//x\" 10\n")]);
        let (st, _, probs) = read_deck(&top, &env(&[])).unwrap();
        assert!(probs.is_empty(), "{probs:?}");
        assert_eq!(st.len(), 3);
        let Stmt::Plain { toks, .. } = &st[0] else { panic!() };
        assert_eq!(toks.len(), 7, "X = ( A AND B ): {toks:?}");
        let Stmt::Rule { name, desc, body, .. } = &st[1] else { panic!() };
        assert_eq!((name.as_str(), desc.len(), body.len()), ("R1", 2, 2));
        assert_eq!(body[1][3], Tok::Num(0.05));
        let Stmt::Plain { toks, .. } = &st[2] else { panic!() };
        assert_eq!(toks[2], Tok::Str("m1//x".into()), "a string keeps its //");
    }

    /// Rule: comment stripping walks characters, so non-ASCII text in a comment or string is kept or dropped
    /// whole (no byte-boundary panic).
    #[test]
    fn non_ascii_in_comments_and_strings() {
        let mut b = false;
        assert_eq!(strip_comments("A \"µm//\" // naïve {", &mut b), "A \"µm//\" ");
        assert_eq!(strip_comments("X /* é */ Y", &mut b), "X  Y");
    }

    /// Rule: a file whose first non-empty line is `#! tvf` is a script (Tcl that writes rules); it is not read
    /// as rule text and is reported; the including deck carries on after it.
    #[test]
    fn script_files_are_reported_not_read() {
        let top = deck(&[("t5.cal", "INCLUDE $D/s.cal\nR1 {\n}\n"), ("s.cal", "\n#!  TVF\nRULECHECK X {\nR2 {\n}\n")]);
        let d = top.parent().unwrap().to_str().unwrap().to_string();
        let (st, un, probs) = read_deck(&top, &env(&[("D", &d)])).unwrap();
        assert_eq!(un.scripts, ["s.cal"]);
        assert!(probs.is_empty() && st.len() == 1, "only R1: {st:?}");
    }

    /// Rule (from usage; no spec is public): a word is an operand when the deck declares it as a layer, derives
    /// it (also inside a rule body), and a value when it is a VARIABLE; every other run of words is one keyword
    /// phrase; parentheses nest.
    #[test]
    fn items_classify_by_symbols() {
        let top = deck(&[("t6.cal", "LAYER M1 10\nVARIABLE S 0.05\nW = M1 NOT INSIDE (SIZE M1 BY S)\nR { X = M1 AND W\n EXT X M1 < S ABUT < 90 SINGULAR REGION }\n")]);
        let (st, _, _) = read_deck(&top, &env(&[])).unwrap();
        let sy = symbols(&st);
        let sig = |toks: &[Tok]| signature(&items(toks, &sy));
        let Stmt::Plain { toks, .. } = &st[2] else { panic!() };
        assert_eq!(sig(&toks[2..]), "L NOT INSIDE (SIZE L BY n)");
        let Stmt::Rule { body, .. } = &st[3] else { panic!() };
        assert_eq!(sig(&body[1]), "EXT L L < n ABUT < n SINGULAR REGION", "X is a rule-local layer");
        assert!(sy.layers.contains("X") && sy.variables.contains("S"));
        assert_eq!(sig(&crate::deck::tokens("external X M1 < S projecting > 0")), "EXT L L < n PROJ > n", "long spellings read as short");
    }

    /// Rule: a closing brace on the last body line ends the rule; a name starting with a digit is a word.
    #[test]
    fn tokens_and_inline_close() {
        let top = deck(&[("t4.cal", "R9 {\n  3PU_A NOT B }\nZ = C\n")]);
        let (st, _, probs) = read_deck(&top, &env(&[])).unwrap();
        assert!(probs.is_empty(), "{probs:?}");
        assert_eq!(st.len(), 2);
        let Stmt::Rule { body, .. } = &st[0] else { panic!() };
        assert_eq!(body[0], vec![Tok::Word("3PU_A".into()), Tok::Word("NOT".into()), Tok::Word("B".into())]);
    }
}
