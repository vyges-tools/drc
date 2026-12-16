//! `mask-check` results as events (`vyges-events/1.0`), in the order they are best debugged.
//!
//! A colouring error can be the effect of another one: a line end too close to the other mask
//! also closes an odd cycle, and so does a notch too narrow for one mask. The log therefore lists
//! the causes first ([`debug_rank`]); the report and the results database keep the rule file's
//! order. Nothing here decides what is an error.
//!
//! One event per result, at most [`MAX_PER_RULE`] per rule and then one line saying how many more
//! there are, and a closing `DRC-MASK-DONE` event, so a run that found nothing still says what it
//! checked. `code` names the rule's kind (the clustering key), `objects` the rule itself.

use vyges_events::{Event, Severity};

use crate::mask_rules::{Marker, RuleResult};

const TOOL: &str = "vyges-drc";

/// Results of one rule logged one by one; the rest are counted (all are in the report).
pub const MAX_PER_RULE: usize = vyges_events::logger::MAX_MESSAGE_PRINT as usize;

/// Where a rule kind stands in the debug order, causes before effects:
/// 1. two masks too close (no colouring helps, and it closes false odd cycles);
/// 2. a notch within one polygon (the same);
/// 3. the two masks meeting: a stitch (or its geometry), or a shape given both colours;
/// 4. an odd cycle;
/// 5. shapes of one mask too close, which an uncolourable group leaves behind;
/// 6. everything else: the shape of the metal on one mask, and colour balance.
pub fn debug_rank(kind: &str) -> u8 {
    match kind {
        "space2" => 1,
        "notch" => 2,
        "stitch" | "stitchenc" | "kiss" | "stitchvertex" | "stitchstep" => 3,
        "oddcycle" => 4,
        "space" | "eol" | "endside" | "widespace" | "joint" | "sandwich" => 5,
        _ => 6,
    }
}

fn place(m: &Marker) -> String {
    match m {
        Marker::Edges { a, b, value } => format!(
            "edges ({} {} {} {}) and ({} {} {} {}), measured {value}",
            a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]
        ),
        Marker::Cycle { boxes } => {
            let b: Vec<String> = boxes.iter().map(|r| format!("({} {} {} {})", r.x0, r.y0, r.x1, r.y1)).collect();
            format!("{} shapes: {}", boxes.len(), b.join(" "))
        }
        Marker::Window { rect: r, ppm } => format!("window ({} {} {} {}), {ppm} ppm", r.x0, r.y0, r.x1, r.y1),
        Marker::Shape { rect: r, value } => format!("shape ({} {} {} {}), measured {value}", r.x0, r.y0, r.x1, r.y1),
    }
}

/// The events of one run, in debug order; rules of one rank stay in the rule file's order.
pub fn events(results: &[RuleResult]) -> Vec<Event> {
    let mut order: Vec<&RuleResult> = results.iter().filter(|r| !r.markers.is_empty()).collect();
    order.sort_by_key(|r| debug_rank(r.kind)); // stable
    let mut out = Vec::new();
    for r in order {
        let event = |text: String| {
            Event::new(TOOL, Severity::Warn, text)
                .with_code(format!("DRC-MASK-{}", r.kind.to_uppercase()))
                .with_objects(vec![format!("rule:{}", r.name)])
        };
        for m in r.markers.iter().take(MAX_PER_RULE) {
            let tag = if r.severity == crate::mask_rules::Severity::Warning { ", warning" } else { "" };
            out.push(event(format!("{} ({}, limit {}{tag}): {}", r.name, r.kind, r.limit, place(m))));
        }
        if r.markers.len() > MAX_PER_RULE {
            out.push(event(format!("{}: {} more result(s) not logged, all in the report", r.name, r.markers.len() - MAX_PER_RULE)));
        }
    }
    let found: usize = results.iter().map(|r| r.markers.len()).sum();
    let checked = results.iter().filter(|r| r.checked).count();
    // a run that checked nothing is not a clean one
    let severity = if found > 0 || checked == 0 { Severity::Warn } else { Severity::Info };
    let text = format!("mask-check complete: {found} result(s), {checked} rule(s) checked, {} not checked", results.len() - checked);
    out.push(Event::new(TOOL, severity, text).with_code("DRC-MASK-DONE"));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule(name: &str, kind: &'static str, markers: usize) -> RuleResult {
        let m = Marker::Edges { a: [0, 0, 0, 9], b: [5, 0, 5, 9], value: 5 };
        RuleResult {
            name: name.into(),
            kind,
            severity: crate::mask_rules::Severity::Error,
            limit: 10,
            checked: kind != "notchecked",
            why_not: None,
            markers: vec![m; markers],
            measured: 0,
            range_ppm: None,
        }
    }

    fn codes(e: &[Event]) -> Vec<&str> {
        e.iter().map(|e| e.code.as_deref().unwrap()).collect()
    }

    /// Causes come before effects whatever order the rule file has, two rules of one rank stay in
    /// file order, and a clean rule logs nothing.
    #[test]
    fn causes_are_logged_before_effects() {
        let r = [
            rule("W", "width", 1),
            rule("S.B", "space", 1),
            rule("S.A", "eol", 1),
            rule("C", "oddcycle", 1),
            rule("X", "stitch", 1),
            rule("N", "notch", 1),
            rule("CLEAN", "space2", 0),
            rule("D", "space2", 1),
        ];
        let e = events(&r);
        assert_eq!(
            codes(&e),
            ["DRC-MASK-SPACE2", "DRC-MASK-NOTCH", "DRC-MASK-STITCH", "DRC-MASK-ODDCYCLE", "DRC-MASK-SPACE", "DRC-MASK-EOL", "DRC-MASK-WIDTH", "DRC-MASK-DONE"]
        );
        assert_eq!(e[0].objects, ["rule:D"]);
        assert_eq!(e[0].raw_msg, "D (space2, limit 10): edges (0 0 0 9) and (5 0 5 9), measured 5");
        assert_eq!(e[7].raw_msg, "mask-check complete: 7 result(s), 8 rule(s) checked, 0 not checked");
    }

    /// A rule with more results than the limit says how many it left out, and does not use up
    /// another rule's share.
    #[test]
    fn the_limit_is_per_rule_and_is_said() {
        let e = events(&[rule("A", "space", MAX_PER_RULE + 3), rule("B", "space", 1)]);
        assert_eq!(e.len(), MAX_PER_RULE + 1 + 1 + 1);
        assert_eq!(e[MAX_PER_RULE].raw_msg, "A: 3 more result(s) not logged, all in the report");
        assert_eq!(e[MAX_PER_RULE + 1].objects, ["rule:B"]);
        assert_eq!(events(&[rule("A", "space", MAX_PER_RULE)]).len(), MAX_PER_RULE + 1);
    }

    /// A clean run says what it checked; a run that checked nothing is a warning.
    #[test]
    fn a_run_always_closes_with_what_it_checked() {
        let clean = events(&[rule("A", "space", 0), rule("O", "notchecked", 0)]);
        assert_eq!((clean.len(), clean[0].severity), (1, Severity::Info));
        assert_eq!(clean[0].raw_msg, "mask-check complete: 0 result(s), 1 rule(s) checked, 1 not checked");
        assert_eq!(events(&[rule("O", "notchecked", 0)])[0].severity, Severity::Warn);
    }
}
