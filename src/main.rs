//! vyges-drc CLI.
//!
//!   vyges-drc check GDS --rules DECK [--top CELL] [-o OUT] [--json] [--fail-on-violation]
//!   vyges-drc demo  [--json]                                     built-in layout
//!
//! Exit codes: 0 clean · 1 runtime error · 2 usage · 3 violations found
//! (only with --fail-on-violation).

use std::process::exit;

use vyges_drc::cluster;
use vyges_drc::drc::{self, Violation};
use vyges_drc::layout::gds::Library;
use vyges_drc::rules::Rules;
use vyges_drc::views;

/// A diagnostic as a structured event (`DRC-ERROR`, or `DRC-WARNING` for a warning; `vyges-events/1.0`)
/// instead of a bare stderr line; text after a blank line (the usage) stays plain help.
fn diag_line(msg: String) {
    let (head, help) = match msg.split_once("\n\n") {
        Some((h, rest)) => (h.to_string(), Some(rest.to_string())),
        None => (msg, None),
    };
    let (warn, note) = (head.starts_with("warning: "), head.starts_with("note: "));
    let text = ["error: ", "warning: ", "note: "].iter().find_map(|p| head.strip_prefix(p)).unwrap_or(&head).to_string();
    // `note: ` is a fact about the run, not a fault (an info event); anything else unprefixed is an error
    let (severity, code) = if note {
        (vyges_events::Severity::Info, "DRC-NOTE")
    } else if warn {
        (vyges_events::Severity::Warn, "DRC-WARNING")
    } else {
        (vyges_events::Severity::Error, "DRC-ERROR")
    };
    vyges_events::emit(&vyges_events::Event::new("vyges-drc", severity, text).with_code(code));
    if let Some(h) = help {
        eprintln!("{h}");
    }
}

macro_rules! diag {
    ($($t:tt)*) => { diag_line(format!($($t)*)) };
}


const USAGE: &str = "\
vyges loom drc — geometric design-rule check (GDS/OASIS + rule deck -> violations)

usage:
  vyges loom drc check GDS --rules DECK [--top CELL] [--rdb OUT.rdb] [-o OUT] [--json] [--fail-on-violation]
  vyges loom drc fill  GDS --rules DECK [--top CELL] -o OUT.gds     # metal-fill generator
  vyges loom drc demo  [--json]
  vyges loom drc mask-check GDS --rules FILE.mprules [--top CELL] [--rdb OUT.rdb] [-o OUT] [--json] [--fail-on-violation]
                        # named multi-patterning rules (same-mask, mask-to-mask, line end,
                        # odd cycle) from a rule file; --rdb writes the ASCII results database

The input layout may be GDSII (.gds) or OASIS (.oas/.oasis) — picked by extension.

flags:
  --rules DECK          the .drc rule deck (required for `check` / `fill`)
  --pdk NAME            resolve the deck from pdk-store (drc_deck) instead of --rules
  --top CELL            top cell to flatten (default: the sole cell)
  -o FILE               write the report (or, for `fill`, the filled GDS) to FILE
  --rdb FILE            write every violation as an ASCII results database (KLayout's marker
                        browser reads it); the text report lists the first 200
  --json                machine-readable JSON instead of text
  --progress            a line on stderr for each finished step of `check`
  --threads N           threads for `check` (default: all) and `deck-check` (default: the physical cores,
                        at most the suite's cap); the report does not depend on it, the memory of
                        `deck-check` does
  --fail-on-violation   exit 3 when any violation is found (CI gate); mask-check: a rule with
                        severity=warning (a recommended rule) is reported, never fails
  --views DIR    render ranked violation views (PNG) into DIR — diagnostic evidence,
                 not sign-off; capped, and the number dropped is reported
  --describe            print a machine-readable JSON description of the command
  -h, --help · -V, --version
";

/// Machine-readable description of `vyges-drc check` for tooling that drives the
/// command programmatically (parameters, how to build the invocation, output).
const DESCRIBE: &str = r#"{
  "schema": "vyges-tool-descriptor/1.1",
  "name": "drc",
  "summary": "geometric design-rule check (GDS/OASIS layout + rule deck)",
  "maturity": "structured",
  "provenance_limitations": [
      "input_hash covers the argument vector, not the content of the GDS or rule deck it names.",
      "A rule deck that includes other decks is not enumerated, so those are outside the hash."
  ],
  "invocation": {
    "args_template": ["check", "{gds}", "--rules", "{deck}"],
    "optional": [ { "arg": "top", "flag": "--top" }, { "arg": "out", "flag": "-o" }, { "arg": "rdb", "flag": "--rdb" } ],
    "emits_json": true
  },
  "inputs": {
    "type": "object",
    "required": ["gds", "deck"],
    "properties": {
      "gds":  { "type": "string", "description": "layout file to check (.gds or .oas)" },
      "deck": { "type": "string", "description": "the .drc rule deck" },
      "top":  { "type": "string", "description": "top cell to flatten (default: the sole cell)" },
      "out":  { "type": "string", "description": "write the report to FILE instead of stdout" },
      "rdb":  { "type": "string", "description": "write every violation as an ASCII results database to FILE" }
    }
  },
  "artifacts": [
    { "role": "drc_report", "field": "report_path" },
    { "role": "drc_view",   "field": "view_paths" }
  ],
  "assertion": {
    "id": "drc-clean",
    "field": "clean",
    "pass_when": { "is_true": true },
    "summary_field": "verdict_summary"
  }
}
"#;

/// The grouped view, ahead of the flat list.
///
/// A flat list of thousands of violations hides its own shape: the first screenful is one
/// defect repeated, and the single catastrophic one is somewhere past the truncation. Both
/// orderings are printed because neither answers the other's question — count says what to
/// fix to clear the report, severity says what is most broken.
fn render_clusters(viols: &[Violation]) -> String {
    let by_count = cluster::cluster(viols);
    if by_count.len() < 2 {
        return String::new(); // one group is not a summary, it is the list again
    }
    let row = |c: &cluster::Cluster| {
        let spread = if c.distinct_values == 1 {
            " (one repeated value)".to_string()
        } else {
            format!(" ({} distinct values)", c.distinct_values)
        };
        format!(
            "    {:<9} layer {:<4} {:>6} ×   worst {} vs {}  (misses by {:.0}%){}\n",
            c.rule,
            c.layer,
            c.count,
            c.value,
            c.limit,
            c.severity * 100.0,
            spread
        )
    };
    let mut s = String::from("\n  most occurrences:\n");
    for c in by_count.iter().take(8) {
        s.push_str(&row(c));
    }
    // Only worth printing when it actually differs; an identical list twice is noise.
    let by_sev = cluster::by_severity(&by_count);
    let same = by_sev
        .iter()
        .zip(by_count.iter())
        .all(|(a, b)| a.rule == b.rule && a.layer == b.layer);
    if !same {
        s.push_str("\n  worst misses:\n");
        for c in by_sev.iter().take(8) {
            s.push_str(&row(c));
        }
    }
    s.push('\n');
    s
}

/// What a run did not establish: the layers no rule examines and the checked layers whose shapes
/// were not all measured as drawn. Empty when the run covers the layout.
fn gaps(unchecked: usize, inexact: usize) -> String {
    let mut g = Vec::new();
    if unchecked > 0 {
        g.push(format!("{unchecked} layer(s) unexamined"));
    }
    if inexact > 0 {
        g.push(format!("{inexact} layer(s) with shapes not measured as drawn"));
    }
    g.join("; ")
}

fn render_text(viols: &[Violation], db_unit: f64, unchecked: usize, inexact: usize) -> String {
    let um = |dbu: i64| dbu as f64 * db_unit * 1e6; // DB units -> µm
    let mut s = String::new();
    if viols.is_empty() {
        // "CLEAN" over unexamined layers is the wrong word. Nothing was found, but not
        // everything was looked at, and the headline is what gets quoted.
        if unchecked > 0 || inexact > 0 {
            s.push_str(&format!(
                "vyges-drc — INCONCLUSIVE ?  (no violations on the checked layers; \
                 {})\n",
                gaps(unchecked, inexact)
            ));
        } else {
            s.push_str("vyges-drc — CLEAN ✓  (no violations)\n");
        }
        return s;
    }
    s.push_str(&format!("vyges-drc — {} violation(s) ✗\n", viols.len()));
    s.push_str(&render_clusters(viols));
    for v in viols.iter().take(200) {
        let at = format!("({},{})-({},{})", v.a.x0, v.a.y0, v.a.x1, v.a.y1);
        // the measured-vs-bound clause, in the rule's own unit
        let clause = match v.rule {
            "area" => format!("{} dbu² < min {} dbu²", v.value, v.limit),
            "density" if v.value < v.limit => format!("{}% coverage < min {}%", v.value, v.limit),
            "density" => format!("{}% coverage > max {}%", v.value, v.limit),
            // antenna: value / limit are centi-ratio (ratio × 100)
            "antenna" => format!(
                "ratio {:.2} > max {:.2}",
                v.value as f64 / 100.0,
                v.limit as f64 / 100.0
            ),
            // enclosure: value < 0 is the "not enclosed at all" sentinel
            "enclosure" if v.value < 0 => format!("not enclosed (need {} margin)", v.limit),
            "enclosure" => format!("enclosure {} dbu < min {}", v.value, v.limit),
            // span: value is the total edge deviation from spanning the metal width
            "span" => format!(
                "cut off metal-width by {} dbu (edges not coincident)",
                v.value
            ),
            // venc: value < 0 is the "not enclosed by a single outer" sentinel
            "venc" if v.value < 0 => format!(
                "not enclosed by a single outer (need {} on one axis)",
                v.limit
            ),
            "venc" => format!(
                "enclosure {} dbu < required {} on any single axis",
                v.value, v.limit
            ),
            // grid: the offending vertex is carried in the location field
            "grid" => "off-grid vertex".to_string(),
            // track: a min-width wire off the routing-track centerline grid
            "track" => "min-width wire off the routing-track centerline".to_string(),
            // corner: a via corner not on the merged outer (metal) boundary
            "corner" => "via corner departs the metal boundary on both edges".to_string(),
            // sep: directional edge-to-edge spacing (tip-to-side / tip-to-tip)
            "sep" => format!("edge spacing {} dbu < min {}", v.value, v.limit),
            // c2c: corner-to-corner spacing
            "c2c" => format!("corner-to-corner {} dbu < min {}", v.value, v.limit),
            // runlen: parallel run too short at tight spacing
            "runlen" => format!("parallel run {} dbu < min {}", v.value, v.limit),
            // width / space: linear DB units, show µm too
            _ => format!("{} dbu ({:.4} µm) < min {}", v.value, um(v.value), v.limit),
        };
        match v.b {
            None if v.rule == "density" => s.push_str(&format!(
                "  density layer {}: {clause} in window {at}\n",
                v.layer
            )),
            None if v.rule == "antenna" => s.push_str(&format!(
                "  antenna layer {}: {clause} on net {at}\n",
                v.layer
            )),
            None => s.push_str(&format!(
                "  {} layer {}: {clause} at {at}\n",
                v.rule, v.layer
            )),
            Some(b) if v.rule == "span" => s.push_str(&format!(
                "  span layer {}: {clause} — cut {at} on metal ({},{})-({},{})\n",
                v.layer, b.x0, b.y0, b.x1, b.y1
            )),
            Some(b) => s.push_str(&format!(
                "  {} layer {}: {clause} between {at} and ({},{})-({},{})\n",
                v.rule, v.layer, b.x0, b.y0, b.x1, b.y1
            )),
        }
    }
    if viols.len() > 200 {
        s.push_str(&format!("  … {} more\n", viols.len() - 200));
    }
    s
}

/// The `coverage` note of the machine payload; as [`gaps`], in full sentences.
fn note(unchecked: usize, inexact: usize) -> String {
    let mut n = Vec::new();
    if unchecked > 0 {
        n.push(format!("{unchecked} layer(s) carry geometry that no rule in this deck examines"));
    }
    if inexact > 0 {
        n.push(format!("{inexact} checked layer(s) have path shapes, or angled or curved shapes under a rule that takes their bounding box, so were not measured as drawn"));
    }
    n.join("; ")
}

/// The machine payload.
///
/// `clean` is the assertion field, and it is emitted **only when this run can conclude**.
/// The three cases, and why they differ:
///
/// | violations | coverage | `clean` | verdict |
/// |---|---|---|---|
/// | some | any | `false` | fail — a defect on a checked layer is conclusive whatever else went unchecked |
/// | none | complete | `true` | pass |
/// | none | partial | *omitted* | unknown — nothing was found, but not everything was looked at |
///
/// Omitting the field is not a trick: the envelope reads an unreadable verdict field as
/// "evidence indeterminate", which is exactly what a clean result over unexamined layers is.
/// Reporting `clean: true` there would be the tool asserting something it did not establish.
/// `verdict_summary` always says which case this is, so the status is never bare.
fn render_json(viols: &[Violation], unchecked: usize, inexact: usize) -> String {
    let partial = unchecked > 0 || inexact > 0;
    let mut s = String::from("{\n");
    // A defect found on a layer that WAS checked stands on its own; incomplete coverage can
    // only ever downgrade a pass, never upgrade or excuse a failure.
    let verdict = if !viols.is_empty() {
        format!("{} violation(s) found", viols.len())
    } else if partial {
        format!(
            "no violations on the checked layers, but {} — this run did not establish that the layout is clean",
            note(unchecked, inexact)
        )
    } else {
        "no violations; every layer with geometry was examined".to_string()
    };
    // `clean` states what the checks found, always. It is honest on its own terms: there
    // were no violations *on what was checked*.
    //
    // Whether that amounts to a pass is a separate question, answered by `coverage`. The
    // envelope downgrades a held assertion over incomplete coverage to `unknown` (#72), so
    // this engine reports two facts and asserts neither over the other. An earlier version
    // omitted `clean` on a partial run to force the same verdict; it worked, but threw away
    // the "no violations were found" fact on the way, leaving a consumer unable to tell a
    // partial-but-clean run from one that produced no verdict at all.
    s.push_str(&format!("  \"clean\": {},\n", viols.is_empty()));
    s.push_str(&format!(
        "  \"coverage\": {{\"complete\": {}, \"note\": \"{}\"}},\n",
        !partial,
        if partial {
            note(unchecked, inexact)
        } else {
            "every layer with geometry was examined by at least one rule".to_string()
        }
    ));
    s.push_str(&format!("  \"verdict_summary\": \"{verdict}\",\n"));
    s.push_str(&format!("  \"unchecked_layers\": {unchecked},\n"));
    s.push_str(&format!("  \"inexact_layers\": {inexact},\n"));
    s.push_str(&format!("  \"violations\": {},\n", viols.len()));
    let clusters = cluster::cluster(viols);
    s.push_str("  \"clusters\": [\n");
    for (i, c) in clusters.iter().enumerate() {
        let comma = if i + 1 < clusters.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"rule\": \"{}\", \"layer\": {}, \"count\": {}, \"distinct_values\": {}, \
             \"value\": {}, \"limit\": {}, \"severity\": {:.6}, \
             \"worst\": [{}, {}, {}, {}], \"extent\": [{}, {}, {}, {}]}}{}\n",
            c.rule,
            c.layer,
            c.count,
            c.distinct_values,
            c.value,
            c.limit,
            c.severity,
            c.worst.x0,
            c.worst.y0,
            c.worst.x1,
            c.worst.y1,
            c.extent.x0,
            c.extent.y0,
            c.extent.x1,
            c.extent.y1,
            comma
        ));
    }
    s.push_str("  ],\n");
    s.push_str("  \"items\": [\n");
    for (i, v) in viols.iter().enumerate() {
        let comma = if i + 1 < viols.len() { "," } else { "" };
        let r = |r: &vyges_drc::layout::geom::Rect| format!("[{}, {}, {}, {}]", r.x0, r.y0, r.x1, r.y1);
        let b = v.b.as_ref().map_or("null".to_string(), r);
        let edges = v.edges.map_or("null".to_string(), |[e, f]| {
            format!("[[{}, {}, {}, {}], [{}, {}, {}, {}]]", e[0], e[1], e[2], e[3], f[0], f[1], f[2], f[3])
        });
        s.push_str(&format!(
            "    {{\"rule\": \"{}\", \"layer\": {}, \"value\": {}, \"limit\": {}, \"a\": {}, \"b\": {b}, \"edges\": {edges}}}{}\n",
            v.rule, v.layer, v.value, v.limit, r(&v.a), comma
        ));
    }
    s.push_str("  ]\n}\n");
    s
}

fn opt(args: &[String], name: &str) -> Option<String> {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1).cloned())
}

/// The first argument after the file that is none of the command's options, or an option without its value. A
/// mistyped option left unread would run something else than was asked for, and look like the answer to it.
fn stray_argument(args: &[String], valued: &[&str], flags: &[&str]) -> Option<String> {
    let mut rest = args.iter().skip(2);
    while let Some(a) = rest.next() {
        if valued.contains(&a.as_str()) {
            if rest.next().is_none_or(|v| v.starts_with("--")) {
                return Some(format!("{a} needs a value"));
            }
        } else if !flags.contains(&a.as_str()) {
            return Some(format!("unknown argument {a}"));
        }
    }
    None
}

/// Resolve a PDK collateral key (e.g. `drc_deck`) to a concrete path via the
/// installed `vyges-pdk-store` resolver — the PDK adapter. Prefers the sibling
/// binary next to this one, else falls back to PATH. Returns None if unavailable.
/// Resolve a PDK collateral key (e.g. `drc_deck`) via the shared foundation
/// resolver (the `pdk-store` adapter, with `$VYGES_PLUGIN` fallback + detailed
/// errors). See `vyges_layout::pdk::resolve`.
fn pdk_resolve(pdk: &str, key: &str) -> Result<String, String> {
    vyges_layout::pdk::resolve(pdk, key, None)
}

/// The DRC deck: from `--rules DECK`, else resolved from `--pdk NAME` (drc_deck).
/// Exits with a clear message when `--pdk` is given but cannot be resolved.
fn deck_arg(args: &[String]) -> Option<String> {
    if let Some(r) = opt(args, "--rules") {
        return Some(r);
    }
    if let Some(p) = opt(args, "--pdk") {
        match pdk_resolve(&p, "drc_deck") {
            Ok(d) => return Some(d),
            Err(e) => {
                diag!("error: {e}");
                exit(2);
            }
        }
    }
    None
}

/// Emit the vyges-events causal trail — one event per DRC violation + a completion event.
/// Written to stderr (the default sink) so it never mixes with the report (stdout / -o).
/// `code` (DRC-<RULE>) is the clustering key; `objects` (layer) is the cross-stage co-ref key.
fn emit_events(viols: &[Violation]) {
    use vyges_events::{emit, Event, Severity};
    for v in viols {
        emit(
            &Event::new(
                "vyges-drc",
                Severity::Warn,
                format!(
                    "{} violation on layer {}: value {} vs limit {}",
                    v.rule, v.layer, v.value, v.limit
                ),
            )
            .with_code(format!("DRC-{}", v.rule.to_uppercase()))
            .with_objects(vec![format!("layer:{}", v.layer)]),
        );
    }
    emit(
        &Event::new(
            "vyges-drc",
            if viols.is_empty() {
                Severity::Info
            } else {
                Severity::Warn
            },
            format!("drc check complete: {} violation(s)", viols.len()),
        )
        .with_code("DRC-DONE"),
    );
}

/// Add `"report_path"` to a `--json` payload so the result says where its report landed.
///
/// String surgery rather than a JSON round-trip because this crate is std-only. Inserting
/// after the opening brace keeps every existing field untouched; an empty object gets no
/// trailing comma.
/// Splice the rendered view paths into the JSON payload as `view_paths`.
///
/// An array, in ranking order: the descriptor declares one `drc_view` artifact whose field
/// yields many paths, so the envelope hashes each of them centrally rather than this engine
/// hashing its own output and reporting it pre-digested.
fn with_view_paths(json: &str, views: &[views::View], provenance: &str) -> String {
    let Some(rest) = json.trim_start().strip_prefix('{') else {
        return json.to_string();
    };
    let list = views
        .iter()
        .map(|v| {
            let esc = v.path.replace('\\', "\\\\").replace('"', "\\\"");
            format!("\"{esc}\"")
        })
        .collect::<Vec<_>>()
        .join(", ");
    let sep = if rest.trim_start().starts_with('}') {
        ""
    } else {
        ","
    };
    let esc_prov = provenance.replace('\\', "\\\\").replace('"', "\\\"");
    // The provenance rides even when nothing was rendered: it describes the CHECK — which
    // deck, how many rules, and which layers went unexamined — not the pictures. A machine
    // consumer reading only this JSON needs it either way, and it is the PARTIAL COVERAGE
    // clause that decides whether "clean" means anything.
    if views.is_empty() {
        return format!("{{\"provenance\": \"{esc_prov}\"{sep}{rest}");
    }
    let esc_disc = views::DISCLAIMER.replace('"', "\\\"");
    format!(
        "{{\"view_paths\": [{list}], \"views_disclaimer\": \"{esc_disc}\", \
         \"provenance\": \"{esc_prov}\"{sep}{rest}"
    )
}

fn with_report_path(json: &str, path: Option<&str>) -> String {
    let (Some(p), Some(rest)) = (path, json.trim_start().strip_prefix('{')) else {
        return json.to_string();
    };
    let esc = p.replace('\\', "\\\\").replace('"', "\\\"");
    let sep = if rest.trim_start().starts_with('}') {
        ""
    } else {
        ","
    };
    format!("{{\"report_path\": \"{esc}\"{sep}{rest}")
}

// On Linux the whole binary (Rust, C and C++) allocates through TCMalloc, as the reference does: naming
// the crate links it in place of `malloc` and `operator new`. See Cargo.toml for the pin.
// Not when this file is built into the library as `cli_main` (feature `suite`): the suite's binaries link
// it themselves.
#[cfg(all(feature = "tcmalloc", not(feature = "suite")))]
extern crate vyges_tcmalloc_lib;

/// `mask-check`: the named rules of a `.mprules` file over a layout. Exit 0 clean, 3 with
/// results and `--fail-on-violation`, 1 on unreadable input, 2 on bad usage.
fn mask_check(args: &[String], json: bool, fail_on: bool) {
    use vyges_drc::mask_rules;
    let Some(gds) = args.get(1).filter(|a| !a.starts_with('-')) else {
        diag!("error: `mask-check` needs a GDS path\n{USAGE}");
        exit(2);
    };
    let Some(file) = opt(args, "--rules") else {
        diag!("error: `mask-check` needs --rules FILE.mprules\n{USAGE}");
        exit(2);
    };
    let lib = Library::load_any(gds).unwrap_or_else(|e| {
        diag!("error: {gds}: {e}");
        exit(1);
    });
    let text = std::fs::read_to_string(&file).unwrap_or_else(|e| {
        diag!("error: {file}: {e}");
        exit(1);
    });
    let rules = mask_rules::parse(&text).unwrap_or_else(|e| {
        diag!("error: {file}: {e}");
        exit(1);
    });
    let top = opt(args, "--top");
    let res = mask_rules::check(&lib, top.as_deref(), &rules).unwrap_or_else(|e| {
        diag!("error: {e}");
        exit(1);
    });
    let top_name = top.unwrap_or_else(|| lib.cells.last().map(|c| c.name.clone()).unwrap_or_default());
    // DB units per micron, the results database's precision
    let precision = (1e-6 / lib.db_unit).round() as u32;
    if let Some(p) = opt(args, "--rdb") {
        std::fs::write(&p, mask_rules::write_rdb(&res, &top_name, precision)).unwrap_or_else(|e| {
            diag!("error: {p}: {e}");
            exit(1);
        });
    }
    // the log on stderr, causes before effects; the report goes to stdout / -o in rule order
    for e in vyges_drc::mask_log::events(&res) {
        vyges_events::emit(&e);
    }
    let found: usize = res.iter().map(|r| r.markers.len()).sum();
    // a recommended rule (`severity=warning`) is reported, never fails the run
    let warnings: usize = res.iter().filter(|r| r.severity == vyges_drc::mask_rules::Severity::Warning).map(|r| r.markers.len()).sum();
    let errors = found - warnings;
    let checked = res.iter().filter(|r| r.checked).count();
    // 🔑 a pass word never comes from a run that did nothing: no checked rule is its own status
    let status = if checked == 0 {
        "nothing_checked"
    } else if found == 0 {
        "clean"
    } else if errors == 0 {
        "warnings"
    } else {
        "results"
    };
    let text = if json {
        // std-only crate: JSON by hand; rule names and reasons are escaped
        let q = |s: &str| -> String {
            let mut o = String::from("\"");
            for c in s.chars() {
                match c {
                    '"' => o.push_str("\\\""),
                    '\\' => o.push_str("\\\\"),
                    c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
                    c => o.push(c),
                }
            }
            o.push('"');
            o
        };
        let rows: Vec<String> = res
            .iter()
            .map(|r| {
                format!(
                    "    {{\"rule\": {}, \"kind\": {}, \"checked\": {}, \"limit\": {}, \"count\": {}, \"measured\": {}, \"range_ppm\": {}, \"not_checked_because\": {}, \"severity\": {}}}",
                    q(&r.name), q(r.kind), r.checked, r.limit, r.markers.len(), r.measured,
                    r.range_ppm.map_or("null".to_string(), |(lo, hi)| format!("[{lo}, {hi}]")),
                    r.why_not.as_deref().map_or("null".to_string(), q),
                    q(r.severity.as_str())
                )
            })
            .collect();
        format!(
            "{{\n  \"tool\": \"vyges-drc\", \"command\": \"mask-check\", \"status\": {}, \"top\": {}, \"precision\": {precision},\n  \"rules_checked\": {checked}, \"rules_not_checked\": {}, \"results\": {found}, \"errors\": {errors}, \"warnings\": {warnings},\n  \"rules\": [\n{}\n  ]\n}}\n",
            q(status), q(&top_name), res.len() - checked, rows.join(",\n")
        )
    } else {
        let mut t = format!(
            "vyges-drc mask-check — {status}: {found} result(s) ({errors} error, {warnings} warning), {checked} rule(s) checked, {} not checked\n",
            res.len() - checked
        );
        for r in &res {
            match &r.why_not {
                Some(w) => t.push_str(&format!("  {:<40} not checked: {w}\n", r.name)),
                None => {
                    let tag = if r.severity == vyges_drc::mask_rules::Severity::Warning { ", warning" } else { "" };
                    t.push_str(&format!("  {:<40} {:>6}  ({} < {}{tag})\n", r.name, r.markers.len(), r.kind, r.limit))
                }
            }
        }
        t
    };
    match opt(args, "-o") {
        Some(p) => std::fs::write(&p, &text).unwrap_or_else(|e| {
            diag!("error: {p}: {e}");
            exit(1);
        }),
        None => print!("{text}"),
    }
    if fail_on && errors > 0 {
        exit(3);
    }
}

/// `deck-compare RESULTS --ours TSV`: compare another engine's results database with our `deck-check` output,
/// rule by rule on zero vs nonzero. One line per rule: name, their count, our count, verdict (`agree`,
/// `differ`, `not-run`, `only-theirs`, `only-ours`), then a summary. Exit 0 when no rule that ran differs,
/// 5 when any does.
fn deck_compare(args: &[String]) {
    let Some(res) = args.get(1).filter(|a| !a.starts_with('-')) else {
        diag!("error: `deck-compare` needs the results database");
        exit(2);
    };
    let Some(ours) = opt(args, "--ours") else {
        diag!("error: `deck-compare` needs --ours (deck-check output)");
        exit(2);
    };
    let read = |f: &str| {
        std::fs::read_to_string(f).unwrap_or_else(|e| {
            diag!("error: {f}: {e}");
            exit(1);
        })
    };
    let (theirs, problems) = vyges_loom::deck_results::parse(&read(res));
    for p in &problems {
        diag!("warning: {res}: {p}");
    }
    let rows = vyges_drc::deck_eval::compare_counts(&theirs, &read(&ours));
    let show = |v: Option<usize>| v.map_or("-".to_string(), |c| c.to_string());
    let mut tally: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
    for r in &rows {
        println!("{}\t{}\t{}\t{}", r.name, show(r.theirs), show(r.ours), r.verdict);
        *tally.entry(r.verdict).or_default() += 1;
    }
    let summary: Vec<String> = tally.iter().map(|(k, v)| format!("{k} {v}")).collect();
    println!("# {}", summary.join(", "));
    if tally.contains_key("differ") {
        exit(5);
    }
}

/// `deck-check GDS --deck TOP --devices MODEL[,MODEL]... [--measure NAME[,NAME]...]`: instead of the rules, the
/// transistors the deck's DEVICE statements of those models find and the net of each pin, as a SPICE netlist.
/// `--measure` names the deck's measurement statements (`NAME = DFM PROPERTY ...`); each transistor carries their
/// properties, from the measured polygon under it, as netlist parameters. Exit 4 when any is not settled.
/// `--nets`: also every label on each labelled net, one `* net NAME label...` line per net, for a check that labels
/// many pins per net (`--devices none` gives the connectivity alone); several labels on a net are then not a short,
/// and the exit status counts only what else is not settled.
///
/// `deck-check GDS --deck TOP [--env-file F] [--set NAME=VALUE]... [--top CELL] [--rules FILE] [--waive FILE]
/// [--waiver-report FILE] [--markers FILE] [--progress]`: run a rule
/// deck's checks over a layout. `--rules` lists the rule names to run, one per line (all when absent). One
/// line per rule: name, `ran` or `NOT RUN`, result count, and the reason a rule did not run. Exit 0 when every
/// rule asked for ran, 4 when any did not.
/// `--waive FILE` (Tcl `waive_drc` commands, see `vyges_drc::waive`): after the check, a result a waiver covers
/// (by rule, region, cell placement or waiver layer) is set aside whole; the count column is then what is left
/// and a fourth column `waived N` says how many were set aside. A waiver that is stale, expired, has no reason, is
/// a duplicate or is malformed is a warning. `--waiver-report FILE` writes each waiver's status as JSON (the
/// report every Vyges waiver reader gives). `--markers FILE` writes every result, kept and waived, with what it
/// measured and the value in microns (see `marker_line`). `--progress` tells on stderr how far the deck is and
/// names every rule that took a second or more.
fn deck_check(args: &[String]) {
    let Some(gds) = args.get(1).filter(|a| !a.starts_with('-')) else {
        diag!("error: `deck-check` needs a GDS path");
        exit(2);
    };
    let valued = [
        "--deck", "--env-file", "--set", "--top", "--rules", "--waive", "--waiver-report", "--markers", "--devices", "--measure", "--threads",
    ];
    if let Some(e) = stray_argument(args, &valued, &["--nets", "--progress"]) {
        diag!("error: `deck-check`: {e}");
        exit(2);
    }
    let Some(top_deck) = opt(args, "--deck") else {
        diag!("error: `deck-check` needs --deck TOP");
        exit(2);
    };
    let mut env = std::collections::HashMap::new();
    if let Some(f) = opt(args, "--env-file") {
        let t = std::fs::read_to_string(&f).unwrap_or_else(|e| {
            diag!("error: {f}: {e}");
            exit(1);
        });
        for l in t.lines() {
            if let Some((k, v)) = l.split_once('=') {
                env.insert(k.trim().to_string(), v.trim().to_string());
            }
        }
    }
    for w in args.windows(2) {
        if w[0] == "--set" {
            if let Some((k, v)) = w[1].split_once('=') {
                env.insert(k.to_string(), v.to_string());
            }
        }
    }
    let only: Vec<String> = match opt(args, "--rules") {
        Some(f) => std::fs::read_to_string(&f)
            .unwrap_or_else(|e| {
                diag!("error: {f}: {e}");
                exit(1);
            })
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .map(String::from)
            .collect(),
        None => Vec::new(),
    };
    let (stmts, un, problems) = vyges_drc::deck::read_deck(std::path::Path::new(&top_deck), &env).unwrap_or_else(|e| {
        diag!("error: {top_deck}: {e}");
        exit(1);
    });
    for p in problems.iter().take(10) {
        diag!("deck problem: {p}");
    }
    // each set-aside command on its own line, with where it is and what leaves it out, so a reader of the
    // log can judge whether it matters (an option turned on later makes it a deck problem)
    for p in &un.inactive_script_problems {
        diag!("note: not read in this run (its rule text is switched off): {p}");
    }
    for f in &un.scripts {
        diag!("note: deck script read by running it (Tcl): {f}");
    }
    let mut lib = Library::load_any(gds).unwrap_or_else(|e| {
        diag!("error: {gds}: {e}");
        exit(1);
    });
    // the layout on the deck's own grid: `grid` steps of it to one of the layout's
    let grid = vyges_drc::deck_eval::to_deck_grid(&stmts, &mut lib).unwrap_or_else(|e| {
        diag!("error: {gds}: {e}");
        exit(1);
    });
    let top = vyges_drc::drc::pick_top(&lib, opt(args, "--top").as_deref()).unwrap_or_else(|e| {
        diag!("error: {e}");
        exit(1);
    });
    let cell = vyges_drc::layout::flatten::flatten(&lib, &top).unwrap_or_else(|e| {
        diag!("error: {e}");
        exit(1);
    });
    let drawn = vyges_drc::deck_eval::drawn_of(&cell.elements);
    // text labels: the top cell's own (TEXT DEPTH PRIMARY)
    let texts = lib.cells.iter().find(|c| c.name == top).map(|c| vyges_drc::deck_eval::texts_of(&c.elements)).unwrap_or_default();
    let per_um = 1e-6 / lib.db_unit;
    if let Some(m) = opt(args, "--devices") {
        let models: Vec<String> = if m.eq_ignore_ascii_case("none") { Vec::new() } else { m.split(',').map(String::from).collect() };
        let all_labels = args.iter().any(|a| a == "--nets");
        // --measure a,b: the deck's measurement statements (DFM PROPERTY) whose values each device carries
        let measures: Vec<String> = opt(args, "--measure").map(|m| m.split(',').map(String::from).collect()).unwrap_or_default();
        let d = vyges_drc::deck_eval::devices_measured(&stmts, &drawn, &texts, per_um, &models, &measures);
        // places in the layout's own units
        let at = |v: i32| f64::from(v) / f64::from(grid);
        let name = |n: usize| d.labels.get(&n).cloned().unwrap_or_else(|| format!("n{n}"));
        let ports: Vec<&str> = d.labels.values().map(String::as_str).collect();
        println!("* devices found by the deck in {top}\n.subckt {top} {}", ports.join(" "));
        for (i, x) in d.found.iter().enumerate() {
            // MOS order D G S B where the pins are named so, otherwise the statement's order
            let of = |p: &str| x.pins.iter().find(|q| q.0.eq_ignore_ascii_case(p)).map(|q| q.1);
            let nets: Vec<usize> = match (of("D"), of("G"), of("S"), of("B")) {
                (Some(d), Some(g), Some(s), Some(b)) => vec![d, g, s, b],
                _ => x.pins.iter().map(|q| q.1).collect(),
            };
            let nets: Vec<String> = nets.iter().map(|&n| name(n)).collect();
            // each measured value to six significant digits, as a netlist parameter
            let props: String = x.props.iter().map(|(k, v)| format!(" {k}={:e}", format!("{v:.5e}").parse::<f64>().unwrap_or(*v))).collect();
            println!("M{i} {} {}{props} $ at {} {} to {} {}", nets.join(" "), x.model, at(x.at.x0), at(x.at.y0), at(x.at.x1), at(x.at.y1));
        }
        if all_labels {
            for (n, ts) in &d.named {
                println!("* net {} {}", name(*n), ts.iter().cloned().collect::<Vec<_>>().join(" "));
            }
        }
        println!(".ends {top}");
        for w in &d.left_out {
            diag!("warning: layer left out of the connectivity: {w}");
        }
        // with --nets, several labels on a net are the point of the check: not counted as unsettled
        let unsettled: Vec<&String> = d.unsettled.iter().filter(|w| !(all_labels && d.label_conflicts.contains(w))).collect();
        for w in &unsettled {
            diag!("error: device not settled: {w}");
        }
        // the run's summary is a fact, not a fault: a note (an info event), not an error
        diag!("note: {} device(s), {} not settled, {} layer(s) left out of the connectivity", d.found.len(), unsettled.len(), d.left_out.len());
        exit(if unsettled.is_empty() { 0 } else { 4 });
    }
    let threads = opt(args, "--threads").map(|n| {
        n.parse::<usize>().ok().filter(|n| *n > 0).unwrap_or_else(|| {
            diag!("error: --threads needs a number above 0, got {n:?}");
            exit(2);
        })
    });
    let threads = vyges_loom::threads::pick(threads, &[]).threads;
    // --progress: every rule and every derived layer that took a second or more, and a line per 1000 rules
    let t0 = std::time::Instant::now();
    let told = args.iter().any(|a| a == "--progress");
    let count = std::cell::Cell::new(0usize);
    let tell = |r: &vyges_drc::deck_eval::RuleRun, s: f64, layers: &[(String, f64)]| {
        count.set(count.get() + 1);
        for (n, s) in layers.iter().filter(|_| told) {
            eprintln!("  .. {:7.1} s  layer {n} took {s:.1} s", t0.elapsed().as_secs_f64());
        }
        if told && (s >= 1.0 || count.get().is_multiple_of(1000)) {
            eprintln!("  .. {:7.1} s  rule {}: {} took {s:.1} s", t0.elapsed().as_secs_f64(), count.get(), r.name);
        }
    };
    let (mut runs, mp) = vyges_drc::deck_eval::run_told(&stmts, &drawn, &texts, per_um, &only, threads, &tell);
    for p in mp.iter().take(10) {
        diag!("layer map: {p}");
    }
    // waivers are applied after the check, to whole results; the geometry is never cut
    let waived = match opt(args, "--waive") {
        Some(f) => {
            let t = std::fs::read_to_string(&f).unwrap_or_else(|e| {
                diag!("error: {f}: {e}");
                exit(1);
            });
            let file = vyges_drc::waive::parse(&t, &f);
            let today = vyges_loom::waiver_rules::utc_today();
            let mut ledger = vyges_loom::waiver_rules::Ledger::new(&file.records, file.malformed.clone(), "drc", &f, &today);
            let mut areas = Vec::with_capacity(ledger.usable.len());
            for k in 0..ledger.usable.len() {
                let r = ledger.record(k);
                areas.push(vyges_drc::waive::area(r, &lib, &top, &drawn, per_um).unwrap_or_else(|e| {
                    diag!("warning: {f}: waiver `{}` (command {}): {e}; it waives nothing", r.id, r.index);
                    vyges_drc::waive::Area::Polygons(Vec::new())
                }));
            }
            let got = vyges_drc::waive::apply(&mut runs, &mut ledger, &areas);
            for n in ledger.notes("result") {
                diag!("warning: {f}: {}", n.message);
            }
            let n: usize = got.iter().map(Vec::len).sum();
            let stale = (0..ledger.usable.len()).filter(|&k| ledger.hits(k) == 0).count();
            diag!("note: {n} result(s) waived by {} waiver(s), {stale} of which matched nothing", ledger.usable.len());
            if let Some(o) = opt(args, "--waiver-report") {
                let json = vyges_loom::waiver_rules::report_json(&ledger.report());
                if let Err(e) = std::fs::write(&o, json + "\n") {
                    diag!("error: {o}: {e}");
                    exit(1);
                }
            }
            got
        }
        None => vec![Vec::new(); runs.len()],
    };
    if let Some(f) = opt(args, "--markers") {
        let mut s = String::from("# rule\tstatus\tmeasured\tx0_um\ty0_um\tx1_um\ty1_um\tvalue\n");
        for (r, w) in runs.iter().zip(&waived) {
            for m in &r.markers {
                s += &vyges_drc::deck_eval::marker_line(&r.name, m, false, per_um);
                s.push('\n');
            }
            for m in w {
                s += &vyges_drc::deck_eval::marker_line(&r.name, m, true, per_um);
                s.push('\n');
            }
        }
        if let Err(e) = std::fs::write(&f, s) {
            diag!("error: {f}: {e}");
            exit(1);
        }
    }
    let mut not_run = 0;
    // a rule that ran on layers holding nothing found nothing because there was nothing: said, so its 0 is not a pass
    let vacuous = vyges_drc::deck_eval::vacuous_rules(&stmts, &drawn, &texts);
    for (r, w) in runs.iter().zip(&waived) {
        match &r.not_run {
            None if r.markers.is_empty() && w.is_empty() && vacuous.contains(&r.name) => {
                println!("{}\tran\t0\tvacuous: no shape on any layer it reads", r.name)
            }
            None if !w.is_empty() => println!("{}\tran\t{}\twaived {}", r.name, r.markers.len(), w.len()),
            None => println!("{}\tran\t{}", r.name, r.markers.len()),
            Some(why) => {
                not_run += 1;
                println!("{}\tNOT RUN\t0\t{why}", r.name);
            }
        }
    }
    let missing: Vec<&String> = only.iter().filter(|o| !runs.iter().any(|r| &r.name == *o)).collect();
    for m in &missing {
        println!("{m}\tNOT RUN\t0\tno such active rule in the deck");
    }
    if not_run > 0 || !missing.is_empty() {
        exit(4);
    }
}

/// `deck-to-klayout TOP -o SCRIPT.py [--list RULES.tsv] [--only PREFIX,...] [--env-file FILE] [--set NAME=VALUE]...`:
/// the rules of a deck (those whose names start with one of the prefixes) as a KLayout Python script; per rule
/// whether it was written or why not, on standard output or in `--list`; exit 1 when none was. Run the script with
/// `klayout -b -r SCRIPT.py -rd gds=LAYOUT -rd out=RESULTS [-rd top=CELL]`.
fn deck_to_klayout(args: &[String]) {
    let Some(top) = args.get(1).filter(|a| !a.starts_with('-')) else {
        diag!("error: `deck-to-klayout` needs the deck's top file");
        exit(2);
    };
    if let Some(e) = stray_argument(args, &["-o", "--list", "--only", "--env-file", "--set"], &[]) {
        diag!("error: `deck-to-klayout`: {e}");
        exit(2);
    }
    let Some(out) = opt(args, "-o") else {
        diag!("error: `deck-to-klayout` needs -o SCRIPT.py");
        exit(2);
    };
    let mut env = std::collections::HashMap::new();
    if let Some(f) = opt(args, "--env-file") {
        let t = std::fs::read_to_string(&f).unwrap_or_else(|e| {
            diag!("error: {f}: {e}");
            exit(1);
        });
        for l in t.lines() {
            if let Some((k, v)) = l.split_once('=') {
                env.insert(k.trim().to_string(), v.trim().to_string());
            }
        }
    }
    for w in args.windows(2) {
        if w[0] == "--set" {
            if let Some((k, v)) = w[1].split_once('=') {
                env.insert(k.to_string(), v.to_string());
            }
        }
    }
    let only: Vec<String> = opt(args, "--only").map(|s| s.split(',').map(String::from).filter(|p| !p.is_empty()).collect()).unwrap_or_default();
    let (stmts, _, problems) = vyges_drc::deck::read_deck(std::path::Path::new(top), &env).unwrap_or_else(|e| {
        diag!("error: {top}: {e}");
        exit(1);
    });
    for p in problems.iter().take(10) {
        diag!("deck problem: {p}");
    }
    let got = vyges_drc::deck_klayout::emit(&stmts, &only);
    if let Err(e) = std::fs::write(&out, &got.script) {
        diag!("error: {out}: {e}");
        exit(1);
    }
    let list: String = got.rules.iter().map(|(r, why)| format!("{r}\t{}\n", why.as_deref().unwrap_or("translated"))).collect();
    match opt(args, "--list") {
        Some(f) => {
            if let Err(e) = std::fs::write(&f, &list) {
                diag!("error: {f}: {e}");
                exit(1);
            }
        }
        None => print!("{list}"),
    }
    let n = got.rules.iter().filter(|r| r.1.is_none()).count();
    diag!("deck-to-klayout: {n} of {} rules written to {out}", got.rules.len());
    // a script with no rule in it finds nothing on any layout: not a success
    if n == 0 {
        diag!("error: `deck-to-klayout`: no rule was translated (a switch the deck needs unset, or --only naming none?)");
        exit(1);
    }
}

/// `deck-scan TOP [--set NAME=VALUE]... [--env-file FILE] [--rules-out FILE]`: read a rule deck (stages 1-2
/// of the deck reader) and report what it holds: active lines, statements, rule checks, statement heads, and
/// what the preprocessor could not settle. `--env-file` holds NAME=VALUE lines; `--set` overrides them.
fn deck_scan(args: &[String]) {
    let Some(top) = args.get(1).filter(|a| !a.starts_with('-')) else {
        diag!("error: `deck-scan` needs the deck's top file");
        exit(2);
    };
    let mut env = std::collections::HashMap::new();
    if let Some(f) = opt(args, "--env-file") {
        let t = std::fs::read_to_string(&f).unwrap_or_else(|e| {
            diag!("error: {f}: {e}");
            exit(1);
        });
        for l in t.lines() {
            if let Some((k, v)) = l.split_once('=') {
                env.insert(k.trim().to_string(), v.trim().to_string());
            }
        }
    }
    for w in args.windows(2) {
        if w[0] == "--set" {
            if let Some((k, v)) = w[1].split_once('=') {
                env.insert(k.to_string(), v.to_string());
            }
        }
    }
    let (lines, un) = vyges_drc::deck::preprocess(std::path::Path::new(top), &env).unwrap_or_else(|e| {
        diag!("error: {top}: {e}");
        exit(1);
    });
    let (stmts, problems) = vyges_drc::deck::statements(&lines);
    // the problems read_deck reports: the script runs', the statements', and undefined names
    // (with encrypted blocks, a name the readable text never defines may be defined in one: counted apart)
    let undefined = vyges_drc::deck::undefined(&stmts, &vyges_drc::deck::symbols(&stmts));
    let (by_options, undefined) = vyges_drc::deck::split_option_names(undefined, &un.inactive_defs);
    let (undefined, hidden) = if un.encrypted.is_empty() { (undefined, Vec::new()) } else { (Vec::new(), undefined) };
    let problems = [un.script_problems.clone(), problems, undefined].concat();
    let mut macros = 0;
    let mut heads: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut rules = Vec::new();
    let mut files: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    for st in &stmts {
        match st {
            vyges_drc::deck::Stmt::Rule { name, at, .. } => {
                rules.push(format!("{}\t{name}", at.0));
                *files.entry(at.0.clone()).or_default() += 1;
            }
            vyges_drc::deck::Stmt::Macro { .. } => macros += 1,
            vyges_drc::deck::Stmt::Plain { toks, .. } => {
                use vyges_drc::deck::Tok;
                let h = match (toks.first(), toks.get(1)) {
                    (Some(Tok::Word(_)), Some(Tok::Sym(e))) if e == "=" => "<assign>".to_string(),
                    (Some(Tok::Word(w)), Some(Tok::Word(w2))) if w.eq_ignore_ascii_case("LAYER") => format!("LAYER {}", if w2.eq_ignore_ascii_case("MAP") { "MAP" } else { "<name>" }),
                    (Some(Tok::Word(w)), _) => w.to_ascii_uppercase(),
                    (Some(t), _) => format!("<{t:?}>"),
                    (None, _) => "<empty>".to_string(),
                };
                *heads.entry(h).or_default() += 1;
            }
        }
    }
    println!("active lines {} | statements {} | rule checks {} | macros {macros} | problems {}", lines.len(), stmts.len(), rules.len(), problems.len());
    let mut hv: Vec<_> = heads.into_iter().collect();
    hv.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    for (h, n) in hv.iter().take(40) {
        println!("  {n:7}  {h}");
    }
    println!("statement heads: {}", hv.len());
    for p in &problems {
        println!("problem: {p}");
    }
    if !un.unset_options.is_empty() {
        println!("unset options tested: {:?}", un.unset_options);
    }
    for m in &un.missing_includes {
        println!("missing include: {m}");
    }
    for f in &un.scripts {
        println!("script file (read by running it): {f}");
    }
    if !un.inactive_script_problems.is_empty() {
        println!("script commands in rule text the options leave out (not read): {}", un.inactive_script_problems.len());
        for p in &un.inactive_script_problems {
            println!("  {p}");
        }
    }
    if !by_options.is_empty() {
        println!("uses of names defined only on lines the options leave out: {}", by_options.len());
    }
    if !un.encrypted.is_empty() {
        println!("encrypted blocks (not readable, not read): {}", un.encrypted.len());
        println!("names the readable text never defines (may be defined in an encrypted block): {}", hidden.len());
    }
    for u in &un.unclosed {
        println!("unclosed: {u}");
    }
    if let Some(f) = opt(args, "--signatures") {
        // every expression: the right side of an assignment, and each rule-body statement
        let sy = vyges_drc::deck::symbols(&stmts);
        let mut sigs: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
        let mut add = |toks: &[vyges_drc::deck::Tok]| {
            let body = match toks.get(1) {
                Some(vyges_drc::deck::Tok::Sym(e)) if e == "=" => &toks[2..],
                _ => toks,
            };
            *sigs.entry(vyges_drc::deck::signature(&vyges_drc::deck::items(body, &sy))).or_default() += 1;
        };
        for st in &stmts {
            match st {
                vyges_drc::deck::Stmt::Plain { toks, .. } => {
                    if matches!(toks.get(1), Some(vyges_drc::deck::Tok::Sym(e)) if e == "=") {
                        add(toks);
                    }
                }
                vyges_drc::deck::Stmt::Rule { body, .. } => body.iter().for_each(|t| add(t)),
                vyges_drc::deck::Stmt::Macro { .. } => {}
            }
        }
        let mut v: Vec<_> = sigs.into_iter().collect();
        v.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        let total: usize = v.iter().map(|x| x.1).sum();
        println!("expressions {total} | distinct signatures {} | layers {} | variables {}", v.len(), sy.layers.len(), sy.variables.len());
        let text: String = v.iter().map(|(k, n)| format!("{n}\t{k}\n")).collect();
        std::fs::write(&f, text).unwrap_or_else(|e| {
            diag!("error: {f}: {e}");
            exit(1);
        });
    }
    if let Some(f) = opt(args, "--rules-out") {
        std::fs::write(&f, rules.join("\n") + "\n").unwrap_or_else(|e| {
            diag!("error: {f}: {e}");
            exit(1);
        });
    }
}

pub fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "-h" || a == "--help") || args.is_empty() {
        print!("{USAGE}");
        return;
    }
    if args.iter().any(|a| a == "-V" || a == "--version") {
        println!("vyges-drc {}", vyges_drc::VERSION);
        return;
    }
    if args.iter().any(|a| a == "--describe") {
        print!("{DESCRIBE}");
        return;
    }
    let json = args.iter().any(|a| a == "--json");
    let fail_on = args.iter().any(|a| a == "--fail-on-violation");

    if args[0] == "mask-check" {
        mask_check(&args, json, fail_on);
        return;
    }
    if args[0] == "deck-check" {
        deck_check(&args);
        return;
    }
    if args[0] == "deck-compare" {
        deck_compare(&args);
        return;
    }
    if args[0] == "deck-scan" {
        deck_scan(&args);
        return;
    }
    if args[0] == "deck-to-klayout" {
        deck_to_klayout(&args);
        return;
    }
    // `fill` is a generator (GDS in -> filled GDS out), not a report — handle early.
    if args[0] == "fill" {
        let Some(gds) = args.get(1).filter(|a| !a.starts_with('-')) else {
            diag!("error: `fill` needs a GDS path\n{USAGE}");
            exit(2);
        };
        let Some(deck) = deck_arg(&args) else {
            diag!("error: `fill` needs --rules DECK or --pdk NAME\n{USAGE}");
            exit(2);
        };
        let Some(out) = opt(&args, "-o") else {
            diag!("error: `fill` needs -o OUT.gds\n{USAGE}");
            exit(2);
        };
        let lib = Library::load_any(gds).unwrap_or_else(|e| {
            diag!("error: {gds}: {e}");
            exit(1);
        });
        let rules = Rules::load(&deck).unwrap_or_else(|e| {
            diag!("error: {e}");
            exit(1);
        });
        if rules.fill.is_empty() {
            diag!("error: the deck defines no `fill` rules");
            exit(2);
        }
        let (filled, n) = drc::fill_library(&lib, opt(&args, "--top").as_deref(), &rules)
            .unwrap_or_else(|e| {
                diag!("error: {e}");
                exit(1);
            });
        filled.save(&out).unwrap_or_else(|e| {
            diag!("error: {out}: {e}");
            exit(1);
        });
        if !json {
            eprintln!("vyges-drc fill — added {n} fill shape(s) → {out}");
        }
        return;
    }

    let (lib, rules, top) = match args[0].as_str() {
        "check" => {
            let Some(gds) = args.get(1).filter(|a| !a.starts_with('-')) else {
                diag!("error: `check` needs a GDS path\n{USAGE}");
                exit(2);
            };
            let Some(deck) = deck_arg(&args) else {
                diag!("error: `check` needs --rules DECK or --pdk NAME\n{USAGE}");
                exit(2);
            };
            let lib = Library::load_any(gds).unwrap_or_else(|e| {
                diag!("error: {gds}: {e}");
                exit(1);
            });
            let rules = Rules::load(&deck).unwrap_or_else(|e| {
                diag!("error: {e}");
                exit(1);
            });
            (lib, rules, opt(&args, "--top"))
        }
        "demo" => {
            use vyges_drc::layout::gds::{Cell, Element};
            let bnd = |layer, x0, y0, x1, y1| Element::Boundary {
                layer,
                datatype: 0,
                pts: vec![(x0, y0), (x1, y0), (x1, y1), (x0, y1), (x0, y0)],
            };
            // a sampler hitting every rule class: a 50-wide poly (width<100), two
            // met1 wires 60 apart (space<100), a 40×40 pad (area<10000), and a sparse
            // layer-70 fill (20% coverage < min 50%).
            let lib = Library {
                cells: vec![Cell {
                    name: "demo".into(),
                    elements: vec![
                        bnd(66, 0, 0, 50, 400),
                        bnd(68, 0, 0, 100, 100),
                        bnd(68, 160, 0, 260, 100),
                        bnd(72, 0, 0, 40, 40),
                        bnd(70, 0, 500, 100, 600),
                        bnd(70, 900, 500, 1000, 600),
                        // antenna: a small gate (layer 5) tied to a long metal (layer 74)
                        bnd(5, 0, 700, 10, 710),
                        bnd(74, 0, 700, 1000, 720),
                        // enclosure: inner (77) only 10 inside its outer (76), min 40
                        bnd(76, 0, 800, 200, 1000),
                        bnd(77, 10, 810, 190, 990),
                    ],
                }],
                ..Library::default()
            };
            let deck = "width 66 100\nspace 68 100\narea 72 10000\ndensity 70 50 90 1000\n\
                        connect 5 74\nantenna 74 5 100\nenclosure 76 77 40\n";
            (lib, Rules::parse(deck).unwrap(), None)
        }
        other => {
            diag!("error: unknown command {other:?}\n{USAGE}");
            exit(2);
        }
    };

    // --progress: a line on stderr for each finished step, with the time since the start
    let t0 = std::time::Instant::now();
    let tell = |s: &str| eprintln!("  .. {:7.1} s  {s}", t0.elapsed().as_secs_f64());
    let mut run = drc::Run::default();
    if args.iter().any(|a| a == "--progress") {
        run.progress = &tell;
    }
    if let Some(n) = opt(&args, "--threads") {
        run.threads = n.parse().ok().filter(|n| *n > 0).unwrap_or_else(|| {
            diag!("error: --threads needs a number above 0, got {n:?}");
            exit(2);
        });
    }
    let (viols, cell) =
        drc::check_library_run(&lib, top.as_deref(), &rules, &run).unwrap_or_else(|e| {
            diag!("error: {e}");
            exit(1);
        });
    emit_events(&viols); // vyges-events causal trail on stderr; the report goes to stdout / -o
    if let Some(p) = opt(&args, "--rdb") {
        // DB units per micron, the results database's precision
        let precision = (1e-6 / lib.db_unit).round() as u32;
        // the layout's own top cell, so the markers land on it in a viewer (not the flattened copy)
        let top_name = drc::pick_top(&lib, top.as_deref()).unwrap_or_else(|_| cell.name.clone());
        if let Err(e) = std::fs::write(&p, drc::write_rdb(&viols, &top_name, precision)) {
            diag!("error: {p}: {e}");
            exit(1);
        }
        eprintln!("wrote {p}");
    }

    // What the deck did NOT look at. A clean result on an unexamined layer is not evidence of
    // correctness, and a reader not told so will assume otherwise — so this rides with the
    // verdict everywhere the verdict goes, not in a footnote.
    let unchecked = drc::unchecked_layers(&cell, &rules);
    let inexact = drc::inexact_layers(&cell, &rules);
    let provenance = views::provenance(&rules, &unchecked, &inexact);
    if !unchecked.is_empty() {
        diag!(
            "warning: {} layer(s) carry geometry no rule examines — this run is PARTIAL",
            unchecked.len()
        );
    }

    if !inexact.is_empty() {
        diag!(
            "warning: {} checked layer(s) have shapes not measured as drawn (angled, curved or path) — this run is PARTIAL",
            inexact.len()
        );
    }

    // Ranked visual evidence, when asked for. Rendered from the same flattened cell the
    // checks ran on, so a view cannot depict different geometry than the finding it
    // illustrates. Opt-in: it writes files, and a check that silently littered a directory
    // would be a surprise.
    let views = match opt(&args, "--views") {
        Some(dir) if !viols.is_empty() => {
            let clusters = cluster::cluster(&viols);
            match views::render(&cell, &clusters, std::path::Path::new(&dir)) {
                Ok((vs, dropped)) => {
                    eprintln!(
                        "wrote {} view(s) to {dir} — {} {provenance}",
                        vs.len(),
                        views::DISCLAIMER
                    );
                    if dropped > 0 {
                        // Never let a capped set read as the complete one.
                        eprintln!(
                            "note: {dropped} further cluster(s) not rendered (cap is {} views)",
                            views::MAX_VIEWS
                        );
                    }
                    vs
                }
                Err(e) => {
                    // Failing to draw a picture must not fail the check: the verdict stands
                    // on the geometry, not on the illustration.
                    diag!("warning: could not render views: {e}");
                    Vec::new()
                }
            }
        }
        _ => Vec::new(),
    };

    let text = if json {
        let j = with_view_paths(&render_json(&viols, unchecked.len(), inexact.len()), &views, &provenance);
        with_report_path(&j, opt(&args, "-o").as_deref())
    } else {
        let mut t = render_text(&viols, lib.db_unit, unchecked.len(), inexact.len());
        t.push_str(&format!("\n  {provenance}\n"));
        t
    };
    match opt(&args, "-o") {
        Some(path) => {
            if let Err(e) = std::fs::write(&path, &text) {
                diag!("error: {path}: {e}");
                exit(1);
            }
            eprintln!("wrote {path}");
            // `-o` writes the report; the machine payload still goes to stdout, so asking
            // for the file does not cost the caller the parsed result.
            if json {
                print!("{text}");
            }
        }
        None => print!("{text}"),
    }
    if fail_on && !viols.is_empty() {
        exit(3);
    }
}

#[cfg(test)]
mod verdict_tests {
    use super::*;
    use vyges_drc::layout::geom::Rect;

    fn viol() -> Violation {
        Violation {
            rule: "width",
            layer: 66,
            limit: 100,
            value: 50,
            a: Rect::new(0, 0, 50, 50),
            b: None,
            edges: None,
        }
    }

    /// A defect on a layer that WAS checked is conclusive however much went unchecked.
    /// Incomplete coverage may only ever downgrade a pass — never excuse a failure.
    /// Each JSON item carries its coordinates: the marked box, the second box and the edges (null
    /// when absent), so the machine-readable output is complete without the text report.
    #[test]
    fn json_items_carry_their_coordinates() {
        let j = render_json(&[viol()], 0, 0);
        assert!(j.contains("\"a\": [0, 0, 50, 50], \"b\": null, \"edges\": null"), "{j}");
    }

    #[test]
    fn violations_are_a_conclusive_failure_even_on_a_partial_run() {
        for unchecked in [0, 5] {
            let j = render_json(&[viol()], unchecked, 0);
            assert!(
                j.contains("\"clean\": false"),
                "unchecked={unchecked} must still report a definite failure: {j}"
            );
        }
    }

    #[test]
    fn a_fully_covered_clean_run_asserts_pass() {
        let j = render_json(&[], 0, 0);
        assert!(j.contains("\"clean\": true"), "{j}");
        assert!(j.contains("every layer with geometry was examined"), "{j}");
    }

    /// A partial run reports BOTH facts and asserts neither over the other: no violations were
    /// found, and not everything was looked at. The envelope turns that pair into `unknown`
    /// (#72). An earlier version omitted `clean` to force the same verdict; it worked, but
    /// discarded the "nothing was found" half, which is real information.
    #[test]
    fn a_clean_but_partial_run_reports_both_facts() {
        let j = render_json(&[], 2, 0);
        assert!(
            j.contains("\"clean\": true"),
            "what the checks found must still be stated: {j}"
        );
        assert!(
            j.contains("\"complete\": false"),
            "and so must the fact that they did not cover everything: {j}"
        );
        assert!(
            j.contains("did not establish that the layout is clean"),
            "the summary must say why the pair is not a pass: {j}"
        );
        assert!(j.contains("\"unchecked_layers\": 2"), "{j}");
    }

    /// Full coverage must say so explicitly rather than by omission, so a consumer never has
    /// to infer completeness from a missing key.
    #[test]
    fn a_fully_covered_run_states_its_coverage_is_complete() {
        let j = render_json(&[], 0, 0);
        assert!(j.contains("\"complete\": true"), "{j}");
    }

    /// Every layer has a rule, but a shape was not measured as drawn: not a pass.
    #[test]
    fn shapes_not_measured_as_drawn_are_not_a_pass() {
        let t = render_text(&[], 1e-9, 0, 1);
        assert!(t.contains("INCONCLUSIVE") && !t.contains("CLEAN"), "{t}");
        let j = render_json(&[], 0, 1);
        assert!(j.contains("\"complete\": false") && j.contains("\"inexact_layers\": 1"), "{j}");
        assert!(j.contains("not measured as drawn"), "{j}");
    }

    /// The headline is what gets quoted, so it must not say CLEAN over unexamined layers.
    #[test]
    fn the_text_headline_does_not_claim_clean_on_a_partial_run() {
        let full = render_text(&[], 1e-9, 0, 0);
        assert!(full.contains("CLEAN"), "{full}");
        let partial = render_text(&[], 1e-9, 3, 0);
        assert!(
            !partial.contains("CLEAN"),
            "must not read as a pass: {partial}"
        );
        assert!(partial.contains("INCONCLUSIVE"), "{partial}");
        assert!(partial.contains("3 layer(s) unexamined"), "{partial}");
    }
}
