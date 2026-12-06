//! The `mask-check` command end to end: a layout on two mask datatypes, a rule file, the exit
//! status, the JSON report and the results database.
#![cfg(unix)]

use std::process::Command;

use vyges_drc::layout::gds::{Cell, Element, Library};

fn bx(dt: i16, x0: i32, y0: i32, x1: i32, y1: i32) -> Element {
    Element::Boundary { layer: 20, datatype: dt, pts: vec![(x0, y0), (x1, y0), (x1, y1), (x0, y1), (x0, y0)] }
}

fn write(dir: &std::path::Path, els: Vec<Element>) -> String {
    let lib = Library {
        name: "lib".into(),
        user_unit: 0.001,
        db_unit: 1e-9,
        cells: vec![Cell { name: "blk".into(), elements: els }],
    };
    let p = dir.join("blk.gds");
    lib.save(p.to_str().expect("utf-8 temp path")).unwrap();
    p.to_str().unwrap().to_string()
}

fn run(args: &[&str]) -> (i32, String) {
    let o = Command::new(env!("CARGO_BIN_EXE_vyges-drc")).args(args).output().unwrap();
    (o.status.code().unwrap_or(-1), String::from_utf8_lossy(&o.stdout).into_owned())
}

/// Two mask-1 wires 50 apart break a same-mask spacing of 60: exit 3 with
/// --fail-on-violation, the rule named in the JSON with its count, the not-checked rule listed
/// as such, and the results database holding the one edge pair. On mask 2 the same pair is
/// clean (exit 0, status clean).
#[test]
fn mask_check_names_each_rule() {
    let dir = std::env::temp_dir().join(format!("vyges_drc_mask_check_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let rules = dir.join("r.mprules");
    std::fs::write(&rules, "space R.SPACE 20/1 60\nspace2 R.MASKS 20/1 20/2 45\nnotchecked R.OTHER stitch shape\n").unwrap();
    let rdb = dir.join("out.rdb");
    let gds = write(&dir, vec![bx(1, 0, 0, 1000, 30), bx(1, 0, 80, 1000, 110)]);
    let (rc, out) = run(&["mask-check", &gds, "--rules", rules.to_str().unwrap(), "--json", "--fail-on-violation", "--rdb", rdb.to_str().unwrap()]);
    assert_eq!(rc, 3, "{out}");
    assert!(out.contains("\"status\": \"results\""), "{out}");
    assert!(out.contains("{\"rule\": \"R.SPACE\", \"kind\": \"space\", \"checked\": true, \"limit\": 60, \"count\": 1"), "{out}");
    assert!(out.contains("\"rule\": \"R.OTHER\", \"kind\": \"notchecked\", \"checked\": false"), "{out}");
    let db = std::fs::read_to_string(&rdb).unwrap();
    assert!(db.starts_with("blk 1000\nR.SPACE\n1 1 1\n"), "{db}");
    assert!(db.contains("R.MASKS\n0 0 1\n"), "{db}");
    let gds = write(&dir, vec![bx(2, 0, 0, 1000, 30), bx(2, 0, 80, 1000, 110)]);
    let (rc, out) = run(&["mask-check", &gds, "--rules", rules.to_str().unwrap(), "--json", "--fail-on-violation"]);
    assert_eq!(rc, 0, "{out}");
    assert!(out.contains("\"status\": \"clean\""), "{out}");
    // a bad rule file is refused with its line
    std::fs::write(&rules, "space R 20/1\n").unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_vyges-drc")).args(["mask-check", &gds, "--rules", rules.to_str().unwrap()]).output().unwrap();
    assert_eq!(o.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&o.stderr).contains("line 1"));
    let _ = std::fs::remove_dir_all(dir);
}

/// The log: one event per result on stderr, the mask-to-mask spacing first although the rule file
/// names it last, and the closing event; the report on stdout is the same with the log off.
#[test]
fn mask_check_logs_each_result_in_debug_order() {
    let dir = std::env::temp_dir().join(format!("vyges_drc_mask_log_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let rules = dir.join("r.mprules");
    std::fs::write(&rules, "space R.SPACE 20/1 60\nspace2 R.MASKS 20/1 20/2 45\n").unwrap();
    // two mask-1 wires 50 apart, and a mask-2 wire 40 above the upper one
    let gds = write(&dir, vec![bx(1, 0, 0, 1000, 30), bx(1, 0, 80, 1000, 110), bx(2, 0, 150, 1000, 180)]);
    let go = |level: &str| {
        Command::new(env!("CARGO_BIN_EXE_vyges-drc"))
            .args(["mask-check", &gds, "--rules", rules.to_str().unwrap(), "--json"])
            .env("VYGES_LOG", level)
            .env("VYGES_LOG_FORMAT", "json")
            .output()
            .unwrap()
    };
    let (on, off) = (go("info"), go("error"));
    let log = String::from_utf8_lossy(&on.stderr).into_owned();
    let at = |code: &str| log.lines().position(|l| l.contains(&format!("\"code\":\"{code}\""))).unwrap_or_else(|| panic!("{code}: {log}"));
    assert_eq!((at("DRC-MASK-SPACE2"), at("DRC-MASK-SPACE"), at("DRC-MASK-DONE")), (0, 1, 2), "{log}");
    assert_eq!(log.lines().count(), 3, "{log}");
    assert!(log.contains("\"objects\":[\"rule:R.MASKS\"]"), "{log}");
    assert!(off.stderr.is_empty());
    assert_eq!(on.stdout, off.stdout);
    let _ = std::fs::remove_dir_all(dir);
}

/// Rule: `severity=warning` marks a recommended rule. Its results are reported (count, severity, the
/// `warnings` total, status `warnings` when nothing else fired) but never fail `--fail-on-violation`;
/// the same layout under the rule as an error exits 3. A bad severity value is refused with its line.
#[test]
fn a_warning_rule_reports_but_does_not_fail() {
    let dir = std::env::temp_dir().join(format!("vyges_drc_mask_warn_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let rules = dir.join("r.mprules");
    let gds = write(&dir, vec![bx(1, 0, 0, 1000, 30), bx(1, 0, 80, 1000, 110)]);
    let r = rules.to_str().unwrap();
    std::fs::write(&rules, "space R.SPACE 20/1 40\nspace R.SPACE.R 20/1 60 severity=warning\n").unwrap();
    let (rc, out) = run(&["mask-check", &gds, "--rules", r, "--json", "--fail-on-violation"]);
    assert_eq!(rc, 0, "a warning alone does not fail: {out}");
    assert!(out.contains("\"status\": \"warnings\"") && out.contains("\"errors\": 0, \"warnings\": 1"), "{out}");
    assert!(out.contains("\"rule\": \"R.SPACE.R\", \"kind\": \"space\", \"checked\": true, \"limit\": 60, \"count\": 1"), "{out}");
    assert!(out.contains("\"severity\": \"warning\"}") && out.contains("\"severity\": \"error\"}"), "{out}");
    let (_, text) = run(&["mask-check", &gds, "--rules", r]);
    assert!(text.contains("(0 error, 1 warning)") && text.contains("(space < 60, warning)"), "{text}");
    std::fs::write(&rules, "space R.SPACE 20/1 60\nspace R.SPACE.R 20/1 60 severity=warning\n").unwrap();
    let (rc, out) = run(&["mask-check", &gds, "--rules", r, "--json", "--fail-on-violation"]);
    assert_eq!(rc, 3, "the error rule still fails: {out}");
    assert!(out.contains("\"status\": \"results\"") && out.contains("\"errors\": 1, \"warnings\": 1"), "{out}");
    std::fs::write(&rules, "space R.SPACE.R 20/1 60 severity=info\n").unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_vyges-drc")).args(["mask-check", &gds, "--rules", r]).output().unwrap();
    assert_eq!(o.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&o.stderr).contains("severity"));
    let _ = std::fs::remove_dir_all(dir);
}
