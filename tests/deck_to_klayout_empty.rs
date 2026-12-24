//! `deck-to-klayout` exits 1 when it translated no rule. Rule: a script with no rule in it finds nothing on any layout,
//! which reads as a clean comparison.

use std::process::Command;

#[test]
fn a_translation_with_no_rule_is_an_error() {
    let dir = std::env::temp_dir().join(format!("vyges-drc-empty-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let deck = dir.join("deck.cal");
    std::fs::write(&deck, "PRECISION 1000\nLAYER A 1\nR.1 { INT A < 0.02 ABUT < 90 SINGULAR }\n").unwrap();
    let run = |more: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_vyges-drc")).arg("deck-to-klayout").arg(&deck).arg("-o").arg(dir.join("s.py")).args(more).output().expect("the tool starts");
        (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    let (ok, none) = (run(&[]), run(&["--only", "NO.SUCH"]));
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(ok.0, Some(0), "{}", ok.1);
    assert_eq!(none.0, Some(1), "{}", none.1);
    assert!(none.1.contains("no rule was translated"), "{}", none.1);
}
