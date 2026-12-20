//! `deck-check` refuses an argument it does not know. Rule: a mistyped option must not be passed over, since the run
//! that follows (the whole deck, say, for `--rule` in place of `--rules`) would look like the answer asked for.

use std::process::Command;

fn run(args: &[&str]) -> (Option<i32>, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_vyges-drc")).arg("deck-check").args(args).output().expect("the tool starts");
    (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
}

#[test]
fn an_unknown_option_or_a_missing_value_is_refused() {
    for (args, said) in [
        (&["a.gds", "--deck", "d", "--rule", "x"][..], "unknown argument --rule"),
        (&["a.gds", "--deck", "d", "stray"], "unknown argument stray"),
        (&["a.gds", "--deck", "d", "--top"], "--top needs a value"),
        (&["a.gds", "--deck", "d", "--top", "--progress"], "--top needs a value"),
    ] {
        let (code, err) = run(args);
        assert_eq!(code, Some(2), "{args:?}: {err}");
        assert!(err.contains(said), "{args:?}: {err}");
    }
}

/// Known options get past that check: the run then fails on the deck that is not there, with another exit code.
#[test]
fn known_options_are_read() {
    let (code, err) = run(&["a.gds", "--deck", "no-such-deck", "--set", "A=1", "--set", "B=2", "--top", "t", "--nets", "--progress"]);
    assert_eq!(code, Some(1), "{err}");
    assert!(err.contains("no-such-deck"), "{err}");
}
