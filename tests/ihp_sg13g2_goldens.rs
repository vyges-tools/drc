//! Regression against the IHP SG13G2 open-PDK rule test layouts (third-party, Apache-2.0; see
//! `tests/data/ihp-sg13g2-goldens/README.md` and NOTICE).
//!
//! Each layout holds passing and failing structures, with the expected violation markers on layer
//! 222 (datatype = the rule's position, from 1, in that layout's list in `golden_slots.json`). We run
//! our own one-line rule, written from the open PDK's rule value, and require both directions:
//! every violation we report touches an expected marker, and every expected marker touches one of
//! ours. A violation's box is widened by the rule value before the test, because conventions differ:
//! for an enclosure we mark the inner shape, while the golden draws the two edges of the pair.

use std::collections::HashMap;
use vyges_drc::drc::check_library;
use vyges_drc::layout::gds::{Element, Library};
use vyges_drc::rules::Rules;

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/ihp-sg13g2-goldens");

type Box4 = (i64, i64, i64, i64);

/// Inflate a gzip file (RFC 1952): skip the header, inflate the raw DEFLATE body.
fn gunzip(b: &[u8]) -> Vec<u8> {
    assert!(b.len() > 18 && b[0] == 0x1f && b[1] == 0x8b && b[2] == 8, "not a gzip file");
    let flg = b[3];
    let mut i = 10;
    if flg & 4 != 0 {
        i += 2 + (b[i] as usize | (b[i + 1] as usize) << 8);
    }
    for bit in [8u8, 16] {
        if flg & bit != 0 {
            while b[i] != 0 {
                i += 1;
            }
            i += 1;
        }
    }
    if flg & 2 != 0 {
        i += 2;
    }
    miniz_oxide::inflate::decompress_to_vec(&b[i..b.len() - 8]).expect("inflate")
}

fn load(case: &str) -> Library {
    let gz = std::fs::read(format!("{DIR}/{case}.gds.gz")).expect("fixture");
    Library::parse(&gunzip(&gz)).expect("GDS")
}

fn slots() -> HashMap<String, Vec<String>> {
    let s = std::fs::read_to_string(format!("{DIR}/golden_slots.json")).unwrap();
    // A flat {"case": ["rule", ...]} map: parse it without a JSON dependency.
    let mut out = HashMap::new();
    for part in s.split(']').filter(|p| p.contains('[')) {
        let (k, v) = part.split_once('[').unwrap();
        let key = k.rsplit('"').nth(1).unwrap().to_string();
        let ids = v.split(',').map(|x| x.trim().trim_matches('"').to_string()).filter(|x| !x.is_empty()).collect();
        out.insert(key, ids);
    }
    out
}

fn golden_markers(lib: &Library, datatype: i16) -> Vec<Box4> {
    let mut v = Vec::new();
    for c in &lib.cells {
        for e in &c.elements {
            if let Element::Boundary { layer: 222, datatype: d, pts } = e {
                if *d == datatype {
                    let xs = pts.iter().map(|p| p.0 as i64);
                    let ys = pts.iter().map(|p| p.1 as i64);
                    v.push((xs.clone().min().unwrap(), ys.clone().min().unwrap(), xs.max().unwrap(), ys.max().unwrap()));
                }
            }
        }
    }
    v
}

fn touch(a: Box4, t: i64, b: Box4) -> bool {
    a.0 - t <= b.2 && b.0 <= a.2 + t && a.1 - t <= b.3 && b.1 <= a.3 + t
}

/// (violations not touching a marker, markers not touching a violation, markers).
fn compare(case: &str, rule_id: &str, line: &str) -> (usize, usize, usize) {
    let lib = load(case);
    assert_eq!(lib.cells.len(), 1, "{case}: the goldens are flat, one cell");
    let slot = slots()[case].iter().position(|r| r == rule_id).unwrap_or_else(|| panic!("{rule_id} not in {case}")) + 1;
    let gold = golden_markers(&lib, slot as i16);
    let rules = Rules::parse(&format!("{line}\n")).unwrap();
    let tol: i64 = line.trim_end().rsplit(' ').next().unwrap().parse().unwrap();
    let ours: Vec<Box4> = check_library(&lib, None, &rules)
        .unwrap()
        .iter()
        .map(|v| {
            let mut r = (v.a.x0 as i64, v.a.y0 as i64, v.a.x1 as i64, v.a.y1 as i64);
            if let Some(b) = v.b {
                r = (r.0.min(b.x0 as i64), r.1.min(b.y0 as i64), r.2.max(b.x1 as i64), r.3.max(b.y1 as i64));
            }
            r
        })
        .collect();
    let extra = ours.iter().filter(|o| !gold.iter().any(|g| touch(**o, tol, *g))).count();
    let missed = gold.iter().filter(|g| !ours.iter().any(|o| touch(**g, tol, *o))).count();
    (extra, missed, gold.len())
}

/// Rules on which we agree with the golden in both directions. Values in nm (the layouts' unit is
/// 1 nm): the open PDK's minimum width, via space and via enclosure.
const AGREE: &[(&str, &str, &str)] = &[
    ("metal1_golden", "M1.a", "width 8/0 160"),
    ("metal2_metaln_golden", "M2.a", "width 10/0 200"),
    ("metal3_metaln_golden", "M3.a", "width 30/0 200"),
    ("metal4_metaln_golden", "M4.a", "width 50/0 200"),
    ("metal5_metaln_golden", "M5.a", "width 67/0 200"),
    ("activ_golden", "Act.a", "width 1/0 150"),
    ("gatpoly_golden", "Gat.a", "width 5/0 130"),
    ("topmetal1_golden", "TM1.a", "width 126/0 1640"),
    ("topmetal2_golden", "TM2.a", "width 134/0 2000"),
    ("via1_golden", "V1.b", "space 19/0 220"),
    ("via2_vian_golden", "V2.b", "space 29/0 220"),
    ("via3_vian_golden", "V3.b", "space 49/0 220"),
    ("via4_vian_golden", "V4.b", "space 66/0 220"),
    ("topvia1_golden", "TV1.b", "space 125/0 420"),
    ("topvia2_golden", "TV2.b", "space 133/0 1060"),
    ("via1_golden", "V1.c", "enclosure 8/0 19/0 10"),
    ("via2_vian_golden", "V2.c", "enclosure 10/0 29/0 5"),
    ("via3_vian_golden", "V3.c", "enclosure 30/0 49/0 5"),
    ("via4_vian_golden", "V4.c", "enclosure 50/0 66/0 5"),
    ("topvia1_golden", "TV1.c", "enclosure 67/0 125/0 100"),
    ("topvia1_golden", "TV1.d", "enclosure 126/0 125/0 420"),
    ("topvia2_golden", "TV2.c", "enclosure 126/0 133/0 500"),
    ("topvia2_golden", "TV2.d", "enclosure 134/0 133/0 500"),
];

/// Spacing rules on drawn shapes and their filler together. The design manual words them "(drawing +
/// filler) space or notch"; the IHP full deck and these layouts follow that wording. (The reference
/// flow's minimal SG13G2 deck checks drawn shapes only, minus slits and SRAM areas, so it reports no
/// drawn-to-filler gap.) Written with a `union` layer: the filler datatype is 22.
const SPACE_DRAWN_AND_FILLER: &[(&str, &str, &str)] = &[
    ("metal1_golden", "M1.b", "union 1008/0 8/0 8/22\nspace 1008/0 180"),
    ("metal2_metaln_golden", "M2.b", "union 1010/0 10/0 10/22\nspace 1010/0 210"),
    ("metal3_metaln_golden", "M3.b", "union 1030/0 30/0 30/22\nspace 1030/0 210"),
    ("metal4_metaln_golden", "M4.b", "union 1050/0 50/0 50/22\nspace 1050/0 210"),
    ("metal5_metaln_golden", "M5.b", "union 1067/0 67/0 67/22\nspace 1067/0 210"),
    ("activ_golden", "Act.b", "union 1001/0 1/0 1/22\nspace 1001/0 210"),
    ("gatpoly_golden", "Gat.b", "union 1005/0 5/0 5/22\nspace 1005/0 180"),
    ("topmetal1_golden", "TM1.b", "union 1126/0 126/0 126/22\nspace 1126/0 1640"),
    ("topmetal2_golden", "TM2.b", "union 1134/0 134/0 134/22\nspace 1134/0 2000"),
];

#[test]
fn agrees_with_the_golden_markers_both_ways() {
    let mut bad = Vec::new();
    for (case, id, line) in AGREE {
        let (extra, missed, n) = compare(case, id, line);
        if extra != 0 || missed != 0 || n == 0 {
            bad.push(format!("{id} ({case}): {extra} extra, {missed} missed of {n}"));
        }
    }
    assert!(bad.is_empty(), "{bad:#?}");
}

#[test]
fn drawn_and_filler_spacing_agrees_both_ways() {
    let mut bad = Vec::new();
    for (case, id, deck) in SPACE_DRAWN_AND_FILLER {
        let (extra, missed, n) = compare(case, id, deck);
        if extra != 0 || missed != 0 || n == 0 {
            bad.push(format!("{id} ({case}): {extra} extra, {missed} missed of {n}"));
        }
    }
    assert!(bad.is_empty(), "{bad:#?}");
}

#[test]
fn every_fixture_is_listed_and_reads() {
    let s = slots();
    assert_eq!(s.len(), 41, "41 rule tables");
    for case in s.keys() {
        let lib = load(case);
        assert!(!lib.cells.is_empty(), "{case}");
    }
}
