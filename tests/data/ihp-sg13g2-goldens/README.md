# IHP SG13G2 rule test layouts (third-party fixtures)

These files are **not** Vyges work. They are the per-rule test layouts of the IHP SG13G2 open-PDK
design-rule deck, used here as regression fixtures for our engine.

| | |
|---|---|
| Source | https://github.com/IHP-GmbH/davinci_IHP_PDK |
| Commit | `80d3821778f63a46870a80915894504fcebf698a` (2026-12-22) |
| Path in the source | `testing/testcases/unit_golden/*.gds`, `testing/golden_slots.json` |
| Copyright | Copyright 2025 IHP PDK Authors (contributors named in the source's `AUTHORS.md`) |
| Licence | Apache License 2.0; a copy is in `LICENSE-APACHE-2.0` in this folder |

## Changes made

- Each `*.gds` is stored gzip-compressed (`gzip -9 -n`) as `*.gds.gz`, to keep the repository small.
  The decompressed bytes are identical to the source files. Nothing else was changed.
- `golden_slots.json` is copied unchanged.

## What they hold

One layout per rule table. Each holds structures that pass and structures that fail, with the
expected violation markers on layer 222; the datatype is the rule's position (counted from 1) in
that layout's list in `golden_slots.json`.

## How we use them

`tests/ihp_sg13g2_goldens.rs` runs our own one-line rules (written by us from the open PDK's rule
values) on a layout and checks that every violation we report touches an expected marker, and every
expected marker touches one of ours. No rule-deck code from the source is used.
