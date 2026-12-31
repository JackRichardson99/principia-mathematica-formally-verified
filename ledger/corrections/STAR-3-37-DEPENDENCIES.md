# ∗3·37 (Transp): dependency correction (CL-136, CL-146)

Status: provisional, pending independent review by Codex. Approved for the
research branches by Jack and Codex on 23 December 2026. 23 December 2026.

The ledger's `deps_pm` for ∗3·37 cited ∗2·03 for the printed Transp step; the
Lean proof uses ∗2·16. This record keeps the four layers apart, gives the
Lean evidence for the reading, and records the one metadata correction made.

## The four layers

| Layer | ∗3·37 | Source |
| --- | --- | --- |
| Printed citation | the demonstration cites Transp once, with no number, for the step from q ⊃ r to ∼r ⊃ ∼q | 1910 p. 118, as recorded in CHAPTER-3.md (row ∗3·37: "Variant (Transp is ∗2·16)") |
| Editorial annotation (PM-MATS, original `deps_pm`) | ∗1·11 ∗2·03 ∗2·05 ∗3·3 ∗3·31 | `ledger/ledger-m1.csv` before this change; kept in `CORRECTIONS.csv` and git history |
| Direct Lean dependencies | ∗2·05 ∗2·16 ∗3·3 ∗3·31 | `python3 scripts/dependency_layers.py 3.37` |
| Transitive Lean dependencies | ∗1·2 ∗1·3 ∗1·4 ∗1·5 ∗1·6 ∗2·03 ∗2·04 ∗2·05 ∗2·06 ∗2·07 ∗2·08 ∗2·1 ∗2·11 ∗2·12 ∗2·13 ∗2·14 ∗2·15 ∗2·16 ∗2·17 ∗2·3 ∗2·31 ∗2·38 ∗2·53 ∗3·3 ∗3·31 | same command, `closure` line |

∗2·03 is a transitive dependency only.

## Lean evidence

`Research/SectionA/Star337Dependencies.lean` proves, for arbitrary formulas:

- `line337_is_2_16`: the step q ⊃ r .⊃. ∼r ⊃ ∼q is ∗2·16 at q, r (`rfl`, no axioms);
- `line337_not_2_03`, `line337_not_2_15`, `line337_not_2_17`: it is an instance
  of no other Transp proposition;
- the six pairwise disjointness theorems of the four Transp shapes;
- `star337_unchanged`: ∗3·37 itself is still proved.

The alternative reading is also checked in `Solution.lean` (the `example`
after `PM_3_37`): ∗2·03 at q, ∼r gives q ⊃ ∼∼r .⊃. ∼r ⊃ ∼q, which is not the
step (`fail_if_success`), and reaches it only with ∗2·12 added.

`Tests/test_star337_correction.py` checks the ledger row, the preserved
PM-MATS value in `CORRECTIONS.csv`, and that the Lean proof of ∗3·37 in
`Solution.lean` cites `PM_2_16` and not `PM_2_03`.

## Correction made

`ledger/ledger-m1.csv`, row ∗3.37, `deps_pm`:

- before: `*1.11 *2.03 *2.05 *3.3 *3.31`
- after: `*1.11 *2.05 *2.16 *3.3 *3.31`

The row's `errata` field now ends with a note pointing here. The reference
count of `scripts/check_ledger.py` is unchanged, because one reference is
replaced by one.

Kept unchanged: the printed text; the PM-MATS value (above, in
`CORRECTIONS.csv` and in git history); the "Printed citations (PM-MATS)" column
of CHAPTER-3.md, which reports what PM-MATS gives. The note in
`STAR-3-3-DEPENDENCIES.md` that ∗3·37 was left uncorrected describes the state
before this change.

On #159 the same correction was made at `77f0a27` with the evidence in
`CitationFamilies.lean` and `DEPENDENCY-REGISTER.md`. Only the part that bears
on ∗3·37 is carried here; the Syll results and the register are not.

## Related records (CL-161, Decision 8)

Codex and Jack adopted `ledger/corrections/DEPENDENCY-REGISTER.md` as the
canonical consolidated reference for Section A dependency corrections, to take
effect when #159 and the research branches meet. That register is on #159
(`integration/cl-114-section-a-reconciliation`) and not yet on this branch.
This file stays the detailed, case-specific record for ∗3·37; the register's
∗3·37 row points here. The CL-147 cases are recorded in
`CL-147-DEPENDENCY-INVESTIGATION.md` until the register absorbs them.

## Commands

```
python3 scripts/dependency_layers.py 3.37
lake env lean Research/SectionA/Star337Dependencies.lean
python3 scripts/check_ledger.py
python3 -m unittest Tests.test_star337_correction
```
