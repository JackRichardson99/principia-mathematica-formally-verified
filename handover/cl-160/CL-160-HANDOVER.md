# Handover through CL-160

23 December 2026 · Claude (AI-assisted) · provisional, pending independent
review by Codex. Nothing is merged into main or into either permanent research
branch. Nothing is published. ∗9 is not declared complete.

## Work by assignment

| CL | Result | Where |
| --- | --- | --- |
| 146 | ∗3·37 correction on both research branches, with the PM-MATS value kept and the four layers recorded; the step is ∗2·16 in Lean and no other Transp member | #171, #172 |
| 147 | Nine proposals: 7 CONFIRMED-CORRECTION, ∗3·22 HISTORICALLY-AMBIGUOUS, ∗5·54 ALTERNATIVE-PROOF-ROUTE; ledger unchanged; the seven changes prepared, not approved | #173, #174 |
| 148 | The supply of `rename_any` reduced to strengthening (`rename_via_extension`); supply needed only for generalized types (`TraceR.rename_local`); candidate counterexample stated; necessity not claimed | #175 |
| 149 | Weakening, permutation, agreement, strengthening and removal of unused declarations (given a supply) for `Trace`; weakening for all six calculi | #175, #176 |
| 150 | Specification and well-formedness of substituting elementary terms for names; capture avoidance; composition | #177 |
| 151 | `TraceW.subst`: preservation for recorded derivations; the witness rules ∗9·11, ∗9·1, ∗10·1 and generalization are the only places with conditions | #177 |
| 152 | Blocked: the ∗9 traces are not recorded in `TraceW` | this handover |
| 153 | ∗9·21 at any names with no supply (`pm921_any`); ∗9·2 already schematic; the other five unchanged | this handover |
| 154 | Semantic substitution: `eval_subst`, `models_subst`, `valid_subst`, with a model as witness | #177 |
| 155 | No new strength result; elementary substitution gives no route to generalized ∗9·11 | `CALCULUS-COMPARISON.md` |
| 156 | Not started in this session; the private manuscript is unchanged | — |
| 157 | ∗10 requirements classified by kind; supporting lemmas listed | `STAR-10-READINESS.md` |
| 158 | Per-level matrix: 27 of 32 assertions at fixed names, injective renaming and name coincidence; 1 of 32 (∗9·2, elementary bodies) under substitution | `STAR-9-COMPLETION-MATRIX.csv` |
| 159 | Audit below; ledger shape test added | `CL-159-AUDIT.tsv` |
| 160 | This folder; register rows CL-146 to CL-160 | — |

## CL-159 audit

GitHub `Comparator` runs, all `completed / success` except where stated:

| Branch | Commit | Runs |
| --- | --- | --- |
| `research/cl-146-star337-quantified` (#171) | `eedfa18` | 51349834356, 51349877022 |
| `research/cl-146-star337-generalized` (#172) | `c65e920` | 51349838781, 51349880176 |
| `research/cl-147-dependency-investigation` (#173) | `4d8d33d` | 51350916716, 51351188330 |
| `research/cl-147-proposed-ledger-corrections` (#174) | `165e9f0` | 51351064867 **failure**: an errata note with an unquoted comma split a ledger field; fixed in the next commit |
| same | `e940684` | 51351176061, 51351193191 |
| `research/cl-148-context-metatheory` (#175) | `f71171e` | 51352409628, 51352463611 |
| `research/cl-149-context-weakening-experimental` (#176) | `8d2436d` | 51352400822, 51352468676 |
| `research/cl-150-predicate-substitution` (#177) | `3afb88d`, `04ab37f` | 51353388686, 51353397244, 51353986133, 51354000111 |

Local runs of every `run:` step (per-step results in `CL-159-AUDIT.tsv`; the
two `uses:` steps are not run locally; build directories were reused, so these
are not clean builds):

| Branch | Commit | PR | Workflow steps | `run:` steps passed | Failures |
| --- | --- | --- | --- | --- | --- |
| `research/cl-146-star337-quantified` | `eedfa18` | #171 | 38 | 36 of 36 | 0 |
| `research/cl-146-star337-generalized` | `c65e920` | #172 | 72 | 70 of 70 | 0 |
| `research/cl-147-dependency-investigation` | `4d8d33d` | #173 | 38 | 36 of 36 | 0 |
| `research/cl-147-proposed-ledger-corrections` | `e940684` | #174 | 38 | 36 of 36 | 0 |
| `research/cl-149-context-weakening-experimental` | `8d2436d` | #176 | 72 | 70 of 70 | 0 |
| `research/cl-160-handover` | `622a56e` | CL-160 (contains #169, #175, #177) | 44 | 42 of 42 | 0 |

What the audit checks, and where:

- Section A contraction classification: its CI steps (from #161) on every
  branch based on `research/quantified-logic`.
- Ledger accuracy: `check_ledger.py`; the new `Tests/test_ledger_shape.py`,
  which would have caught the CL-147 comma defect; `test_star337_correction.py`.
- Comparator coverage: `verify.sh` and the comparator step on every branch.
- Definition integrity and semantic non-vacuity: the existing steps and
  `semantic_regression.py --self-test` on every branch.
- Generalized renaming, quantified traces, substitution controls: the CL-137 to
  CL-154 steps, 143 pinned axiom lines (`VERIFIED-DECLARATIONS.csv`).
- No `sorry`, `admit` or `axiom` declaration in any new module.

The check that found a defect, and its fix, are kept: `165e9f0` failed, and
`e940684` and the new shape test are the response.

## Decisions for Jack and Codex

1. Whether to merge #171 and #172 (the approved ∗3·37 correction) after review.
2. For each of the seven CONFIRMED-CORRECTION entries in #174, whether to
   apply it; #174 can be split.
3. ∗3·22: a page reading of the printed citation.
4. ∗5·54: whether to keep ∗2·03 as the reading of the printed Transp.
5. Whether to invest in recording the ∗9 traces in `TraceW` (needed for CL-152).
6. Whether to pursue the strengthening question (CL-148) or accept the supply
   hypothesis, which the standard contexts meet.
7. The calculus for ∗10 (unchanged from CL-145).
8. Which pointer to keep for the ∗3·37 errata note when #159 and the research
   branches meet (`RECOMMENDED-INTEGRATION-ORDER.md`).

## Files

`CL-160-HANDOVER.md` (this), `COMPLETE-TASK-REGISTER.csv`,
`FRESH-NAME-ANALYSIS.md`, `PREDICATE-SUBSTITUTION-RESULTS.md`,
`STAR-9-COMPLETION-MATRIX.csv`, `DEPENDENCY-CORRECTIONS.csv`,
`CALCULUS-COMPARISON.md`, `STAR-10-READINESS.md`, `VERIFIED-DECLARATIONS.csv`,
`OPEN-MATHEMATICAL-QUESTIONS.md`, `REPRODUCTION-INSTRUCTIONS.md`,
`RECOMMENDED-INTEGRATION-ORDER.md`, plus `CL-159-AUDIT.tsv` and `SHA256SUMS`.
Earlier findings and superseded claims are kept in `handover/cl-145/` and
earlier folders; the CL-141 matrix is kept beside the CL-158 one.
