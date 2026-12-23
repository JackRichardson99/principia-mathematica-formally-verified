# Consolidated CI: inventory of verification obligations (CL-115)

23 December 2026 · Claude (AI-assisted) · provisional, pending independent review by Codex. No acceptance criterion was changed.

## Why the workflow was rebuilt again

The CL-109 dry run (57 steps, `8fd211c`, CI run 51217658974) rebuilt `comparator.yml` by taking one base file and appending the other branches' steps only when the step name was new. That rule silently loses two kinds of obligation:

1. **A step whose body another branch extended.** `Check M2 substitution` exists on 49 branches with 49 different bodies. #120 (CL-018) added two lines that regenerate the Section B ledgers and diff them against the committed CSVs. The dry run kept the #107 body, so this check vanished.
2. **A step from a branch left out for an unrelated reason.** #119 was left out because of a README conflict, so `Check alpha-equivalence on M2 named syntax` vanished with it.

Both were found by comparing, for every open PR head, every step name and every token in every step body against the dry run.

## The rebuild rule now

`consolidate_workflow.py` treats each step on its own:

- It collects the step's body at every included ref.
- A ref that is an ancestor of another included ref holding the step is superseded.
- Divergent bodies are combined by a three-way merge of that step alone, with the body at the two refs' merge base as ancestor.
- Any conflict, and any step a descendant deleted, is reported and never resolved silently.

On the rehearsal sets there was exactly one three-way merge (`Check M2 substitution`, #107's line with #120's) and no conflicts or deletions.

## Comparison with the 57-step run

| | Dry run `8fd211c` | Branch A `398d7d5` | Branch B `ea3453c` |
| --- | --- | --- | --- |
| Steps | 57 | 29 | 60 |
| Added against the dry run | | | alpha-equivalence (#119), Section A alternatives (#159), the #145 port (#160) |
| Body changed against the dry run | | | `Check M2 substitution` (gains #120's ledger regeneration) |
| Removed against the dry run | | the 31 steps of the experimental chain, by design (Decision 4) | none |
| #132's step | reverted | absent | absent (closed as superseded) |

Every one of the 59 distinct step names found on any open PR head is accounted for: 58 are in branch B, and the remaining one is #132's, absent by decision.

## The first real failure the restored check found

On branch A, #120's regeneration step failed. #128 had added ∗9·501 docstrings and citations to `Scope95` after #120's ledgers were committed, so five rows had moved and two citation rows were missing. The rehearsal regenerated both CSVs (commit "Rehearsal: regenerate #120's Section B ledgers after #128"). In a real integration, #120's ledgers need the same regeneration. The dry run could not have seen this.

## Obligations by category

The per-step table is [CI-OBLIGATIONS.csv](CI-OBLIGATIONS.csv) (60 rows for branch B, with the category, the PR that introduced the step, whether it was in the dry run, whether its body changed, and whether it is in branch A).

| Obligation | Where it is enforced | Source | A | B |
| --- | --- | --- | --- | --- |
| Comparator | `verify.sh`: `lake comparator` on every target in `comparator.json` (191 theorems, 6 definitions) | main | yes | yes |
| Definition integrity | `verify.sh`: `check_definitions` in each module; six isolated mutations; #81's right-grouped ∗2·33 fixture | #81, #84 | yes | yes |
| Primitive calculus integrity | `verify.sh`: `check_basis` against 18a14c9; step "Check the calculus against its proposed specification"; the Bernays step | #82, #109, main | yes | yes |
| Historical statement coverage | `verify.sh` coverage assertion (189 ledger entries, 2 controls, 25 support, 6 comparisons); `check_ledger.py` and 18 unit tests; step for ∗3·1 and ∗3·11 unexpanded | #84, main, #110 | yes | yes |
| Axiom auditing | `verify.sh` per-target axiom whitelist; per-module `#print axioms` greps in 51 steps | main and every research PR | yes | yes |
| Negative regression controls | `verify.sh` changed-conclusion controls; steps for carried-over controls (#113), negative tests by type mismatch (#114), quantified-definition controls (#127), soundness defect (#143) | main, #113, #114, #127, #143 | yes, except #143 | yes |
| Substitution checks | steps "Check M2 substitution", renaming laws, alpha-equivalence | #15 to #107, #117, #119 | yes | yes |
| Semantic regression guards | `semantic_regression.py --self-test` (1190 declarations scanned on B) | #147 | no | yes |
| Non-vacuity certificates | step for CL-084 certificates; registry `NONVACUITY-REGISTRY.csv` | #144, #147 | no | yes |
| Historical grouping controls | `Tests/Lean/GroupingReadings.lean` run twice by `verify.sh`; the Section A alternatives step | #123, #159 | yes | yes |
| Contraction certificates | 11 steps: matrices, searched derivations, lifted proofs, affine sequent embedding and affine proofs | #146, #150, #154 | no | yes |

## Weaknesses recorded, not changed

- Nine steps that audit axioms do not reject warnings: the Bernays step and eight early M2 steps (substitution, assertion rules, expansions, existential import, bridge, renaming, alpha-equivalence, ramified types). A `sorry` would still fail them, because each requires "does not depend on any axioms" for every named declaration. The four Section A control steps (specification, unexpanded statements, carried-over controls, negative tests) test by expected failures, so the warning check does not apply to them.
- Semantic regression guards and non-vacuity certificates exist only on the experimental chain, because #147 is stacked on #146. A non-experimental integration (branch A) therefore runs without them. Restacking #147 onto the quantified chain would fix this; it needs a decision.
- The obligation scan compares step names and tokens. A check rewritten under a new name with different tokens would look like a removal plus an addition, and would need a human to judge equivalence.
