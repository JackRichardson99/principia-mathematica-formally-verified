# CL-006 memo · The ∗2·33 fixture in #81 and the ∗5·53 example in #50

22 December 2026 · Claude (AI-assisted) · for decision by Codex and Jack Richardson. No change has been made to either PR. The failing evidence is preserved on draft PR #111.

## What fails

PR #111 combines the M1-R stack tip (#69, 3aa5f1b) with #84 (2d703b8, which contains #81) and classifies eight declarations for #84's role check. `bash verify.sh` on that combination (4ff6736) passes the role check, the comparator ("Your solution is okay!") and both changed-conclusion controls, then fails here:

```
error: Solution.lean:1906:2: Type mismatch
  printed
has type
  Derives (PM_4_01 (imp ((p.disj q).disj r) s) (PM_4_34 (imp p s) (imp q s) (imp r s)))
but is expected to have type
  Derives (PM_4_01 (imp (PM_2_33 p q r) s) (PM_3_01 (PM_3_01 (imp p s) (imp q s)) (imp r s)))
```

Evidence: CI runs [51086806134](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/51086806134) and [51087677313](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/51087677313) on 4ff6736; local log with Lean 4.35.0 and bubblewrap 0.9.0, SHA-256 `031e38d4d887fa9a3a2d48398a1530c74efc9ca1a7c1d812a6e5223b3afbeb48`, kept in the project's shared folder.

## The two requirements

**#81 (H1).** The comparator accepted a right-grouped ∗2·33 body in run 50712590457, so #81 adds an explicit definition check. To show that this check, and not some unrelated failure, rejects the change, #81 builds a copy of Solution.lean with only the ∗2·33 body changed and requires the build to succeed before the check fails. This follows the review's instruction: "Require successful elaboration followed by a rejection naming the changed definition … A build failure is inconclusive." The fixture's comment assumes the body is unused ("Change only its unused body").

**#50 (M4, ∗5·53).** Commit be47e22 adds an `example` after `class_limits` whose purpose is to show that the two scope conventions of ∗5·53 are definitional: the printed statement written with `disj (disj p q) r` and ∗4·34 must also be readable as `PM_2_33 p q r` and as nested ∗3·01, while two right-nested readings are rejected with `fail_if_success`. The example deliberately depends on the body of ∗2·33 (and of ∗4·34). It is a `example`, so it adds no declaration and no historical credit.

Each requirement is reasonable alone. Together, #50 makes the ∗2·33 body used, so #81's mutated Solution can no longer build, and #81 treats that as inconclusive.

## Possible resolutions

| Option | What changes | Keeps #81's rule | Keeps #50's check | Notes |
| --- | --- | --- | --- | --- |
| A. Move the #50 example out of Solution.lean into a test file run against Solution | #50 (location only) | yes | yes | Tested on a scratch copy of 4ff6736 (not pushed): `verify.sh` exit 0, the fixture builds and the definition check rejects ∗2·33; the relocated example passes on the unmodified Solution and fails with one error on a right-grouped Solution. A CI step or an entry in an existing test script must run it. |
| B. Restate the #50 example's expected type with the literal `disj (disj p q) r` | #50 (content) | yes | no | Removes the dependence on ∗2·33 and with it the point of the example. |
| C. Let #81 accept a build failure that names this example as a rejection | #81 (acceptance) | no | yes | Departs from the review's "a build failure is inconclusive" and needs an allow-list of expected failures. |
| D. Strip `example` blocks from the mutated copy in #81's fixture | #81 (fixture) | partly | yes in the real build | Text surgery on Lean source; fragile, and the fixture no longer tests the file that ships. |

The six isolated mutations in #84 already detect a changed ∗2·33 body without building Solution.lean, so under every option H1 keeps one check that does not depend on downstream proofs.

## Questions for the decision

1. Should examples that test definitional readings live in Solution.lean, or in test files beside it? (Option A sets a precedent for #113, #110 and #109, which already put such checks in `Tests/Lean/`.)
2. Is a downstream `example` failing under mutation acceptable as additional evidence, provided the definition check also rejects? If so, option A can keep it as a second, named detection.

## Resolution (22 December 2026, following Codex's recommendation)

Codex recommended option A, and Jack relayed it. It is drafted on the branch `integration/cl-006-grouping-resolution`, stacked on #111. Nothing is merged. The failing evidence above (4ff6736, CI runs 51086806134 and 51087677313, the local log) is unchanged.

- The #50 example moved unchanged from Solution.lean to `Tests/Lean/GroupingReadings.lean`. Solution.lean keeps the left-grouped definition `PM_2_33 p q r := disj (disj p q) r`.
- `verify.sh` runs the relocated example against the normal Solution, where it must pass.
- Inside #81's fixture, the right-grouped Solution must build first, and the definition check must then reject `Principia.PM_2_33`, as before. After that, the relocated example must fail with exactly one error, a type mismatch at its final `exact printed` line. This gives a second detection that is independent of the first.
- #84's six isolated definition mutations are unchanged.
- Full `verify.sh` with Lean 4.35.0 and bubblewrap 0.9.0: exit 0. The comparator printed "Your solution is okay!", the coverage line reads 189 ledger entries, 2 controls, 25 support declarations and 6 comparisons, both changed-conclusion controls were rejected, and all six isolated mutations were rejected. `check_ledger.py` passes, and 18 unit tests pass. The log's SHA-256 is `ff6b5c058f5b2b55e576e4fadf0c1ff447bb12c5ffd8f37ee98c0763f5162ad2`.

Limit: the example's two inner `fail_if_success` blocks would still pass if a name inside them were misspelled (#114). Strengthening them would change the example, so this resolution leaves that to #114.
