# Verification results for CL-135 to CL-145 (CL-144)

23 December 2026 · Claude (AI-assisted) · provisional, pending independent
re-run by Codex. Every result below was observed in this session; none is
inferred.

Toolchain: Lean 4.35.0 (from `lean-toolchain`), Python 3. Local runs use the
cloud workspace and the bubblewrap sandbox of `verify.sh`.

## GitHub workflow runs (`Comparator`, all `completed / success`)

| Branch | Commit | Event | Run |
| --- | --- | --- | --- |
| `research/quantified-logic` | `2e51f5b` | push | 51317595439 |
| `research/generalized-logic` | `c57f61a` | push | 51317602090 |
| `research/cl-137-generalization-record` (#169) | `de98d47` | push / pull_request | 51320997797 / 51321040281 |
| `research/cl-137-generalization-record` (#169) | `ebfc7e1` | push / pull_request | 51321606212 / 51321619580 |
| `integration/cl-114-section-a-reconciliation` (#159) | `77f0a27` | push / pull_request | both `Comparator` checks success (check runs on the commit) |

## Local runs of every `run:` step (CL-144)

Command, for each branch: run every `run:` step of
`.github/workflows/comparator.yml` in order with `bash -e -o pipefail`
(script: an untrusted local helper that reads the workflow; not committed).
The two `uses:` steps (checkout and the Lean action) are not run locally.
Per-step results are in `REGRESSION-AUDIT.tsv`.

| Branch | Commit | Workflow steps | `run:` steps passed | Failures |
| --- | --- | --- | --- | --- |
| `research/quantified-logic` | `2e51f5b` | 37 | 35 of 35 | 0 |
| `research/generalized-logic` | `c57f61a` | 71 | 69 of 69 | 0 |
| `research/cl-137-generalization-record` | `ebfc7e1` | 40 | 38 of 38 | 0 |

Each Lean step compiles its module, compares every `#print axioms` line with
`grep -Fx`, checks the number of `#print axioms` lines, and fails on `error`,
`sorry` or `warning`.

Also on `ebfc7e1`: `python3 -m unittest discover -s Tests` (27 tests, OK);
`python3 scripts/check_ledger.py`; `python3 scripts/semantic_regression.py
--self-test` (1082 declarations scanned; the injected violations caught);
`python3 scripts/star9_matrix.py --check` (up to date).

## Source scan

`git grep` over tracked `.lean` files, comment lines excluded:

| Branch | Commit | `.lean` files | `sorry` or `admit` | `axiom` declarations |
| --- | --- | --- | --- | --- |
| `research/quantified-logic` | `2e51f5b` | 46 | 0 | 0 |
| `research/generalized-logic` | `c57f61a` | 72 | 0 | 0 |
| `research/cl-137-generalization-record` | `ebfc7e1` | 49 | 0 | 0 |

Axioms used by the new declarations: none, `propext`, or `propext` and
`Quot.sound` (each pinned in CI).

## Limitations

- The local runs reused each worktree's build directory, so they are not
  clean builds; the GitHub runs are clean.
- The source scan reads text, not elaborated terms; the pinned axiom lines are
  the stronger check.
- Passing CI shows that the stated theorems are proved in the stated calculi.
  It does not show that `Trace` is sound (it is not, #143) or that a formula is
  a faithful reading of the printed text.
