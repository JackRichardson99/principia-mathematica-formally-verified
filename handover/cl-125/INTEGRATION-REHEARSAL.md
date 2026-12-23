# Integration rehearsal (CL-123)

Provisional, pending review by Codex. Both branches are disposable. **Nothing is merged into main.**

## Branch A: `integration/cl-123-a-quantified` at `398d7d5`

Built from main `18a14c9`, merging in order:

1. #159: the reconciled Section A, which contains both review stacks, #125, #123, #111, #84 and #81.
2. #16, #82, #108, #109, #110, #113, #114, #115.
3. The research chain through #135 (#15 to #131, #135).
4. #116, #117, #119, #120, #121, #126, #127, #128, #129, #130, #133, #134, #137, #145.

Conflicts and how each was handled:

- `Research/M2/README.md` (#119). Both new sections were kept, renumbered 6 and 7.
- `comparator.yml`. Rebuilt step by step (29 steps, one three-way merge, no conflict).
- The restored #120 check found stale ledgers. Both Section B ledger CSVs were regenerated (#128 had moved five rows and added two citations).

Verification:

- Local: all 29 steps pass, `verify.sh` exits 0, `check_ledger.py` passes, and 18 tests pass.
- CI run 51236871064: success.

## Branch B: `integration/cl-123-b-experimental` at `ea3453c`

Branch A plus #160 (which carries the generalized chain #136 to #156, #157 and #158) and #139. The workflow was rebuilt step by step: 60 steps, which is the 57 of the CL-109 dry run plus alpha-equivalence (#119), the Section A alternatives (#159) and the #145 port (#160).

Verification:

- Local: all 60 steps pass.
- `semantic_regression.py --self-test` passes (1190 declarations scanned).
- CI run 51239587839: success.

## Left out, and why

- #43: external contributor, untouched.
- #132: closed as superseded.
- #112: superseded by #159's reconciliation. Not closed, because closing needs approval.
- #10: old pilot, superseded by main. Not closed.
- #161 to #166: opened after the rehearsal; each has its own CI.

The tools are in `tools/`:

- `build_rehearsal.py` merges in order. It defers workflow conflicts, takes the union of registry rows, and stops on any other conflict.
- `consolidate_workflow.py` rebuilds the workflow one step at a time.
- `run_workflow_locally.py` runs every workflow step locally.
- `make_ci_step.py` writes a module's CI step.
