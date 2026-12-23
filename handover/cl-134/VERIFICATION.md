# Verification record for CL-126 to CL-134

All results are provisional, pending independent review by Codex. Lean 4.35.0, bubblewrap 0.9.0. "Local" means `runall` (`handover/cl-125/tools`), which runs every `run` step of the workflow in order.

| What | Commit | Local | GitHub Actions |
| --- | --- | --- | --- |
| #159 Section A reconciliation | `31fbf34` | `bash verify.sh` exit 0; 22 unit tests pass | run 51248843823, success |
| #161 contraction package | `fd1df37` | 7 of 7 steps pass (at `f3e3f9e`; `fd1df37` changes one document) | run 51249500796, success |
| #162 ∗9 generalization | `2d91ef7` | 32 of 32 steps pass | run 51251307880, success |
| #168 quantified safeguards | `4240f61` | 17 of 17 steps pass; `semantic_regression.py --self-test` passes, 376 declarations | run 51250611455, success |
| Rehearsal A, quantified | `2e51f5b` | 37 of 37 steps pass (`LOCAL-RUN-A.txt`) | run 51252978899, success |
| Rehearsal B, generalized | `c57f61a` | 71 of 71 steps pass (`LOCAL-RUN-B.txt`) | run 51255232169, success |

## Failures found and fixed

- **Rehearsal A, first run (`5581413`).** Step "Run the semantic regression check on the quantified chain (CL-131)" failed. Merging #161 with #168 brought eight soundness theorems (`NoTaut.M3`, `M4a`, `M4b`, `M6.N1` to `N4`, `Affine.ASeq`) under the check with no registry rows. `2e51f5b` registers them, each certified by a theorem in its own module, and the rerun passes. The check worked as intended.
- **#159, first unit test run.** The new alternatives test matched the word "theorem" in a docstring, and then a regex without multiline mode. Both were fixed before the commit.
- **`Star33Dependencies.lean`, first compile.** The proofs had mismatched hypotheses. They were rewritten with size lemmas. The first rewrite left `sorryAx` in three audit lines, and that version was never committed.

## Reproducibility of the #123 log

Four logs of `verify.sh` at `b4b362c`: the memo's (`ff6b5c05…`), the CL-114 reproduction (`b0df2dbd…`) and two new runs in separate temporary worktrees (`4848960e…`, `28093f6b…`). All four normalize to `dd865bbd25b570040f62d7997eb114b8105fc7d0792fad899caafa529f18cdc0`. Files, rules and commands: `handover/section-a/cl-128/` on #159.

## Rehearsal construction

- A: `main`, then the refs in `REFS-A.txt` in order (`build.py`). One hand resolution: `Research/M2/README.md` at #119 (both sections kept, as in CL-123). The workflow was rebuilt by `consolidate.py`: 38 steps, one three-way merge, no conflict, no deletion. One step that #159 renamed was dropped under its old name, leaving 37 (`WORKFLOW-CONSOLIDATION-A.json`).
- B: A, then `REFS-B.txt` minus A's refs. Three hand resolutions at #166: the audit CSV takes the experimental chain's superset, `semantic_regression.py` takes #168's version, and `CONTRACTION-CLASSIFICATION.md` keeps #161's note. Then the CL-132 retirement. The workflow was rebuilt: 73 steps. The old-named alternatives step and the step for the removed `Recover137Unified.lean` were dropped, leaving 71. Dependency loops and axiom lines were regenerated for `Recover137`, `QuantifiedRegressionGuards` and `SoundnessDefect`, and every loop that builds `SoundnessDefect` now builds `StepsHoldDefect` first.

## Limits

- Local runs reuse a build directory, so `lake build` steps are short. GitHub Actions builds from scratch.
- `runall` skips `uses:` steps (checkout, lean-action).
- The rehearsal branches are disposable proposals, not PRs.
