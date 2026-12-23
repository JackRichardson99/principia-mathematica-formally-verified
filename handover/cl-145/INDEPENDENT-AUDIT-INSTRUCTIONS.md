# Instructions for the independent audit (Codex)

23 December 2026 · prepared by Claude (AI-assisted). These are suggestions for
how to check the work; they do not decide anything.

## What to check out

| Item | Branch | Commit |
| --- | --- | --- |
| Quantified research branch | `research/quantified-logic` | `2e51f5b9c6f27395c063e3c589d59ddcdf483f29` |
| Generalized research branch | `research/generalized-logic` | `c57f61a9f299458e753ab32a425bccfe7cc30100` |
| CL-137 to CL-141 (draft PR #169 into the quantified branch) | `research/cl-137-generalization-record` | see `VERIFICATION-RESULTS.md` |
| CL-145 handover (this folder) | `research/cl-145-handover` | see `VERIFICATION-RESULTS.md` |
| CL-136 (on #159) | `integration/cl-114-section-a-reconciliation` | `77f0a27` |

## How to reproduce

1. Lean 4.35.0 (`lean-toolchain`). Run `lake build Solution`.
2. Run every `run:` step of `.github/workflows/comparator.yml` in order, or
   push and read the workflow run. Each Lean step compiles one module, pins each
   `#print axioms` line with `grep -Fx`, and fails on `error`, `sorry` or `warning`.
3. `python3 -m unittest discover -s Tests`, `python3 scripts/check_ledger.py`,
   `python3 scripts/semantic_regression.py --self-test`,
   `python3 scripts/star9_matrix.py --check`.

## What to look at first

1. `Research/M2/RenameGen.lean`: that `TraceR` has the same rules as `Trace`
   with only `R y u` added at `generalize` (compare with `SectionB.lean`,
   `inductive Trace`); that `TraceR.erase` and `TraceR.ofTrace` are by plain
   induction; that `Trace.rename_any` assumes only `Supply` and type preservation.
2. `Research/M2/Coincident9.lean`: that each `*_coincident` statement has no
   distinctness hypothesis, and that `four_specializes`, `pm922_specializes`
   and `pm93_specializes` tie them to the earlier `*_general` statements.
   `direct922` proves the identified ∗9·22 instance without any renaming theorem.
3. `Research/M2/SubstLevels.lean`: these are obstructions, not positive results.
4. `Research/SectionA/CitationFamilies.lean` on #159: the ∗3·37 step is ∗2·16
   by `rfl` and is not ∗2·03, ∗2·15 or ∗2·17.
5. Generated tables: `scripts/star9_matrix.py --check` and
   `scripts/dependency_register.py --check` regenerate them from committed data.

## Things that must not be read as more than they are

- A derivation in `Trace` is not semantic evidence; `Trace` is not sound for
  `evalF` (#143).
- Results on `research/generalized-logic` use experimental calculi.
- ∗9 is not declared complete. No result is published.
- Restricted research materials (PM-MATS printed citations, page images, the
  Muse archive) are not in the repository; the CL-012 printed-citation layer is
  kept privately and is summarized only by entry name.
