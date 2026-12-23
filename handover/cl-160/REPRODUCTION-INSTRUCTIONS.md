# Reproduction instructions (CL-160)

1. Lean 4.35.0 from `lean-toolchain`; `export PATH=$HOME/.elan/bin:$PATH`.
2. Check out the branch and run `lake build Solution`.
3. Run every `run:` step of `.github/workflows/comparator.yml` in order with
   `bash -e -o pipefail`, or push and read the `Comparator` run. Each Lean step
   compiles its module and its Research/M2 dependencies, compares every
   `#print axioms` line with `grep -Fx`, checks their number, and fails on
   `error`, `sorry` or `warning`.
4. Metadata: `python3 scripts/check_ledger.py`,
   `python3 -m unittest discover -s Tests`,
   `python3 scripts/semantic_regression.py --self-test`,
   `python3 scripts/star9_matrix.py --check`,
   `python3 scripts/star9_matrix_cl158.py --check`.
5. Single modules: `lake env lean Research/M2/<Module>.lean` after building its
   imports into `.lake/build/lib/lean/Research/M2/` with
   `lake env lean -o .lake/build/lib/lean/Research/M2/<Dep>.olean Research/M2/<Dep>.lean`.

| Branch | Commit | PR | Base |
| --- | --- | --- | --- |
| `research/cl-146-star337-quantified` | `eedfa18` | #171 | `research/quantified-logic` |
| `research/cl-146-star337-generalized` | `c65e920` | #172 | `research/generalized-logic` |
| `research/cl-147-dependency-investigation` | `4d8d33d` | #173 | `research/quantified-logic` |
| `research/cl-147-proposed-ledger-corrections` | `e940684` | #174 | #173's branch |
| `research/cl-148-context-metatheory` | `f71171e` | #175 | #169's branch |
| `research/cl-149-context-weakening-experimental` | `8d2436d` | #176 | `research/generalized-logic` |
| `research/cl-150-predicate-substitution` | `04ab37f` | #177 | #175's branch |
| `research/cl-160-handover` | see the PR | — | #177's branch |
