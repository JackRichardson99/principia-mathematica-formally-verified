# Reproduction

- **Toolchain.** Lean 4.35.0, from `lean-toolchain`. Put elan on `PATH`:
  `export PATH=$HOME/.elan/bin:$PATH`.
- **Building.** Check out the branch of the PR you want, then run `lake build
  Solution`.
- **Checking one module.** For each module in `.github/workflows/comparator.yml`:
  1. Build its dependencies as oleans, in the order the step lists, with
     `lake env lean -o .lake/build/lib/lean/Research/M2/<M>.olean Research/M2/<M>.lean`.
  2. Run `lake env lean Research/M2/<M>.lean`.
  3. Compare the output with the step's exact `#print axioms` lines.
- **Running a step locally.** Copy the step's `run:` block into a script, set
  `RUNNER_TEMP` to any directory, and run it with `bash -e`. Every step on
  #138 to #150 was run this way before pushing, and each exited 0.
- **The semantic regression check.** Run `python3 scripts/semantic_regression.py
  --self-test` (#147 onward).
- **The contraction searches.** See `scripts/contraction/README.md` (#150).
  - The matrix searches need python-sat.
  - The searches only propose results. Lean checks every result.


## CL-101 to CL-110 (23 Dec)

On each branch, with Lean 4.35.0 (`export PATH=$HOME/.elan/bin:$PATH`):

```
lake build Solution
python3 scripts/semantic_regression.py --self-test
# then each new comparator step, for example:
lake env lean Research/M2/TypedSemantics.lean      # #151
lake env lean Research/M2/TypedModels.lean         # #151
lake env lean Research/M2/Separation911.lean       # #152
lake env lean Research/M2/SuccessiveExtension.lean # #153
lake env lean Research/M2/ContractionMatrix6.lean  # #154
lake env lean Research/M2/AffineSequent.lean       # #154
lake env lean Research/M2/AffineFree.lean          # #154
lake env lean Research/M2/Star10Readiness.lean     # #156
```

Each module needs the oleans of its imports first. The comparator step for
each module lists them in order. The untrusted generators are in
`scripts/contraction/` (`affine_mll_search.py`, `emit_aseq.py`,
`matrix_sat.py 6`).
