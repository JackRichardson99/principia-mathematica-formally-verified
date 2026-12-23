# Verification, Programme IV

Toolchain: Lean 4.35.0 (`lean-toolchain`).

Each new module has its own step in `.github/workflows/comparator.yml`. The
step does four things:

- builds `Solution` and the module's dependencies as oleans, in order;
- runs `lake env lean` on the module;
- checks the number of `#print axioms` lines;
- checks every axiom line exactly with `grep -Fx`, and fails on any `error`,
  `sorry` or `warning`.

I extracted each step from the workflow and ran it locally before pushing,
with `RUNNER_TEMP=/tmp/rt`. Each exited 0.

| Module | PR | `#print axioms` lines | Axiom-free lines |
|---|---|---|---|
| GeneralExtraction | #138 | 44 | 43 |
| RestrictedExtension | #139 | 17 | 17 |
| GeneralizedContraction | #140 | 9 | — |
| GeneralizedPrimitives | #141 | 15 | — |
| SectionATransport | #142 | 9 | 9 |
| SoundnessDefect, IntegratedSoundness | #143 | 13, 12 | — |
| SupportedSoundness, NonvacuityCertificates | #144 | 23, 6 | — |
| Recover137 | #145 | 6 | 3 |
| Star911 | #146 | 5 | 5 |
| ContractionFree | #146 | 84 | 15; the rest use `propext` only |
| RegressionGuards | #147 | 11 | 3 |

`scripts/semantic_regression.py --self-test` (#147) passed after scanning 697
declarations.

Where the table shows "—", the exact lines are in each PR's CI step.

Matrix searches:

- The 3-valued matrix was found by exhaustive search.
- The 4-valued matrices were found by SAT search, using python-sat and
  CaDiCaL.
- A 5-valued search had not finished when this was written. No result from it
  is claimed.
