# Soundness status (CL-125)

Provisional, pending review by Codex. Sources: `TYPED-SEMANTICS-GAPS.md` (#164), `NONVACUITY-REGISTRY.csv` and the CI steps.

## Non-vacuity

Every theorem named `t?[gx]?sound(S|_given_steps)?` in `Research/M2` must have a registry entry, and `semantic_regression.py --self-test` enforces this. CL-120 widened the pattern to cover the typed soundness theorems, which had escaped it.

| Theorem | Registry status | Evidence |
| --- | --- | --- |
| `soundS`, `Recover137.soundS`, `xsoundS`, `gsoundS` | certified | `soundS_nonvacuous`, `uu_instance_not_derivableS`, `gsoundS_nonvacuous` |
| `tsound`, `txsound`, `tgsound` | certified (CL-120) | `tsound_hypothesis_satisfiable` (a typed model for every context) |
| `sound_given_steps`, `xsound` | vacuous: their hypotheses `StepsHold` and `XStepsHold` are impossible | `SOUNDNESS-DEPENDENCY-AUDIT.csv` |

## Extent of semantic verification, by calculus

| Calculus | Untyped `evalF` | Typed models (CL-102) |
| --- | --- | --- |
| `Trace` | not sound (`trace_unsound`); sound only under `StepsHold`, which is impossible (`sound_given_steps_vacuous`) | sound (`tsound`), given one individual |
| `TraceS` | sound (`soundS`, also `Recover137.soundS`), non-vacuous (`soundS_nonvacuous`) | sound, because `TraceS ⊆ Trace` |
| `XTrace` | sound only under `XStepsHold`, which is impossible (`xsound_vacuous`) | sound (`txsound`) |
| `XTraceS` | sound (`xsoundS`) | sound, through `XTrace` |
| `GTrace` | no evalF soundness | sound (`tgsound`) |
| `GTraceS` | sound (`gsoundS`), non-vacuous (`gsoundS_nonvacuous`) | sound, through `GTrace` |
| `GTraceL n` | none separately | sound: contained in `GTrace` (`GTraceL.toG`) |
| `GTraceP` | none separately | sound: contained in `XTrace` (`plain_conservative`) |
| `DerivesC` (Section A without ∗1·2) | classical truth through `Derives`; seven matrix semantics (`M3`, `M4a`, `M4b`, `M6.N1–N4`) | — |

The two columns are different statements, and neither implies the other. Every typed result assumes the full function-space model and one individual.
