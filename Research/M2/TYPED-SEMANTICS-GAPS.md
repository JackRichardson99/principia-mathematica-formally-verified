# Gaps in the typed semantics of #151 (CL-120)

23 December 2026 · Claude (AI-assisted) · experimental, pending independent review by Codex.

## Status of each component

| Component | State in #151 | Gap | Status after CL-120 |
| --- | --- | --- | --- |
| Types | simple types `ind`, `prop`, `arr a b` | no ramified orders | open (outside this semantics) |
| Function spaces | `Dom α (arr a b) = Dom α a → Dom α b`, full function spaces | only standard models; no general (Henkin) models | open; matters only for a completeness question |
| Formula quantifiers | a binder of type `k` ranges over all of `Dom α k` | none found | — |
| Term quantifiers | `all ind` gets a value; `all k` for any other `k` has none (`typed_term_uninterpreted`) | a well-typed term quantifying over propositions or functions is uninterpreted | open; recorded, not built |
| Typed substitution | `tev_ren`, `applyF_iff`, `instantiate_iff`, `generalize_iff`, `shift_iff`, `insert_iff` | no formula-for-predicate substitution (the syntax has no term for it, see CL-118) | open |
| Model existence | `typed_models_exist`, for the one context `ctxO` | every other context | **closed**: `tmodels_exist` for every context |
| Inhabitation | every type is inhabited once α is (`every_type_inhabited`) | all three soundness theorems assume one individual `x : α` | open: whether `TModels G σ` alone suffices is not proved |
| Soundness | `tsound` (Trace), `txsound` (XTrace), `tgsound` (GTrace) | not covered by the semantic regression guard: its name pattern missed the `t` prefix | **closed**: the guard now matches `t?[gx]?sound…`; all three are registered |
| Non-vacuity witnesses | `typed_models_exist` for `ctxO` | none for other contexts; nothing showing the conclusion is not trivially true | **closed**: `tsound_hypothesis_satisfiable` (every context) and `typed_nontrivial` (a well-typed atom false in a typed model) |
| Completeness | none | no completeness result for any calculus | open |

When the guard was widened it failed on exactly the three unregistered typed soundness theorems. After they were registered it passed, with 1092 declarations scanned. That confirms the gap was real and is now covered.

## Counterexamples preserved

- `trace_unsound` (evalF): `Trace` derives a formula that is false under `evalF`. Unchanged and still checked.
- `trace_unsound_every_domain`: the same at every domain. Unchanged.
- `badF_typed_valid`: that formula is valid in every typed model, so the defect belongs to `evalF` relative to `Trace`. Unchanged.
- The non-derivability results for the #135 instances and `consistent_G`. Unchanged.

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
