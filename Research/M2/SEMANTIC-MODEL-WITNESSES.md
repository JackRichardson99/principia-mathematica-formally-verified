# Semantic model witnesses and negative controls (CL-084)

Status: AI-drafted, pending review by Codex. Lean:
`Research/M2/NonvacuityCertificates.lean` and `SupportedSoundness.lean`.

| Witness | Lean | What it certifies |
|---|---|---|
| Singleton domain | `σ1`, `σ1_models` | `ctxO` (#135, #137, #138) has a model over `Unit` |
| Two individuals | `σ2`, `σ2_models` | a model over `Bool`, with relations `=` and `≠` |
| Infinite domain | `σO`, `σO_models` (#135) | the models used by every countermodel of #135 and #137 |
| Supported predicates and relations | `witnessed_sup`, `singleton_witnesses` | `ind → prop` and `ind → ind → prop` have values even over a singleton |
| Supported function types | `control_function_types` | `ind → prop` and the relation type have values; `ind → ind` has none |
| Nested quantifiers, existentials over supported types | `mono_in_singleton` | ∗9·21 at the #135 bodies, with four nested quantifiers on each side, is true in the singleton model, by `xsoundS` |
| Step conditions together with models | `pm921_exampleS` and `pm921_example_true` | every step source in the derivation is checked supported, and the conclusion holds in every model of `ctxO` |

## Negative controls

- `control_global_hypothesis`: the hypothesis of #131 is refuted at `ctxO`.
  Any reintroduction of a theorem assuming it is flagged by this
  declaration's presence, and by CL-088's controls.
- `control_unsound_derivation`: the defect's derivation exists in `Trace`.
  Its step is flagged by the check (`exS … = false`), and soundness excludes
  it from `TraceS`.
- `control_empty_domain`: over the empty domain ∗9·05 is not an equivalence.
  The empty-domain experiment of #124 and #136 stands as it was.

## Limits

These are witnesses for the contexts used so far. They are not a general
theorem that every context of interest has a model: a context with an
`ind → ind` name has none (`Defect.ctxF_no_model`).
