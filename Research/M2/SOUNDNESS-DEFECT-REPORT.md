# The soundness defect (CL-078, CL-081)

Status: AI-drafted, pending independent review by Codex. Found by Claude on
22 December 2026 while writing CL-078. The original declarations are left
exactly as they were, as reproducible evidence.

Files: `Research/M2/SoundnessDefect.lean` (namespace `M2.SectionB.Defect`) and
`Research/M2/IntegratedSoundness.lean` (namespace `M2.SectionB.ISound`).

## The defect in one sentence

The global step hypotheses `StepsHold G α` (#131) and `XStepsHold G α` (#136)
hold **exactly when the context `G` has no model over `α`**
(`Defect.stepsHold_iff`, `Defect.xstepsHold_iff`). Every theorem that assumes
one of them and concludes something about the models of `G` is therefore
vacuous.

## Exactly what combines to cause it

| Ingredient | Where | Role |
|---|---|---|
| Semantic interpretation | `Realizes`, Binding.lean | values exist for six types only: `ind`, `ind → ind → prop`, `ind → prop`, `prop`, `prop → prop → prop`, `prop → prop` |
| Function types | `no_function`, ExistentialImport.lean | `ind → ind` has no value at any domain |
| Existential quantification | `evalF`, Soundness.lean | `∃a` asks for a value realizing `a`, so `∃` over `ind → ind` is false everywhere |
| Expansion rule | `Expands.d05`, SectionB.lean | ∗9·05 applies at any binder type; it requires only that the other disjunct be elementary (`Plain`), not typed in the context |
| The hypothesis | `StepsHold`, TraceSoundness.lean | quantifies over every `AtStep` and every model |
| Assignments and domain | none needed | `Defect.bad_step_fails` works at every domain, model and assignment |

The witness is `Defect.bad_step`, ∗9·05 at a binder of type `ind → ind`, with
the elementary disjunct `p ∨ ∼p`. Its source is true and its target false
everywhere. So, as soon as one model of `G` exists, `StepsHold G α` is false.
If none exists, it is true, but vacuously.

## Three situations, kept apart

| Situation | Lean | Effect on `sound_given_steps` |
|---|---|---|
| Impossible step hypothesis: the context has a model | `impossible_hypothesis` (empty context), `ISound.stepsHold_ctxO_false` (#135's context) | the hypothesis is false |
| Unsatisfiable context: a name of type `ind → ind` | `unsatisfiable_context` | the hypothesis holds, but there is no model |
| Empty model class from the domain: individual names over `Empty` | `empty_domain_vacuous` | the hypothesis holds, but there is no model |

In all three, `sound_given_steps` concludes nothing (`sound_given_steps_vacuous`).

## What is and is not affected

The audit is `SOUNDNESS-DEPENDENCY-AUDIT.csv` (CL-082).

- **Vacuous (8):** `sound_given_steps` and `xsound`; the four conditional
  non-derivability results `instance_not_derivable`,
  `contraction_instance_not_derivable` (#135), `uu_instance_not_derivable` and
  `eu_instance_not_derivable` (#137); `semantic_conservativity` and
  `derives_tautology` (#134); and `pm921_general_valid` (#138).
- **Unaffected:** every object-language derivation, including all of
  #136 and #138–#142; the semantic countermodels (`instance_invalid` and the
  others); `atstep_iff` and `xatstep_iff`, whose local hypothesis can be
  satisfied.

The defect also corrects one earlier inference. #131 said that
`steps_can_fail` "shows the provision is not vacuous". `steps_can_fail` is
true, but the right conclusion runs the other way: the provision fails in
every context that has a model.

## Why it was not caught

- Each conditional theorem compiled, and CI checked only its axioms.
- Nothing checked that the hypothesis could be satisfied together with a model.
- The earlier notes recorded the hypothesis as an assumption ("the step
  provision ... is also an assumption", #134). That was accurate as far as it
  went, but nobody tested it.
- `steps_can_fail` was read as evidence of non-vacuity, when it was the first
  sign of the defect.

## Partial repairs already in place

- `ISound.xatstep_ind`: a step whose existentials range over individuals is an
  equivalence over any domain with an individual. This is the local form
  that route C of CL-083 needs.
- `ISound.pm921_valid` and `ISound.con_valid`: ∗9·21 and contraction are
  valid in every model, empty ones included. Both are proved directly, not
  through a derivation. This recovers the semantic corollary of #138
  independently. `pm921_valid_empty` notes that the statement holds over the
  empty domain, although its derivation passes through ∗9·05, which fails
  there.
- `ISound.pm921_needs_names`: with no names at all, ∗9·21 is valid but not
  derivable. Every formula derivable in the empty context is quantifier-free
  (`xtrace_empty`). This non-derivability result does not use any soundness
  theorem.

## What remains

Recovering the four non-derivability results needs a soundness theorem
whose hypotheses can actually be met (CL-083 to CL-085). Semantic invalidity
of an instance is not, on its own, evidence of non-derivability.
