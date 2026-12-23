import Research.M2.ExtendedScope

/-
CL-081 · The vacuity defect, formalized with its exact generality.
Experimental, AI-drafted, pending review.

The global step hypotheses `StepsHold G α` (#131) and `XStepsHold G α` (#136)
hold exactly when `G` has no model over `α`. So every theorem that assumes one
of them and concludes something about the models of `G` is vacuous: either the
hypothesis is false, or there are no models.

The ingredients:
- Semantic interpretation: `Realizes` (Binding.lean) has values for six types
  only: ind, ind → ind → prop, ind → prop, prop, prop → prop → prop, prop → prop.
- Function types: `ind → ind` has no value at any domain (`no_function`).
- Existential quantification: `evalF` of `∃a` asks for a value realizing `a`,
  so `∃` over `ind → ind` is false everywhere.
- Expansion rules: ∗9·05 (`Expands.d05`) applies at any binder type and needs
  only that the other disjunct be elementary (`Plain`), not typed.
- Variable assignments and domain: none needed; the counterexample uses an
  arbitrary model and assignment, at any domain.
-/
namespace M2.SectionB.Defect
open T F Q Scope921 M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport
  M2.TraceSoundness XScope

/-- An elementary formula true in every model: `p ∨ ∼p` with `p` the name 0. -/
abbrev em0 : F := disj (.atom (free 0)) (.neg (.atom (free 0)))

theorem em0_true {α : Type} (σ ρ : Nat → Val α) : evalF σ em0 ρ :=
  Classical.em _

/-- The offending step: ∗9·05 at a binder of type `ind → ind`. -/
theorem bad_step : AtStep (disj (.bind exist (.arr .ind .ind) (.atom (free 0))) em0)
    (.bind exist (.arr .ind .ind) (disj (.atom (free 0)) (shift em0))) :=
  .root (.d05 ⟨True.intro, True.intro⟩)

/-- Its source is true and its target false, in every environment at every domain. -/
theorem bad_step_fails {α : Type} (σ ρ : Nat → Val α) :
    evalF σ (disj (.bind exist (.arr .ind .ind) (.atom (free 0))) em0) ρ ∧
    ¬ evalF σ (.bind exist (.arr .ind .ind) (disj (.atom (free 0)) (shift em0))) ρ :=
  ⟨.inr (em0_true σ ρ), fun ⟨v, hv, _⟩ => no_function α ⟨v, hv⟩⟩

/-- **Exact generality.** The step hypothesis holds iff the context has no model. -/
theorem stepsHold_iff {G : Ctx} {α : Type} : StepsHold G α ↔ ∀ σ : Nat → Val α, ¬ Models G σ := by
  constructor
  · intro hs σ m
    exact (bad_step_fails σ (fun _ => .invalid)).2
      ((hs bad_step σ m _).mp (bad_step_fails σ (fun _ => .invalid)).1)
  · intro h _ _ _ σ m
    exact absurd m (h σ)

theorem xstepsHold_iff {G : Ctx} {α : Type} : XStepsHold G α ↔ ∀ σ : Nat → Val α, ¬ Models G σ := by
  constructor
  · intro hs
    exact stepsHold_iff.mp (fun e σ m ρ => hs (.base e) σ m ρ)
  · intro h _ _ _ σ m
    exact absurd m (h σ)

/-- Hence the conclusion of `sound_given_steps` is always vacuous. -/
theorem sound_given_steps_vacuous {G : Ctx} {α : Type} (hs : StepsHold G α) :
    ∀ σ : Nat → Val α, ¬ Models G σ := stepsHold_iff.mp hs

theorem xsound_vacuous {G : Ctx} {α : Type} (hs : XStepsHold G α) :
    ∀ σ : Nat → Val α, ¬ Models G σ := xstepsHold_iff.mp hs

/-! ## Three different situations, kept apart -/

/-- (1) Impossible step hypothesis: a context with a model. The empty context
    has a model at every domain, so its step hypothesis is false. -/
theorem empty_ctx_model {α : Type} : Models (fun _ => none) (fun _ => (Val.truth True : Val α)) := by
  intro i a e
  cases e

theorem impossible_hypothesis {α : Type} : ¬ StepsHold (fun _ => none) α := fun hs =>
  stepsHold_iff.mp hs _ empty_ctx_model

/-- (2) Unsatisfiable context: a name of type `ind → ind` has no model at any
    domain, so the step hypothesis holds, vacuously. -/
abbrev ctxF : Ctx := fun n => if n = 0 then some (.arr .ind .ind) else none

theorem ctxF_no_model {α : Type} (σ : Nat → Val α) : ¬ Models ctxF σ := fun m =>
  no_function α ⟨σ 0, m 0 _ rfl⟩

theorem unsatisfiable_context {α : Type} : StepsHold ctxF α :=
  stepsHold_iff.mpr ctxF_no_model

/-- (3) Empty model class from the domain: individual names have no model over
    the empty domain, so the hypothesis holds there, vacuously. -/
abbrev ctxI : Ctx := fun _ => some .ind

theorem ctxI_no_model_empty (σ : Nat → Val Empty) : ¬ Models ctxI σ := fun m =>
  no_individual ⟨σ 0, m 0 _ rfl⟩

theorem empty_domain_vacuous : StepsHold ctxI Empty := stepsHold_iff.mpr ctxI_no_model_empty

end M2.SectionB.Defect

#print axioms M2.SectionB.Defect.em0_true
#print axioms M2.SectionB.Defect.bad_step
#print axioms M2.SectionB.Defect.bad_step_fails
#print axioms M2.SectionB.Defect.stepsHold_iff
#print axioms M2.SectionB.Defect.xstepsHold_iff
#print axioms M2.SectionB.Defect.sound_given_steps_vacuous
#print axioms M2.SectionB.Defect.xsound_vacuous
#print axioms M2.SectionB.Defect.empty_ctx_model
#print axioms M2.SectionB.Defect.impossible_hypothesis
#print axioms M2.SectionB.Defect.ctxF_no_model
#print axioms M2.SectionB.Defect.unsatisfiable_context
#print axioms M2.SectionB.Defect.ctxI_no_model_empty
#print axioms M2.SectionB.Defect.empty_domain_vacuous
