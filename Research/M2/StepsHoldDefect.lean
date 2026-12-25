import Research.M2.TraceSoundness

/-
CL-131 · The vacuity of `StepsHold` (#131), on the quantified chain alone.
Experimental, AI-drafted, pending review by Codex.

#143 (`SoundnessDefect.lean`) proves that `StepsHold G α` and `XStepsHold G α`
hold exactly when `G` has no model over `α`. That module imports the extended
scope rules (#136) for `XStepsHold`, so it cannot be used on the quantified
chain. This module states and proves the `StepsHold` half from the quantified
modules only, so that the regression guards of #147 can be checked on this
chain. The argument is #143's: ∗9·05 at a binder of type `ind → ind` takes a
true formula to a false one, because `ind → ind` has no value.

In the integrated branch, `SoundnessDefect.stepsHold_iff` can then be obtained
from `QDefect.stepsHold_iff` instead of being proved twice (CL-132).
-/
namespace M2.SectionB.QDefect
open T F Q Scope921 M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport
  M2.TraceSoundness

/-- An elementary formula true in every model: `p ∨ ∼p` with `p` the name 0. -/
abbrev em0 : F := disj (.atom (free 0)) (.neg (.atom (free 0)))

theorem em0_true {α : Type} (σ ρ : Nat → Val α) : evalF σ em0 ρ :=
  Classical.em _

/-- ∗9·05 at a binder of type `ind → ind`. -/
theorem bad_step : AtStep (disj (.bind exist (.arr .ind .ind) (.atom (free 0))) em0)
    (.bind exist (.arr .ind .ind) (disj (.atom (free 0)) (shift em0))) :=
  .root (.d05 ⟨True.intro, True.intro⟩)

/-- Its source is true and its target false, in every environment at every domain. -/
theorem bad_step_fails {α : Type} (σ ρ : Nat → Val α) :
    evalF σ (disj (.bind exist (.arr .ind .ind) (.atom (free 0))) em0) ρ ∧
    ¬ evalF σ (.bind exist (.arr .ind .ind) (disj (.atom (free 0)) (shift em0))) ρ :=
  ⟨.inr (em0_true σ ρ), fun ⟨v, hv, _⟩ => no_function α ⟨v, hv⟩⟩

/-- The step hypothesis of `sound_given_steps` holds iff the context has no model. -/
theorem stepsHold_iff {G : Ctx} {α : Type} : StepsHold G α ↔ ∀ σ : Nat → Val α, ¬ Models G σ := by
  constructor
  · intro hs σ m
    exact (bad_step_fails σ (fun _ => .invalid)).2
      ((hs bad_step σ m _).mp (bad_step_fails σ (fun _ => .invalid)).1)
  · intro h _ _ _ σ m
    exact absurd m (h σ)

/-- So whatever `sound_given_steps` concludes about the models of `G` is vacuous. -/
theorem sound_given_steps_vacuous {G : Ctx} {α : Type} (hs : StepsHold G α) :
    ∀ σ : Nat → Val α, ¬ Models G σ := stepsHold_iff.mp hs

end M2.SectionB.QDefect

#print axioms M2.SectionB.QDefect.em0_true
#print axioms M2.SectionB.QDefect.bad_step
#print axioms M2.SectionB.QDefect.bad_step_fails
#print axioms M2.SectionB.QDefect.stepsHold_iff
#print axioms M2.SectionB.QDefect.sound_given_steps_vacuous
