import Research.M2.Recover137
import Research.M2.SupportedSoundness
import Research.M2.StepsHoldDefect

/-
CL-131 · #147's semantic regression guards, moved onto the quantified chain.
Experimental, AI-drafted, pending review by Codex.

#147 (`RegressionGuards.lean`) guards against the soundness defect of #143
coming back unnoticed, but it imports the extended and generalized modules.
This file restates, from the quantified modules only, every guard of #147 whose
subject exists on this chain, and adds one for #145's supported calculus.
The guards of #147 about `XStepsHold`, `SupS`, the empty-domain and
function-type certificates and ∗1·2 have no subject here; they stay in #147.
If a change breaks a statement below, this file fails to compile and CI fails.
`scripts/semantic_regression.py` adds the checks Lean cannot make by itself.
-/
namespace M2.SectionB.QGuards
open T F Q Scope921 Obs Restricted
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

/-! ## 1. The known impossible hypothesis is still recognised as impossible -/

/-- #147's `guard_stepsHold_impossible`. -/
theorem guard_stepsHold_impossible {G : Ctx} {α : Type} :
    StepsHold G α ↔ ∀ σ : Nat → Val α, ¬ Models G σ := QDefect.stepsHold_iff

/-- In particular the hypothesis that #135 and #137 assumed is false. -/
theorem guard_ctxO_hypothesis_false (RA RB : Nat → Nat → Prop) : ¬ StepsHold ctxO Nat :=
  fun hs => guard_stepsHold_impossible.mp hs _ (σO_models RA RB)

/-! ## 2. Each live soundness theorem has a satisfiable hypothesis, applied once -/

/-- #147's `guard_sound_assert`: the hypothesis `ModelOf ctxO H σ` of
    `Soundness.sound` is met, with no hypotheses, over `Nat`. -/
theorem guard_sound_assert : ∃ σ : Nat → Val Nat, ModelOf ctxO (fun _ => False) σ :=
  ⟨σO (fun _ _ => True) (fun _ _ => True), σO_models _ _, fun _ h => h.elim⟩

/-- The supported calculus's soundness, applied to a real derivation in a real
    model. On the quantified chain this is #145's copy; in the integrated
    branch the copy is retired (CL-132) and this is #144's `SupS.soundS`. -/
theorem guard_recover_soundS_applied :
    ∃ σ : Nat → Val Nat, Models ctxO σ ∧ ∀ ρ, evalF σ (disj (.neg Z) Z) ρ := by
  have rZ : Ready ctxO Z := by unfold Ready; rd
  have d : SupS.TraceS ctxO .original (disj (.neg Z) Z) := SupS.TraceS.pm21 (by pl) rZ
  exact ⟨_, σO_models (fun _ _ => True) (fun _ _ => True),
    fun ρ => SupS.soundS (0 : Nat) d _ (σO_models _ _) ρ⟩

/-! ## 3. Known controls still hold -/

/-- #131's own control: the step hypothesis fails for the empty domain. -/
theorem guard_steps_can_fail : ¬ StepsHold G0 Empty := steps_can_fail

end M2.SectionB.QGuards

#print axioms M2.SectionB.QGuards.guard_stepsHold_impossible
#print axioms M2.SectionB.QGuards.guard_ctxO_hypothesis_false
#print axioms M2.SectionB.QGuards.guard_sound_assert
#print axioms M2.SectionB.QGuards.guard_recover_soundS_applied
#print axioms M2.SectionB.QGuards.guard_steps_can_fail
