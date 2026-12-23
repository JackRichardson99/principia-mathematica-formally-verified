import Research.M2.NonvacuityCertificates
import Research.M2.Star911

/-
CL-088 · Permanent semantic regression guards. Each guard restates, with its
exact type, a fact that protects against the soundness defect of #143 coming
back unnoticed. If a later change to the semantics, the calculi or a
certificate breaks one of these statements, this file fails to compile and CI
fails. `scripts/semantic_regression.py` adds the checks that Lean cannot make
by itself. Experimental, AI-drafted, pending review.
-/
namespace M2.SectionB.Guards
open T F Q Scope921 XScope Obs SupS
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

/-! ## 1. The known impossible hypotheses are still recognised as impossible -/

theorem guard_stepsHold_impossible {G : Ctx} {α : Type} :
    StepsHold G α ↔ ∀ σ : Nat → Val α, ¬ Models G σ := Defect.stepsHold_iff

theorem guard_xstepsHold_impossible {G : Ctx} {α : Type} :
    XStepsHold G α ↔ ∀ σ : Nat → Val α, ¬ Models G σ := Defect.xstepsHold_iff

/-! ## 2. Each live soundness theorem has a satisfiable hypothesis, applied once -/

/-- `Soundness.sound`: its hypothesis `ModelOf G H σ` is met with no hypotheses. -/
theorem guard_sound_assert : ∃ σ : Nat → Val Unit, ModelOf ctxO (fun _ => False) σ :=
  ⟨σ1, σ1_models, fun _ h => h.elim⟩

/-- `SupS.soundS`, applied to a real derivation in a real model. -/
theorem guard_soundS_applied : ∃ σ : Nat → Val Unit, Models ctxO σ ∧ ∀ ρ, evalF σ PX ρ :=
  ⟨σ1, σ1_models, fun ρ => soundS () PX_tracedS σ1 σ1_models ρ⟩

/-- `SupS.xsoundS`, applied to the ∗9·21 derivation in a real model. -/
theorem guard_xsoundS_applied : ∃ σ : Nat → Val Bool, Models ctxO σ ∧ ∀ ρ, evalF σ Obs.mono ρ :=
  ⟨σ2, σ2_models, fun ρ => xsoundS true pm921_exampleS σ2 σ2_models ρ⟩

/-- The shared context has models over one, two and infinitely many individuals. -/
theorem guard_models : (∃ σ : Nat → Val Unit, Models ctxO σ) ∧ (∃ σ : Nat → Val Bool, Models ctxO σ) ∧
    (∃ σ : Nat → Val Nat, Models ctxO σ) := ctxO_models

/-! ## 3. Known counterexamples and controls still hold -/

/-- The full `Trace` is unsound under `evalF`. A change that "fixes" this must
    be reviewed, since it changes the semantics. -/
theorem guard_trace_unsound : ∃ u, Trace ctxO .original u ∧
    ∃ σ : Nat → Val Nat, Models ctxO σ ∧ ∃ ρ, ¬ evalF σ u ρ := trace_unsound

theorem guard_unsound_excluded : Trace ctxO .original badF ∧ ¬ TraceS ctxO .original badF :=
  ⟨Cert.control_unsound_derivation.1, Cert.control_unsound_derivation.2.2⟩

/-- Empty domains: ∗9·05-type rearrangement fails there. -/
theorem guard_empty_domain (σ : Nat → Val Empty) (hσ : σ 0 = .truth True) (p : F) :
    ¬ (evalF σ (disj (.bind exist .ind p) (.atom (free 0))) (fun _ => .invalid) ↔
      evalF σ (.bind exist .ind (disj p (shift (.atom (free 0))))) (fun _ => .invalid)) :=
  Cert.control_empty_domain σ hσ p

/-- Function types: `ind → ind` has no witness, so its existentials stay unsupported. -/
theorem guard_function_types :
    ¬ Witnessed (α := Nat) (.arr .ind .ind) ∧ Witnessed (α := Nat) (.arr .ind .prop) ∧
    Witnessed (α := Nat) rel2 := Cert.control_function_types

/-- ∗1·2 is independent of ∗1·3–∗1·6 and ∗1·11 (CL-087). -/
theorem guard_taut_independent :
    ¬ Principia.NoTaut.DerivesC (Principia.imp (.disj (.var 0) (.var 0)) (.var 0)) :=
  Principia.NoTaut.M3.taut_independent

end M2.SectionB.Guards

#print axioms M2.SectionB.Guards.guard_stepsHold_impossible
#print axioms M2.SectionB.Guards.guard_xstepsHold_impossible
#print axioms M2.SectionB.Guards.guard_sound_assert
#print axioms M2.SectionB.Guards.guard_soundS_applied
#print axioms M2.SectionB.Guards.guard_xsoundS_applied
#print axioms M2.SectionB.Guards.guard_models
#print axioms M2.SectionB.Guards.guard_trace_unsound
#print axioms M2.SectionB.Guards.guard_unsound_excluded
#print axioms M2.SectionB.Guards.guard_empty_domain
#print axioms M2.SectionB.Guards.guard_function_types
#print axioms M2.SectionB.Guards.guard_taut_independent
