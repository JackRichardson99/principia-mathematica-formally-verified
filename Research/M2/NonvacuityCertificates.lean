import Research.M2.SupportedSoundness

/-
CL-084 · Non-vacuity certificates, collected. Each repaired soundness theorem
is shown to have satisfiable hypotheses, and the original defect is shown to
be detected. Experimental, AI-drafted, pending review.
-/
namespace M2.SectionB.Cert
open T F Q Scope921 XScope Obs SupS
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

/-- The hypotheses of `soundS` and `xsoundS` (an inhabitant and a model of the
    context) are met at `ctxO` over a singleton, a two-element and an infinite
    domain, so their conclusions are not vacuous. -/
theorem soundS_nonvacuous :
    (∃ σ : Nat → Val Unit, Models ctxO σ) ∧ (∃ σ : Nat → Val Bool, Models ctxO σ) ∧
    (∃ σ : Nat → Val Nat, Models ctxO σ) := ctxO_models

/-- A non-trivial conclusion: ∗9·21 at the #135 bodies, with nested
    quantifiers, holds in the singleton model. -/
theorem mono_in_singleton : evalF σ1 Obs.mono (fun _ => .obj ()) :=
  pm921_example_true () σ1 σ1_models _

/-- Negative control 1: the global hypothesis of #131 is refuted at `ctxO`. -/
theorem control_global_hypothesis : ¬ StepsHold ctxO Nat := ISound.stepsHold_ctxO_false

/-- Negative control 2: the unsound derivation exists in `Trace`, its step is
    flagged unsupported, and soundness excludes it from `TraceS`. -/
theorem control_unsound_derivation :
    Trace ctxO .original badF ∧
    exS (impliesF (instantiateF (free 3) bU) (ex bU)) = false ∧
    ¬ TraceS ctxO .original badF :=
  ⟨trace_derives_badF, bad_source_unsupported, badF_not_supported⟩

/-- Negative control 3: over the empty domain ∗9·05 fails (#136), while
    universal extraction does not. -/
theorem control_empty_domain (σ : Nat → Val Empty) (hσ : σ 0 = .truth True) (p : F) :
    ¬ (evalF σ (disj (.bind exist .ind p) (.atom (free 0))) (fun _ => .invalid) ↔
      evalF σ (.bind exist .ind (disj p (shift (.atom (free 0))))) (fun _ => .invalid)) :=
  fun h => (ext05_empty σ hσ p).2 (h.mp (ext05_empty σ hσ p).1)

/-- Function types: `ind → ind` has no value, the supported arrow types do. -/
theorem control_function_types :
    ¬ Witnessed (α := Nat) (.arr .ind .ind) ∧ Witnessed (α := Nat) (.arr .ind .prop) ∧
    Witnessed (α := Nat) rel2 :=
  ⟨no_function Nat, witnessed_sup (0 : Nat) rfl, witnessed_sup (0 : Nat) rfl⟩

end M2.SectionB.Cert

#print axioms M2.SectionB.Cert.soundS_nonvacuous
#print axioms M2.SectionB.Cert.mono_in_singleton
#print axioms M2.SectionB.Cert.control_global_hypothesis
#print axioms M2.SectionB.Cert.control_unsound_derivation
#print axioms M2.SectionB.Cert.control_empty_domain
#print axioms M2.SectionB.Cert.control_function_types
