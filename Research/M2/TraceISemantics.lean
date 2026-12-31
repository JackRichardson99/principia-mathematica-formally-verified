import Research.M2.TraceIStar9Subst
import Research.M2.SemSubst

/-
CL-170 · Semantic counterparts of the `TraceI` reconstruction and substitution.
Experimental status: AI-drafted, pending review by Codex.

* Recording does not change what is derived: a `TraceI` derivation is a
  `Trace` derivation and a `TraceW` derivation (`recording_erases`), so every
  semantic result about `Trace` applies to it unchanged, and none is gained.
* Semantic substitution: `SemSubst.valid_subst` carries validity over every
  model of a source context to validity of the substituted formula over every
  model of the target context. `pilot921_valid_of` applies it to the ∗9·21
  pilot; it is conditional on the validity of the source formula, which is
  not proved on this branch.
* Satisfiability witnesses: the source context of ∗9·21 and the pilot target
  context both have models (`m21_models`, `mGt_models`), so neither the
  hypothesis nor the conclusion of the transfer ranges over an empty class of
  models.

Not established here: a non-vacuous soundness theorem for `TraceI`. On this
branch `TraceSoundness.sound_given_steps` holds only under `StepsHold`, which
`QDefect.stepsHold_iff` shows is vacuous; the supported calculus `TraceS`
(`Recover137.soundS`) is non-vacuous, but rechecking the ∗9 copies in a
calculus that is both `TraceI` and `TraceS` fails at 50 context steps whose
formulas are schematic, where the supported-type condition cannot be computed
without hypotheses on their parts.
-/
namespace M2.SectionB.IndRecord.Semantics
open M2 M2.SectionB M2.TwoBinder M2.Soundness T F Q PredSubst SemSubst
open M2.SectionB.IndRecord.Subst9 M2.SectionB.IndRecord.Subst9.Pilot

theorem recording_erases {G : Ctx} {m : Method} {u : F} (d : TraceI G m u) :
    Trace G m u ∧ TraceW (RI G) (WI G) G m u :=
  ⟨d.toTrace, d.toTraceW⟩

/-- A model of ∗9·21's source context over Bool: x an object, f and g predicates. -/
def m21 : Nat → Val Bool
  | 0 => .obj true | 1 => .pred (fun a => a = true) | 2 => .pred (fun _ => True) | _ => .invalid

theorem m21_models : Models C21 m21 := by
  intro i a e
  match i, e with
  | 0, e => cases e; exact .obj _
  | 1, e => cases e; exact .pred _
  | 2, e => cases e; exact .pred _
  | 3, e => cases e
  | n+4, e => cases e

/-- A model of the pilot context over Bool: x, b and c objects, R equality,
    S true of `true`, q true. -/
def mGt : Nat → Val Bool
  | 0 => .obj true | 2 => .obj false | 5 => .rel (fun a b => a = b) | 6 => .obj true
  | 7 => .pred (fun a => a = true) | 8 => .truth True | _ => .invalid

theorem mGt_models : Models Gt mGt := by
  intro i a e
  match i, e with
  | 0, e => cases e; exact .obj _
  | 2, e => cases e; exact .obj _
  | 5, e => cases e; exact .rel _
  | 6, e => cases e; exact .obj _
  | 7, e => cases e; exact .pred _
  | 8, e => cases e; exact .truth _
  | 1, e => cases e
  | 3, e => cases e
  | 4, e => cases e
  | n+9, e => cases e

/-- **Transfer.** If the ∗9·21 goal is true in every model of its source
    context, the substituted instance (x)(R(c, x) ⊃ S x) ⊃ ((x)R(c, x) ⊃ (x)S x)
    is true in every model of the pilot context. -/
theorem pilot921_valid_of {α : Type}
    (valid : ∀ σ : Nat → Val α, Models C21 σ → ∀ ρ, evalF σ (Scope921.target 0 1) ρ) :
    ∀ σ' : Nat → Val α, Models Gt σ' → ∀ ρ, evalF σ' (applyF (sb σB) (Scope921.target 0 1)) ρ :=
  valid_subst admB valid

end M2.SectionB.IndRecord.Semantics

#print axioms M2.SectionB.IndRecord.Semantics.recording_erases
#print axioms M2.SectionB.IndRecord.Semantics.m21_models
#print axioms M2.SectionB.IndRecord.Semantics.mGt_models
#print axioms M2.SectionB.IndRecord.Semantics.pilot921_valid_of
