import Research.M2.TypedModels

/-
CL-120 · Gaps in the typed semantics of #151, and what closes some of them.
Experimental, AI-drafted, pending review by Codex.

1. `typed_models_exist` gave a typed model for the one context `ctxO`.
   `tmodels_exist` gives one for every context, so the hypothesis of
   `tsound`, `txsound` and `tgsound` is satisfiable in every context.
2. `typed_nontrivial` shows the conclusion is not trivially true: in a typed
   model of `ctxO` a well-typed atom is false. Together with (1) these are the
   non-vacuity certificates for the three typed soundness theorems.
3. Recorded, not closed: soundness without an individual (`x : α`), term-level
   quantifiers over types other than individuals, and models other than the
   full function spaces. See TYPED-SEMANTICS-GAPS.md.
-/
namespace M2.SectionB.Typed
open T F Q Scope921 XScope GenX SupS G911X RouteA Obs
open M2.TwoBinder

variable {α : Type}

/-- A typed model exists for every context, given one individual. -/
theorem tmodels_exist (x : α) (G : Ctx) : ∃ σ : Nat → TV α, TModels G σ := by
  refine ⟨fun i => match G i with
    | some a => some ⟨a, Classical.choice (dom_nonempty x a)⟩
    | none => none, ?_⟩
  intro i a e
  refine ⟨Classical.choice (dom_nonempty x a), ?_⟩
  simp only [e]

/-- The hypothesis of `tsound` holds in every context. -/
theorem tsound_hypothesis_satisfiable (x : α) (G : Ctx) :
    ∃ σ : Nat → TV α, TModels G σ ∧ ∀ ρ : Nat → TV α, ∀ u : F,
      (∃ m, Trace G m u) → tF σ u ρ := by
  obtain ⟨σ, m⟩ := tmodels_exist x G
  exact ⟨σ, m, fun ρ u ⟨_, d⟩ => tsound x d σ m ρ⟩

/-- The typed conclusion is not trivially true: in a typed model of `ctxO`
    the well-typed atom A(3, 4) is false. -/
theorem typed_nontrivial :
    ∃ σ : Nat → TV Nat, TModels ctxO σ ∧ ∀ ρ, ¬ tF σ (Af 3 4) ρ := by
  refine ⟨σN (fun _ _ => False) (fun _ _ => False), σN_models _ _, fun ρ h => ?_⟩
  exact h

end M2.SectionB.Typed

#print axioms M2.SectionB.Typed.tmodels_exist
#print axioms M2.SectionB.Typed.tsound_hypothesis_satisfiable
#print axioms M2.SectionB.Typed.typed_nontrivial
