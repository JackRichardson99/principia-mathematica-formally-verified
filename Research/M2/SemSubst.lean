import Research.M2.PredSubst
import Research.M2.Soundness

/-
CL-154 · The semantic counterpart of substitution. Experimental status:
AI-drafted, pending review by Codex.

For the interpretation `Soundness.evalF`:

* `eval_subst`: evaluating the substituted formula in (σ', ρ) is evaluating the
  original formula with each name y read as the value of its image, σ y :=
  the value of τ y in (σ', ρ). Quantifiers need no extra condition, because the
  images contain no bound index.
* `models_subst`: if τ is admissible from G to G' and σ' is a model of G', the
  induced assignment is a model of G (the images have the right types).
* `valid_subst`: so a formula true in every model of G (over a domain α) has
  every admissible substitution instance true in every model of G'.
* Non-vacuity: `Examples.model_exists` gives a model of the example target
  context, and `Examples.instance_true` evaluates a substituted instance.

No soundness theorem is stated or used here, so nothing here says that
`Trace` derivations are true; `Trace` is not sound for `evalF` (#143).
-/
namespace M2.SectionB.SemSubst
open M2 M2.SectionB M2.TwoBinder M2.Soundness T F Q PredSubst
variable {α : Type}

theorem elem_individuals {t : T} (h : Elem t) : Individuals t := by
  induction t with
  | free => trivial
  | bound => trivial
  | app f a ih jh => exact ⟨ih h.1, jh h.2⟩
  | all => exact h.elim

/-- The assignment induced by τ in (σ', ρ). -/
noncomputable def induced (σ' ρ : Nat → Val α) (τ : Nat → T) : Nat → Val α :=
  fun y => evaluate σ' ρ (τ y)

/-- **Evaluation under substitution.** -/
theorem eval_subst (σ' ρ : Nat → Val α) (τ : Nat → T) (u : F) :
    evalF σ' (applyF (sb τ) u) ρ ↔ evalF (induced σ' ρ τ) u ρ :=
  applyF_iff u ⟨fun _ => .same _, fun _ => .same _⟩

/-- **Models.** An admissible substitution induces a model of the source context. -/
theorem models_subst {G G' : Ctx} {τ : Nat → T} (Ad : Admissible G G' τ)
    {σ' : Nat → Val α} (g : Models G' σ') (ρ : Nat → Val α) :
    Models G (induced σ' ρ τ) := fun i a e =>
  (eval_safe (Ad.typed i a e) (elem_individuals (Ad.elem i)) g (fun _ _ h => by cases h)).1

/-- **Validity.** Truth in every model of G gives truth of the substituted
    formula in every model of G'. -/
theorem valid_subst {G G' : Ctx} {τ : Nat → T} (Ad : Admissible G G' τ) {u : F}
    (valid : ∀ σ : Nat → Val α, Models G σ → ∀ ρ, evalF σ u ρ) :
    ∀ σ' : Nat → Val α, Models G' σ' → ∀ ρ, evalF σ' (applyF (sb τ) u) ρ := fun σ' g ρ =>
  (eval_subst σ' ρ τ u).mpr (valid _ (models_subst Ad g ρ) ρ)

namespace Examples
open PredSubst.Examples

/-- A model of `ctxFX` (x an individual, f a predicate) over the domain Unit. -/
def m1 : Nat → Val Unit
  | 0 => .obj ()
  | 2 => .pred (fun _ => True)
  | _ => .invalid

theorem model_exists : Models ctxFX m1 := by
  intro i a e
  match i, e with
  | 0, e => cases e; exact .obj ()
  | 2, e => cases e; exact .pred _

/-- In that model the substituted instance f x of p is true, read through the
    induced assignment. -/
theorem instance_true (ρ : Nat → Val Unit) :
    evalF m1 (applyF (sb σ1) (.atom (free 1))) ρ := by
  rw [eval_subst]
  show accepts (evaluate (induced m1 ρ σ1) ρ (free 1))
  show accepts (evaluate m1 ρ (app (free 2) (free 0)))
  simp [evaluate, accepts, m1, applyVal, onObj]

end Examples

end M2.SectionB.SemSubst

#print axioms M2.SectionB.SemSubst.eval_subst
#print axioms M2.SectionB.SemSubst.models_subst
#print axioms M2.SectionB.SemSubst.valid_subst
#print axioms M2.SectionB.SemSubst.Examples.model_exists
#print axioms M2.SectionB.SemSubst.Examples.instance_true
