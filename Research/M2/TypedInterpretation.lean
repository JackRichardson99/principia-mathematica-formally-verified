import Research.M2.Generalized911Soundness

/-
CL-095 · Route A (a complete typed interpretation): what is proved and what
is not. Experimental, AI-drafted, pending review by Codex.

Proved here:
* the unsoundness of `Trace` is not an accident of the domain: it holds over
  every inhabited individual domain (`trace_unsound_every_domain`);
* a type has a value under the existing `Realizes` exactly when it is one of
  the six supported types (`witnessed_iff_sup`), so `ind → ind` and every other
  type outside the six are empty for every domain;
* so no choice of model or domain repairs the defect: a repair must change the
  value space itself;
* in a typed value space `Dom α`, every type has a value once there is one
  individual (`dom_default`), and the definitional step that breaks `Trace`
  holds at every type (`typed_d05`, `typed_bad_step`).
Not built: the typed evaluation of terms and formulas, and a soundness proof
of full `Trace` for it. See `TYPED-INTERPRETATION.md`.
-/
namespace M2.SectionB.RouteA
open T F Q Scope921 XScope GenX SupS Obs
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

variable {α : Type}

/-! ## 1. The existing value space cannot be repaired by choosing a model -/

/-- A model of `ctxO` over any inhabited domain. -/
def σA (x : α) : Nat → Val α :=
  fun n => if n = 1 then .rel (fun _ _ => True) else if n = 2 then .rel (fun _ _ => True) else .obj x

theorem σA_models (x : α) : Models ctxO (σA x) := by
  intro i a e
  by_cases h1 : i = 1
  · subst h1; cases e; exact .rel _
  · by_cases h2 : i = 2
    · subst h2; cases e; exact .rel _
    · have : a = .ind := by simp [ctxO, h1, h2] at e; exact e.symm
      subst this; simp [σA, h1, h2]; exact .obj x

theorem badF_false_any (x : α) : ¬ evalF (σA x) badF (fun _ => .obj x) := by
  intro h
  rcases h with h | ⟨_, _, w, hw, _⟩
  · exact h (Or.inr (Or.symm (Classical.em _)))
  · exact no_function α ⟨w, hw⟩

/-- `Trace` derives a formula that is false in a model of `ctxO`, over every
    inhabited domain of individuals. -/
theorem trace_unsound_every_domain (x : α) : ∃ u, Trace ctxO .original u ∧
    ∃ σ : Nat → Val α, Models ctxO σ ∧ ∃ ρ, ¬ evalF σ u ρ :=
  ⟨badF, trace_derives_badF, σA x, σA_models x, _, badF_false_any x⟩

/-- Exactly the six supported types have values under `Realizes`. -/
theorem witnessed_iff_sup (x : α) (k : Ty) : Witnessed (α := α) k ↔ supTy k = true := by
  constructor
  · rintro ⟨v, hv⟩
    cases hv <;> rfl
  · exact witnessed_sup x

theorem not_all_witnessed : ¬ ∀ k, Witnessed (α := α) k := fun h =>
  no_function α (h (.arr .ind .ind))

/-! ## 2. A typed value space -/

/-- Genuinely typed values: functions are functions. -/
def Dom (α : Type) : Ty → Type
  | .ind => α
  | .prop => Prop
  | .arr a b => Dom α a → Dom α b

/-- Every type has a value once there is one individual. -/
def dom_default (x : α) : (k : Ty) → Dom α k
  | .ind => x
  | .prop => True
  | .arr _ b => fun _ => dom_default x b

theorem dom_nonempty (x : α) (k : Ty) : Nonempty (Dom α k) := ⟨dom_default x k⟩

/-- ∗9·05 read in the typed space, at any type `k`. -/
theorem typed_d05 (x : α) (k : Ty) (P : Dom α k → Prop) (q : Prop) :
    ((∃ v, P v) ∨ q) ↔ ∃ v, P v ∨ q := by
  constructor
  · rintro (⟨v, hv⟩ | hq)
    · exact ⟨v, .inl hv⟩
    · exact ⟨dom_default x k, .inr hq⟩
  · rintro ⟨v, hv | hq⟩
    · exact .inl ⟨v, hv⟩
    · exact .inr hq

/-- ∗9·06 read in the typed space, at any type `k`. -/
theorem typed_d06 (x : α) (k : Ty) (P : Dom α k → Prop) (q : Prop) :
    (q ∨ ∃ v, P v) ↔ ∃ v, q ∨ P v := by
  rw [Or.comm (a := q), typed_d05 x k P q]
  exact exists_congr fun _ => Or.comm

/-- The step behind `trace_unsound`, read in the typed space at `ind → ind`:
    `(∃f).A(a, b) ∨ (¬A(a, b) ∨ A(a, b))` and `(∃f).(A(a, b) ∨ (¬A(a, b) ∨ A(a, b)))`
    agree, for every relation `R`. In the existing space they do not. -/
theorem typed_bad_step (x : α) (R : α → α → Prop) (a b : α) :
    ((∃ _ : Dom α (.arr .ind .ind), R a b) ∨ (¬ R a b ∨ R a b)) ↔
      ∃ _ : Dom α (.arr .ind .ind), R a b ∨ (¬ R a b ∨ R a b) :=
  typed_d05 x (.arr .ind .ind) (fun _ => R a b) _

theorem existing_bad_step_fails :
    ¬ ((∃ v : Val α, Realizes (.arr .ind .ind) v ∧ True) ∨ True ↔
      ∃ v : Val α, Realizes (.arr .ind .ind) v ∧ (True ∨ True)) := fun h =>
  (h.mp (.inr True.intro)).elim fun _ ⟨hv, _⟩ => no_function α ⟨_, hv⟩

end M2.SectionB.RouteA

#print axioms M2.SectionB.RouteA.σA_models
#print axioms M2.SectionB.RouteA.badF_false_any
#print axioms M2.SectionB.RouteA.trace_unsound_every_domain
#print axioms M2.SectionB.RouteA.witnessed_iff_sup
#print axioms M2.SectionB.RouteA.not_all_witnessed
#print axioms M2.SectionB.RouteA.dom_default
#print axioms M2.SectionB.RouteA.dom_nonempty
#print axioms M2.SectionB.RouteA.typed_d05
#print axioms M2.SectionB.RouteA.typed_d06
#print axioms M2.SectionB.RouteA.typed_bad_step
#print axioms M2.SectionB.RouteA.existing_bad_step_fails
