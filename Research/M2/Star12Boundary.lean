import Research.M2.TermSpec

/-
CC-002 · What ∗12·1, the first numbered proposition with a bound function,
becomes in M2. Experimental, AI-drafted, pending review by Codex.

M2 has simple types and no orders, so it cannot say that f in f!x is
predicative. This file is about the simply typed shadow (∃f).(x).(φx ≡ fx)
only; it is *not* a formalization of the axiom of reducibility.

* φ a predicate name: derivable in `XTrace`, with φ itself as the witness, so
  the shadow has none of the content of ∗12·1.
* φ compound, φx = ∼Px: true in every typed model, and not derivable in
  `Trace`, `XTrace` or `GTrace`. This is where a decision is first needed.
-/
namespace M2.SectionB.Star12
open T F Q Scope921 XScope GenX GenC GenP SupS G911X RouteA Obs S911 Star10 S10 Typed Quant TermSpec
open M2.TwoBinder

variable {G : Ctx}
abbrev pT : Ty := .arr .ind .prop

/-- The body: (x).(φx ≡ f x), with f bound at index 0 outside x. -/
abbrev redBody (u : F) : F := every (u ⇔ .atom (app (bound 1) (bound 0)))
abbrev shadow (u : F) : F := .bind exist pT (redBody u)

abbrev Pn (n : Nat) : F := .atom (app (free n) (bound 0))

theorem Pn_body {n : Nat} (hn : G n = some pT) : Body G (Pn n) :=
  ⟨⟨.ap (.var hn) (.idx rfl), ⟨trivial, Nat.zero_lt_one⟩⟩, ⟨⟨trivial, trivial⟩, trivial, trivial⟩⟩

/-- **At a predicate name the shadow is a theorem**, by ∗9·1 at f := φ. -/
theorem shadow_name (sup : Supply G) {n : Nat} (hn : G n = some pT) : XTrace G (shadow (Pn n)) := by
  have hb := Pn_body hn
  obtain ⟨z, hz, fz⟩ := sup (Pn n)
  have ou : GenX.Uses 0 (Pn n) := .inr rfl
  have l1 : XTrace G (every (Pn n ⇔ Pn n)) :=
    kitX.all hz (u := Pn n ⇔ Pn n) (by intro o; rcases o with (o | o) | (o | o) <;> exact fz o) (by uses)
      (kitX.iff_refl sup (hb.at' hz))
  have z0 : 0 < 1 + 1 := by decide
  have z1 : 1 < 1 + 1 := by decide
  have hB : BodyAt G pT (redBody (Pn n)) :=
    ⟨⟨⟨.ap (.var hn) (.idx rfl), .ap (.idx rfl) (.idx rfl)⟩, ⟨.ap (.idx rfl) (.idx rfl), .ap (.var hn) (.idx rfl)⟩⟩,
      ⟨⟨⟨trivial, z0⟩, ⟨z1, z0⟩⟩, ⟨⟨z1, z0⟩, ⟨trivial, z0⟩⟩⟩⟩
  exact .detach l1 (.base (.pm91 hn hB))

/-! ## A compound φ -/

/-- The function quantifier sees only the constant-true predicate. -/
def RC : Part Bool
  | .arr .ind .prop, v => ∀ b : Bool, (v : Bool → Prop) b
  | _, _ => True

theorem RC_nonempty : Nonempty' RC
  | .ind => ⟨true, trivial⟩
  | .prop => ⟨True, trivial⟩
  | .arr .ind .prop => ⟨fun _ => True, fun _ => trivial⟩
  | .arr .ind .ind => ⟨dom_default true _, trivial⟩
  | .arr .ind (.arr a b) => ⟨dom_default true (.arr .ind (.arr a b)), trivial⟩
  | .arr .prop b => ⟨dom_default true (.arr .prop b), trivial⟩
  | .arr (.arr a c) b => ⟨dom_default true (.arr (.arr a c) b), trivial⟩

def ctxC : Ctx := fun n => if n = 1 then some pT else some .ind
def σC : Nat → TV Bool := fun n =>
  if n = 1 then some ⟨pT, (fun _ => True : Dom Bool pT)⟩ else some ⟨.ind, (true : Dom Bool .ind)⟩

theorem σC_models : RModels RC ctxC σC := by
  intro i a h
  by_cases h1 : i = 1
  · subst h1; cases h; exact ⟨fun _ => True, fun _ => trivial, rfl⟩
  · have : a = .ind := by simp [ctxC, h1] at h; exact h.symm
    subst this; exact ⟨true, trivial, by simp [σC, h1]⟩

/-- **At φx = ∼Px the shadow is not derivable.** -/
theorem shadow_compound_not_derivable : ¬ GTrace ctxC (shadow (.neg (Pn 1))) := fun d => by
  obtain ⟨f, hf, h⟩ := r_gtrace RC_nonempty d _ σC_models (fun _ => none)
  have k := h true trivial
  have e : ¬ (¬ (¬ ¬ True ∨ (f : Bool → Prop) true) ∨ ¬ (¬ (f : Bool → Prop) true ∨ ¬ True)) := k
  exact e (.inr fun o => o.elim (fun n => n (hf true)) (fun n => n trivial))

/-- It is true in every typed model: comprehension holds of the full domains. -/
theorem shadow_compound_valid {α : Type} (σ : Nat → TV α) (m : TModels ctxC σ) (ρ : Nat → TV α) :
    tF σ (shadow (.neg (Pn 1))) ρ := by
  obtain ⟨P, hP⟩ := m 1 pT rfl
  refine ⟨fun x => ¬ (P : α → Prop) x, fun x => ?_⟩
  have a : ∀ ρ' : Nat → TV α, ρ' 0 = some ⟨.ind, x⟩ → (tF σ (Pn 1) ρ' ↔ (P : α → Prop) x) := by
    intro ρ' h
    show taccepts (tapp (σ 1) (ρ' 0)) ↔ _
    rw [hP, h]; exact Iff.rfl
  show ¬ (¬ (¬ ¬ tF σ (Pn 1) _ ∨ ¬ (P : α → Prop) x) ∨ ¬ (¬ ¬ (P : α → Prop) x ∨ ¬ tF σ (Pn 1) _))
  rw [a _ rfl]
  rcases Classical.em ((P : α → Prop) x) with h | h <;> simp [h]

end M2.SectionB.Star12

#print axioms M2.SectionB.Star12.Pn_body
#print axioms M2.SectionB.Star12.shadow_name
#print axioms M2.SectionB.Star12.RC_nonempty
#print axioms M2.SectionB.Star12.σC_models
#print axioms M2.SectionB.Star12.shadow_compound_not_derivable
#print axioms M2.SectionB.Star12.shadow_compound_valid
