/-
Duet, F-12 (DU-023). ∗13·192 and ∗14·242 need less than ∗13·101.
Self-contained: no import. Semantic: `P` is any family of functions of individuals (the predicative ones), and
x = y is ∗13·01 over `P`. It says what holds in every such structure, not what is derivable in the calculus.
-/
namespace Duet.Star13

variable {D : Type} (P : (D → Prop) → Prop)

/-- ∗13·01 over the family `P`. -/
def Eq1301 (x y : D) : Prop := ∀ f, P f → f x → f y

/-- ∗13·101 for every ψ. -/
def S101 : Prop := ∀ (ψ : D → Prop) x y, Eq1301 P x y → ψ x → ψ y

/-- x = y . y = x .⊃. ψx ⊃ ψy, for every ψ. -/
def SMutual : Prop := ∀ (ψ : D → Prop) x y, Eq1301 P x y → Eq1301 P y x → ψ x → ψ y

/-- ∗13·192 : (∃c) : x = b .≡ₓ. x = c : ψc : ≡ . ψb -/
def S192 : Prop := ∀ (ψ : D → Prop) b,
  (∃ c, (∀ x, Eq1301 P x b ↔ Eq1301 P x c) ∧ ψ c) ↔ ψ b

/-- ∗14·242 : φx .≡ₓ. x = b :⊃: ψb .≡. ψ(ιx)(φx), the description eliminated by ∗14·01. -/
def S242 : Prop := ∀ (φ ψ : D → Prop) b, (∀ x, φ x ↔ Eq1301 P x b) →
  (ψ b ↔ ∃ c, (∀ x, φ x ↔ Eq1301 P x c) ∧ ψ c)

theorem refl (x : D) : Eq1301 P x x := fun _ _ h => h

theorem trans {x y z : D} (h : Eq1301 P x y) (k : Eq1301 P y z) : Eq1301 P x z :=
  fun f hf hx => k f hf (h f hf hx)

theorem s192_iff : S192 P ↔ SMutual P := by
  constructor
  · intro h ψ x y hxy hyx hx
    exact (h ψ y).1 ⟨x, fun z => ⟨fun k => trans P k hyx, fun k => trans P k hxy⟩, hx⟩
  · intro h ψ b
    constructor
    · rintro ⟨c, hc, hψ⟩
      exact h ψ c b ((hc c).2 (refl P c)) ((hc b).1 (refl P b)) hψ
    · intro hb
      exact ⟨b, fun _ => Iff.rfl, hb⟩

theorem s242_iff : S242 P ↔ SMutual P := by
  constructor
  · intro h ψ x y hxy hyx hx
    exact (h (fun z => Eq1301 P z y) ψ y (fun _ => Iff.rfl)).2
      ⟨x, fun z => ⟨fun k => trans P k hyx, fun k => trans P k hxy⟩, hx⟩
  · intro h φ ψ b hb
    constructor
    · intro hψ
      exact ⟨b, hb, hψ⟩
    · rintro ⟨c, hc, hψ⟩
      exact h ψ c b ((hb c).1 ((hc c).2 (refl P c))) ((hc b).1 ((hb b).2 (refl P b))) hψ

theorem s101_mutual (h : S101 P) : SMutual P := fun ψ x y hxy _ hx => h ψ x y hxy hx

/-- One admitted function, true of `true` only. -/
def P0 (f : Bool → Prop) : Prop := f = fun b => b = true

theorem p0_id {x y : Bool} : Eq1301 P0 x y ↔ (x = true → y = true) := by
  constructor
  · intro h; exact h _ rfl
  · intro h f hf hx; subst hf; exact h hx

theorem mutual_p0 : SMutual P0 := by
  intro ψ x y hxy hyx hx
  have a := (p0_id).1 hxy
  have b := (p0_id).1 hyx
  cases x <;> cases y <;> simp_all

theorem not_s101_p0 : ¬ S101 P0 := by
  intro h
  have : (fun b : Bool => b = false) true :=
    h (fun b => b = false) false true ((p0_id).2 fun _ => rfl) rfl
  cases this

/-- Both hold in a structure in which ∗13·101 fails. -/
theorem weaker : S192 P0 ∧ S242 P0 ∧ ¬ S101 P0 :=
  ⟨(s192_iff P0).2 mutual_p0, (s242_iff P0).2 mutual_p0, not_s101_p0⟩

end Duet.Star13

#print axioms Duet.Star13.s192_iff
#print axioms Duet.Star13.s242_iff
#print axioms Duet.Star13.weaker
