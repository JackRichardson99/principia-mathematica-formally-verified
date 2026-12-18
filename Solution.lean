module
public import Calculus

public section

/-- Detachment by cases on the material implication. -/
theorem Principia.detach (p q : Prop) (h : (¬ p) ∨ q) (hp : p) : q := by
  cases h with
  | inl hn => exact (hn hp).elim
  | inr hq => exact hq

#print axioms Principia.detach

namespace Principia
open Formula

/-- The instance convention on p. 102 is admissible by induction.
No extra axiom or object-language substitution rule is assumed. -/
theorem instantiate (σ : Nat → Formula) {a : Formula} (d : Derives a) :
    Derives (substF σ a) := by
  induction d with
  | taut p => exact Derives.taut (substF σ p)
  | add p q => exact Derives.add (substF σ p) (substF σ q)
  | sum p q r => exact Derives.sum (substF σ p) (substF σ q) (substF σ r)
  | mp _ _ ih₁ ih₂ => exact Derives.mp ih₁ ih₂

/-- ∗2·05, p. 104. Sum with ¬p in the first position, then ∗1·01. -/
theorem PM_2_05 (p q r : Formula) :
    Derives (imp (imp q r) (imp (imp p q) (imp p r))) := by
  exact Derives.sum (neg p) q r

/-- ∗2·07, p. 105. Add with p in place of q. -/
theorem PM_2_07 (p : Formula) : Derives (imp p (disj p p)) := by
  exact Derives.add p p

/-- ∗2·08, p. 105. The printed proof numbers only the first four lines. -/
theorem PM_2_08 (p : Formula) : Derives (imp p p) := by
  let a := disj p p
  let σ : Nat → Formula := fun i => if i = 1 then a else p
  have l1 : Derives (imp (imp a p) (imp (imp p a) (imp p p))) :=
    instantiate σ (PM_2_05 (var 0) (var 1) (var 2))
  have l2 : Derives (imp a p) := Derives.taut p
  have l3 : Derives (imp (imp p a) (imp p p)) := Derives.mp l1 l2
  have l4 : Derives (imp p a) := PM_2_07 p
  exact Derives.mp l3 l4

-- A wrong instance of syllogism and a mismatched antecedent must fail.
example (p : Formula) : Derives (imp p p) := by
  let a := disj p p
  fail_if_success
    have bad : Derives (imp (imp a p) (imp (imp p a) (imp p p))) :=
      instantiate (fun _ => p) (PM_2_05 (var 0) (var 1) (var 2))
  fail_if_success
    have bad : Derives p := Derives.mp (Derives.taut p) (Derives.taut p)
  exact PM_2_08 p

/-- Classical material implication. Only the reverse direction uses cases on p. -/
theorem bridge (v : Nat → Prop) (p q : Formula) :
    holds v (imp p q) ↔ (holds v p → holds v q) := by
  change (¬ holds v p ∨ holds v q) ↔ _
  constructor
  · exact detach _ _
  · intro h
    exact (Classical.em (holds v p)).elim (fun hp => Or.inr (h hp)) Or.inl

/-- Soundness of exactly the fragment in Calculus, under classical interpretation. -/
theorem sound (v : Nat → Prop) {a : Formula} (d : Derives a) : holds v a := by
  induction d with
  | taut p =>
    apply (bridge v _ _).mpr
    intro h
    exact Or.elim h id id
  | add p q =>
    apply (bridge v _ _).mpr
    intro h
    exact Or.inr h
  | sum p q r =>
    apply (bridge v _ _).mpr
    intro h
    apply (bridge v _ _).mpr
    intro g
    exact Or.elim g Or.inl (fun hq => Or.inr ((bridge v q r).mp h hq))
  | mp _ _ ih₁ ih₂ => exact (bridge v _ _).mp ih₁ ih₂

theorem identityInterpretation (v : Nat → Prop) (p : Formula) :
    holds v p → holds v p :=
  (bridge v p p).mp (sound v (PM_2_08 p))

#print axioms instantiate
#print axioms PM_2_05
#print axioms PM_2_07
#print axioms PM_2_08
#print axioms bridge
#print axioms sound
#print axioms identityInterpretation
end Principia
