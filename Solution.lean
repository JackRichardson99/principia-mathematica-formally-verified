module

@[expose] public section
namespace Principia

/-- Elementary expressions with numbered schematic variables, Vol. I pp. 95–101. -/
inductive Formula where
  | var : Nat → Formula
  | neg : Formula → Formula
  | disj : Formula → Formula → Formula

open Formula

/-- ∗1·01, p. 98. Implication is an abbreviation. -/
def imp (p q : Formula) : Formula := disj (neg p) q

/-- Simultaneous replacement, p. 102. Do not substitute into replacements. -/
def substF (σ : Nat → Formula) : Formula → Formula
  | var i => σ i
  | neg p => neg (substF σ p)
  | disj p q => disj (substF σ p) (substF σ q)

/-- Elementary fragment with the five primitive proposition schemata. Each expression is a schema over
one common environment. In mp, both occurrences of p must coincide. -/
inductive Derives : Formula → Prop where
  | taut (p) : Derives (imp (disj p p) p) -- ∗1·2, p. 100
  | add (p q) : Derives (imp q (disj p q)) -- ∗1·3, p. 100
  | perm (p q) : Derives (imp (disj p q) (disj q p)) -- ∗1·4, p. 100
  | assoc (p q r) : Derives (imp (disj p (disj q r)) (disj q (disj p r))) -- ∗1·5, p. 101
  | sum (p q r) : Derives (imp (imp q r) (imp (disj p q) (disj p r))) -- ∗1·6, p. 101
  | mp {p q} : Derives (imp p q) → Derives p → Derives q -- ∗1·11, pp. 99–100

/-- A semantic interpretation for comparison only. -/
def holds (v : Nat → Prop) : Formula → Prop
  | var i => v i
  | neg p => ¬ holds v p
  | disj p q => holds v p ∨ holds v q

end Principia

/-- Detachment by cases on the material implication. -/
theorem Principia.detach (p q : Prop) (h : (¬ p) ∨ q) (hp : p) : q := by
  cases h with
  | inl hn => exact (hn hp).elim
  | inr hq => exact hq

#print axioms Principia.detach

open Principia
open Principia.Formula

/-- The instance convention on p. 102 is admissible by induction.
No extra axiom or object-language substitution rule is assumed. -/
theorem Principia.instantiate (σ : Nat → Formula) {a : Formula} (d : Derives a) :
    Derives (substF σ a) := by
  induction d with
  | taut p => exact Derives.taut (substF σ p)
  | add p q => exact Derives.add (substF σ p) (substF σ q)
  | perm p q => exact Derives.perm (substF σ p) (substF σ q)
  | assoc p q r => exact Derives.assoc (substF σ p) (substF σ q) (substF σ r)
  | sum p q r => exact Derives.sum (substF σ p) (substF σ q) (substF σ r)
  | mp _ _ ih₁ ih₂ => exact Derives.mp ih₁ ih₂

/-- ∗2·05, p. 104. Sum with ¬p in the first position, then ∗1·01. -/
theorem Principia.PM_2_05 (p q r : Formula) :
    Derives (imp (imp q r) (imp (imp p q) (imp p r))) := by
  exact Derives.sum (neg p) q r

/-- ∗2·07, p. 105. Add with p in place of q. -/
theorem Principia.PM_2_07 (p : Formula) : Derives (imp p (disj p p)) := by
  exact Derives.add p p

/-- ∗2·08, p. 105. The printed proof numbers only the first four lines. -/
theorem Principia.PM_2_08 (p : Formula) : Derives (imp p p) := by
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
theorem Principia.bridge (v : Nat → Prop) (p q : Formula) :
    holds v (imp p q) ↔ (holds v p → holds v q) := by
  change (¬ holds v p ∨ holds v q) ↔ _
  constructor
  · exact detach _ _
  · intro h
    exact (Classical.em (holds v p)).elim (fun hp => Or.inr (h hp)) Or.inl

/-- Soundness of exactly the fragment in Calculus, under classical interpretation. -/
theorem Principia.sound (v : Nat → Prop) {a : Formula} (d : Derives a) : holds v a := by
  induction d with
  | taut p =>
    apply (bridge v _ _).mpr
    intro h
    exact Or.elim h id id
  | add p q =>
    apply (bridge v _ _).mpr
    intro h
    exact Or.inr h
  | perm p q =>
    apply (bridge v _ _).mpr
    intro h
    change holds v p ∨ holds v q at h
    change holds v q ∨ holds v p
    exact h.elim Or.inr Or.inl
  | assoc p q r =>
    apply (bridge v _ _).mpr
    intro h
    change holds v p ∨ (holds v q ∨ holds v r) at h
    change holds v q ∨ (holds v p ∨ holds v r)
    exact h.elim (fun hp => Or.inr (Or.inl hp))
      (fun g => g.elim Or.inl (fun hr => Or.inr (Or.inr hr)))
  | sum p q r =>
    apply (bridge v _ _).mpr
    intro h
    apply (bridge v _ _).mpr
    intro g
    exact Or.elim g Or.inl (fun hq => Or.inr ((bridge v q r).mp h hq))
  | mp _ _ ih₁ ih₂ => exact (bridge v _ _).mp ih₁ ih₂

theorem Principia.identityInterpretation (v : Nat → Prop) (p : Formula) :
    holds v p → holds v p :=
  (bridge v p p).mp (sound v (PM_2_08 p))

#print axioms instantiate
#print axioms PM_2_05
#print axioms PM_2_07
#print axioms PM_2_08
#print axioms bridge
#print axioms sound
#print axioms identityInterpretation

/-- ∗2·04 (Comm), p. 104. Assoc exchanges the first two alternatives. -/
theorem Principia.PM_2_04 (p q r : Formula) :
    Derives (imp (imp p (imp q r)) (imp q (imp p r))) :=
  Derives.assoc (neg p) (neg q) r

/-- ∗2·06, p. 104. The demonstration concludes with p implying r. -/
theorem Principia.PM_2_06 (p q r : Formula) :
    Derives (imp (imp p q) (imp (imp q r) (imp p r))) :=
  by
    have l1 := PM_2_04 (imp q r) (imp p q) (imp p r)
    have l2 := PM_2_05 p q r
    exact Derives.mp l1 l2

/-- E-001. Reconstructed pre-correction summary, p. 103, line 25.
The proof by Add is editorial and carries no additional ledger credit. -/
theorem Principia.E001_printed (p q r : Formula) :
    Derives (imp (imp p q) (imp (imp q r) (imp p q))) :=
  by
    have l1 := PM_2_04 (imp q r) (imp p q) (imp p r)
    have l2 := PM_2_05 p q r
    -- Same premises as above. The last inference cannot close this goal.
    fail_if_success exact Derives.mp l1 l2
    exact Derives.add (neg (imp q r)) (imp p q)

#print axioms Principia.PM_2_04
#print axioms Principia.PM_2_06
#print axioms Principia.E001_printed

/-- ∗2·03, Vol. I p. 104. Perm with ¬p and ¬q, read via ∗1·01. -/
theorem Principia.PM_2_03 (p q : Formula) :
    Derives (imp (imp p (neg q)) (imp q (neg p))) :=
  by
    let σ : Nat → Formula := fun i => if i = 0 then neg p else neg q
    fail_if_success exact Derives.perm p q
    exact instantiate σ (Derives.perm (var 0) (var 1))

#print axioms Principia.PM_2_03

/-- Vol. I, ∗2·01, p. 104. Taut with the repeated formula ¬p. -/
theorem Principia.PM_2_01 (p : Formula) : Derives (imp (imp p (neg p)) (neg p)) :=
  Derives.taut (neg p)

#print axioms Principia.PM_2_01

/-- Vol. I, ∗2·02, p. 104. Add with ¬p as the new disjunct. -/
theorem Principia.PM_2_02 (p q : Formula) : Derives (imp q (imp p q)) :=
  Derives.add (neg p) q

#print axioms Principia.PM_2_02

/-- Vol. I, ∗2·1, p. 105. Unfold implication in identity ∗2·08. -/
theorem Principia.PM_2_1 (p : Formula) : Derives (disj (neg p) p) :=
  PM_2_08 p

#print axioms Principia.PM_2_1

/-- Vol. I, ∗2·11, p. 105. Apply Perm to ∗2·1 by schematic detachment. -/
theorem Principia.PM_2_11 (p : Formula) : Derives (disj p (neg p)) :=
  Derives.mp (Derives.perm (neg p) p) (PM_2_1 p)

#print axioms Principia.PM_2_11

/-- Vol. I, ∗2·12, p. 105. Instantiate ∗2·11 at ¬p and read the result via ∗1·01. -/
theorem Principia.PM_2_12 (p : Formula) : Derives (imp p (neg (neg p))) :=
  PM_2_11 (neg p)

#print axioms Principia.PM_2_12
