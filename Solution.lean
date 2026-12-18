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

/-- Vol. I, ∗2·13, p. 106. Lift ∗2·12 at ¬p by Sum and detach ∗2·11. -/
theorem Principia.PM_2_13 (p : Formula) : Derives (disj p (neg (neg (neg p)))) :=
  Derives.mp (Derives.mp (Derives.sum p (neg p) (neg (neg (neg p)))) (PM_2_12 (neg p))) (PM_2_11 p)

#print axioms Principia.PM_2_13

/-- Vol. I, ∗2·14, p. 106. Permute ∗2·13 and unfold the implication. -/
theorem Principia.PM_2_14 (p : Formula) : Derives (imp (neg (neg p)) p) :=
  Derives.mp (Derives.perm p (neg (neg (neg p)))) (PM_2_13 p)

#print axioms Principia.PM_2_14

/-- Vol. I, ∗2·16, p. 107. Compose double-negation introduction with ∗2·03 via ∗2·05. -/
theorem Principia.PM_2_16 (p q : Formula) : Derives (imp (imp p q) (imp (neg q) (neg p))) :=
  by
    have h := Derives.mp (PM_2_05 p q (neg (neg q))) (PM_2_12 q)
    exact Derives.mp (Derives.mp (PM_2_05 (imp p q) (imp p (neg (neg q))) (imp (neg q) (neg p))) (PM_2_03 p (neg q))) h

#print axioms Principia.PM_2_16

/-- Vol. I, ∗2·17, p. 108. Permute via ∗2·03 then eliminate double negation by ∗2·14. -/
theorem Principia.PM_2_17 (p q : Formula) : Derives (imp (imp (neg q) (neg p)) (imp p q)) :=
  by
    have h := Derives.mp (PM_2_05 p (neg (neg q)) q) (PM_2_14 q)
    exact Derives.mp (Derives.mp (PM_2_05 (imp (neg q) (neg p)) (imp p (neg (neg q))) (imp p q)) h) (PM_2_03 (neg q) p)

#print axioms Principia.PM_2_17

/-- Vol. I, ∗2·15, p. 106. Print order: ∗2·12 and Syll give ¬p ⊃ ¬¬q, ∗2·03 transposes it,
    and ∗2·14 with Syll removes the double negation. ∗2·16 is not used. -/
theorem Principia.PM_2_15 (p q : Formula) : Derives (imp (imp (neg p) q) (imp (neg q) p)) :=
  by
    -- (1) ∗2·12: q ⊃ ¬¬q
    have l1 := PM_2_12 q
    -- (2) (1), Syll: (¬p ⊃ q) ⊃ (¬p ⊃ ¬¬q)
    have l2 := Derives.mp (PM_2_05 (neg p) q (neg (neg q))) l1
    -- (3) ∗2·03 with ¬p, ¬q: (¬p ⊃ ¬¬q) ⊃ (¬q ⊃ ¬¬p)
    have l3 := PM_2_03 (neg p) (neg q)
    -- (4) (2), (3), Syll: (¬p ⊃ q) ⊃ (¬q ⊃ ¬¬p)
    have l4 := Derives.mp (Derives.mp
      (PM_2_05 (imp (neg p) q) (imp (neg p) (neg (neg q))) (imp (neg q) (neg (neg p)))) l3) l2
    -- (5) ∗2·14: ¬¬p ⊃ p
    have l5 := PM_2_14 p
    -- (6) (5), Syll: (¬q ⊃ ¬¬p) ⊃ (¬q ⊃ p)
    have l6 := Derives.mp (PM_2_05 (neg q) (neg (neg p)) p) l5
    -- (7) (4), (6), Syll
    exact Derives.mp (Derives.mp
      (PM_2_05 (imp (neg p) q) (imp (neg q) (neg (neg p))) (imp (neg q) p)) l6) l4

#print axioms Principia.PM_2_15

theorem Principia.PM_2_18 (p : Formula) :
    Derives (imp (imp (neg p) p) p) := by
  let a := imp (neg p) p
  let b := imp (neg p) (neg (neg p))
  have ab : Derives (imp a b) :=
    Derives.mp (PM_2_05 (neg p) p (neg (neg p))) (PM_2_12 p)
  have ann : Derives (imp a (neg (neg p))) :=
    Derives.mp (Derives.mp (PM_2_05 a b (neg (neg p))) (PM_2_01 (neg p))) ab
  exact Derives.mp (Derives.mp (PM_2_05 a (neg (neg p)) p) (PM_2_14 p)) ann


theorem Principia.PM_2_2 (p q : Formula) : Derives (imp p (disj p q)) :=
  Derives.mp (Derives.mp (PM_2_05 p (disj q p) (disj p q)) (Derives.perm q p)) (Derives.add q p)

theorem Principia.PM_2_21 (p q : Formula) : Derives (imp (neg p) (imp p q)) :=
  PM_2_2 (neg p) q

theorem Principia.PM_2_24 (p q : Formula) : Derives (imp p (imp (neg p) q)) :=
  Derives.mp (PM_2_04 (neg p) p q) (PM_2_21 p q)

theorem Principia.PM_2_25 (p q : Formula) : Derives (disj p (imp (disj p q) q)) :=
  Derives.mp (Derives.assoc (neg (disj p q)) p q) (PM_2_1 (disj p q))

theorem Principia.PM_2_26 (p q : Formula) : Derives (disj (neg p) (imp (imp p q) q)) :=
  PM_2_25 (neg p) q

theorem Principia.PM_2_27 (p q : Formula) : Derives (imp p (imp (imp p q) q)) :=
  PM_2_26 p q

theorem Principia.PM_2_3 (p q r : Formula) : Derives (imp (disj p (disj q r)) (disj p (disj r q))) :=
  Derives.mp (Derives.sum p (disj q r) (disj r q)) (Derives.perm q r)

theorem Principia.PM_2_31 (p q r : Formula) :
    Derives (imp (disj p (disj q r)) (disj (disj p q) r)) := by
  have h := Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.assoc p r q)) (PM_2_3 p q r)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.perm r (disj p q))) h

theorem Principia.PM_2_32 (p q r : Formula) :
    Derives (imp (disj (disj p q) r) (disj p (disj q r))) := by
  have h := Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.assoc r p q)) (Derives.perm (disj p q) r)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_3 p r q)) h

#print axioms Principia.PM_2_18
#print axioms Principia.PM_2_2
#print axioms Principia.PM_2_21
#print axioms Principia.PM_2_24
#print axioms Principia.PM_2_25
#print axioms Principia.PM_2_26
#print axioms Principia.PM_2_27
#print axioms Principia.PM_2_3
#print axioms Principia.PM_2_31
#print axioms Principia.PM_2_32

def Principia.PM_2_33 (p q r : Formula) := disj (disj p q) r

theorem Principia.PM_2_36 (p q r : Formula) :
    Derives (imp (imp q r) (imp (disj p q) (disj r p))) := by
  have h := Derives.mp (PM_2_05 (disj p q) _ _) (Derives.perm p r)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) h) (Derives.sum p q r)

theorem Principia.PM_2_37 (p q r : Formula) :
    Derives (imp (imp q r) (imp (disj q p) (disj p r))) := by
  have h := Derives.mp (PM_2_06 _ _ (disj p r)) (Derives.perm q p)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) h) (Derives.sum p q r)

theorem Principia.PM_2_38 (p q r : Formula) :
    Derives (imp (imp q r) (imp (disj q p) (disj r p))) := by
  have h := Derives.mp (PM_2_06 _ _ (disj r p)) (Derives.perm q p)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) h) (PM_2_36 p q r)

theorem Principia.PM_2_4 (p q : Formula) :
    Derives (imp (disj p (disj p q)) (disj p q)) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.mp (PM_2_38 q _ _) (Derives.taut p))) (PM_2_31 p p q)

theorem Principia.PM_2_41 (p q : Formula) :
    Derives (imp (disj q (disj p q)) (disj p q)) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.mp (Derives.sum p _ _) (Derives.taut q))) (Derives.assoc q p q)

theorem Principia.PM_2_42 (p q : Formula) :
    Derives (imp (disj (neg p) (imp p q)) (imp p q)) := PM_2_4 (neg p) q

theorem Principia.PM_2_43 (p q : Formula) :
    Derives (imp (imp p (imp p q)) (imp p q)) := PM_2_42 p q

theorem Principia.PM_2_45 (p q : Formula) :
    Derives (imp (neg (disj p q)) (neg p)) :=
  Derives.mp (PM_2_16 _ _) (PM_2_2 p q)

theorem Principia.PM_2_46 (p q : Formula) :
    Derives (imp (neg (disj p q)) (neg q)) :=
  Derives.mp (PM_2_16 _ _) (Derives.add p q)

theorem Principia.PM_2_47 (p q : Formula) :
    Derives (imp (neg (disj p q)) (disj (neg p) q)) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_2 (neg p) q)) (PM_2_45 p q)

theorem Principia.PM_2_48 (p q : Formula) :
    Derives (imp (neg (disj p q)) (disj p (neg q))) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.add p (neg q))) (PM_2_46 p q)

theorem Principia.PM_2_49 (p q : Formula) :
    Derives (imp (neg (disj p q)) (disj (neg p) (neg q))) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_2 (neg p) (neg q))) (PM_2_45 p q)

theorem Principia.PM_2_5 (p q : Formula) :
    Derives (imp (neg (imp p q)) (imp (neg p) q)) :=
  PM_2_47 (neg p) q

theorem Principia.PM_2_51 (p q : Formula) :
    Derives (imp (neg (imp p q)) (imp p (neg q))) :=
  PM_2_48 (neg p) q

theorem Principia.PM_2_52 (p q : Formula) :
    Derives (imp (neg (imp p q)) (imp (neg p) (neg q))) :=
  PM_2_49 (neg p) q

theorem Principia.PM_2_521 (p q : Formula) :
    Derives (imp (neg (imp p q)) (imp q p)) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_17 q p)) (PM_2_52 p q)

theorem Principia.PM_2_53 (p q : Formula) : Derives (imp (disj p q) (imp (neg p) q)) :=
  Derives.mp (PM_2_38 q _ _) (PM_2_12 p)

theorem Principia.PM_2_54 (p q : Formula) : Derives (imp (imp (neg p) q) (disj p q)) :=
  Derives.mp (PM_2_38 q _ _) (PM_2_14 p)

theorem Principia.PM_2_55 (p q : Formula) : Derives (imp (neg p) (imp (disj p q) q)) :=
  Derives.mp (PM_2_04 _ _ _) (PM_2_53 p q)

theorem Principia.PM_2_56 (p q : Formula) : Derives (imp (neg q) (imp (disj p q) p)) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.mp (PM_2_06 _ _ p) (Derives.perm p q))) (PM_2_55 q p)

theorem Principia.PM_2_6 (p q : Formula) :
    Derives (imp (imp (neg p) q) (imp (imp p q) q)) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.mp (PM_2_05 (imp p q) _ _) (Derives.taut q))) (PM_2_38 q (neg p) q)

theorem Principia.PM_2_61 (p q : Formula) :
    Derives (imp (imp p q) (imp (imp (neg p) q) q)) :=
  Derives.mp (PM_2_04 _ _ _) (PM_2_6 p q)

theorem Principia.PM_2_62 (p q : Formula) :
    Derives (imp (disj p q) (imp (imp p q) q)) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_6 p q)) (PM_2_53 p q)

theorem Principia.PM_2_621 (p q : Formula) :
    Derives (imp (imp p q) (imp (disj p q) q)) :=
  Derives.mp (PM_2_04 _ _ _) (PM_2_62 p q)

theorem Principia.PM_2_63 (p q : Formula) :
    Derives (imp (disj p q) (imp (disj (neg p) q) q)) :=
  PM_2_62 p q

theorem Principia.PM_2_64 (p q : Formula) :
    Derives (imp (disj p q) (imp (disj p (neg q)) p)) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.mp (PM_2_06 _ _ p) (Derives.perm p (neg q)))) (Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_63 q p)) (Derives.perm p q))

theorem Principia.PM_2_65 (p q : Formula) :
    Derives (imp (imp p q) (imp (imp p (neg q)) (neg p))) :=
  PM_2_64 (neg p) q

/-- Vol. I, ∗2·67, p. 112. Print route: ∗2·54 and Syll pass from (p ∨ q) ⊃ q
    to (¬p ⊃ q) ⊃ q, then ∗2·24 and Syll reach p ⊃ q. -/
theorem Principia.PM_2_67 (p q : Formula) :
    Derives (imp (imp (disj p q) q) (imp p q)) := by
  -- (1) ∗2·54, Syll: ((p ∨ q) ⊃ q) ⊃ ((¬p ⊃ q) ⊃ q)
  have l1 := Derives.mp (PM_2_06 (imp (neg p) q) (disj p q) q) (PM_2_54 p q)
  -- (2) ∗2·24, Syll: ((¬p ⊃ q) ⊃ q) ⊃ (p ⊃ q)
  have l2 := Derives.mp (PM_2_06 p (imp (neg p) q) q) (PM_2_24 p q)
  -- (3) (1), (2), Syll
  exact Derives.mp (Derives.mp (PM_2_05 (imp (disj p q) q) _ _) l2) l1

theorem Principia.PM_2_68 (p q : Formula) :
    Derives (imp (imp (imp p q) q) (disj p q)) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_54 p q)) (PM_2_67 (neg p) q)

theorem Principia.PM_2_69 (p q : Formula) :
    Derives (imp (imp (imp p q) q) (imp (imp q p) p)) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_62 q p)) (Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.perm p q)) (PM_2_68 p q))

#print axioms Principia.PM_2_36
#print axioms Principia.PM_2_37
#print axioms Principia.PM_2_38
#print axioms Principia.PM_2_4
#print axioms Principia.PM_2_41
#print axioms Principia.PM_2_42
#print axioms Principia.PM_2_43
#print axioms Principia.PM_2_45
#print axioms Principia.PM_2_46
#print axioms Principia.PM_2_47
#print axioms Principia.PM_2_48
#print axioms Principia.PM_2_49
#print axioms Principia.PM_2_5
#print axioms Principia.PM_2_51
#print axioms Principia.PM_2_52
#print axioms Principia.PM_2_521
#print axioms Principia.PM_2_53
#print axioms Principia.PM_2_54
#print axioms Principia.PM_2_55
#print axioms Principia.PM_2_56
#print axioms Principia.PM_2_6
#print axioms Principia.PM_2_61
#print axioms Principia.PM_2_62
#print axioms Principia.PM_2_621
#print axioms Principia.PM_2_63
#print axioms Principia.PM_2_64
#print axioms Principia.PM_2_65
#print axioms Principia.PM_2_67
#print axioms Principia.PM_2_68
#print axioms Principia.PM_2_69

/-- Vol. I, p. 113. Apply ∗2·38 with r fixed to the conclusion of ∗2·621.
    ∗2·05 supplies the implicit syllogism. The triple disjunction groups left. -/
theorem Principia.PM_2_73 (p q r : Formula) :
    Derives (imp (imp p q) (imp (disj (disj p q) r) (disj q r))) := by
  have lift := PM_2_38 r (disj p q) q
  exact Derives.mp (Derives.mp (PM_2_05 (imp p q) _ _) lift) (PM_2_621 p q)

#print axioms Principia.PM_2_73

/-- Vol. I, ∗2·74, p. 113. Swap p and q in ∗2·73. To use Assoc on
    left-grouped disjunctions, first apply ∗2·32 and finish with ∗2·31. -/
theorem Principia.PM_2_74 (p q r : Formula) :
    Derives (imp (imp q p) (imp (disj (disj p q) r) (disj p r))) := by
  have h := Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.assoc p q r)) (PM_2_32 p q r)
  have swap := Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_31 q p r)) h
  have pre := Derives.mp (PM_2_06 _ _ (disj p r)) swap
  exact Derives.mp (Derives.mp (PM_2_05 (imp q p) _ _) pre) (PM_2_73 q p r)

#print axioms Principia.PM_2_74

/-- Vol. I, ∗2·75, p. 113. To apply ∗2·53 at q,p, first exchange
    the disjuncts. Regroup p ∨ (¬q ∨ r) by ∗2·31 before ∗2·74. -/
theorem Principia.PM_2_75 (p q r : Formula) :
    Derives (imp (disj p q) (imp (disj p (imp q r)) (disj p r))) := by
  have h := Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_53 q p)) (Derives.perm p q)
  have k := Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_74 p (neg q) r)) h
  have pre := Derives.mp (PM_2_06 _ _ (disj p r)) (PM_2_31 p (neg q) r)
  exact Derives.mp (Derives.mp (PM_2_05 (disj p q) _ _) pre) k

/-- Vol. I, ∗2·76, p. 113. Comm (∗2·04) exchanges the hypotheses. -/
theorem Principia.PM_2_76 (p q r : Formula) :
    Derives (imp (disj p (imp q r)) (imp (disj p q) (disj p r))) :=
  Derives.mp (PM_2_04 _ _ _) (PM_2_75 p q r)

/-- Vol. I, ∗2·77, p. 113. Substitute ¬p for p and unfold implication. -/
theorem Principia.PM_2_77 (p q r : Formula) :
    Derives (imp (imp p (imp q r)) (imp (imp p q) (imp p r))) :=
  PM_2_76 (neg p) q r

#print axioms Principia.PM_2_75
#print axioms Principia.PM_2_76
#print axioms Principia.PM_2_77

/-- Vol. I, ∗2·8, p. 113. Perm and ∗2·53 give ¬r ⊃ q, then use ∗2·38. -/
theorem Principia.PM_2_8 (q r s : Formula) :
    Derives (imp (disj q r) (imp (disj (neg r) s) (disj q s))) := by
  have h := Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_53 r q)) (Derives.perm q r)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_38 s (neg r) q)) h

/-- Vol. I, ∗2·81, p. 113. Sum gives line (1). Apply Syll to ∗2·76 for line (2). -/
theorem Principia.PM_2_81 (p q r s : Formula) :
    Derives (imp (imp q (imp r s))
      (imp (disj p q) (imp (disj p r) (disj p s)))) := by
  have h := Derives.sum p q (imp r s)
  have k := Derives.mp (PM_2_05 (disj p q) _ _) (PM_2_76 p r s)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) k) h

/-- Vol. I, ∗2·82, p. 113. The printed substitution gives right grouping.
    Use ∗2·32 on both premises and ∗2·31 on the conclusion for ∗2·33. -/
theorem Principia.PM_2_82 (p q r s : Formula) :
    Derives (imp (disj (disj p q) r)
      (imp (disj (disj p (neg r)) s) (disj (disj p q) s))) := by
  have h := Derives.mp (PM_2_81 p (disj q r) (disj (neg r) s) (disj q s)) (PM_2_8 q r s)
  have a := Derives.mp (Derives.mp (PM_2_05 _ _ _) h) (PM_2_32 p q r)
  have b := Derives.mp (PM_2_06 _ _ (disj p (disj q s))) (PM_2_32 p (neg r) s)
  have c := Derives.mp (Derives.mp (PM_2_05 _ _ _) b) a
  have d := Derives.mp (PM_2_05 (disj (disj p (neg r)) s) _ _) (PM_2_31 p q s)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) d) c

#print axioms Principia.PM_2_8
#print axioms Principia.PM_2_81
#print axioms Principia.PM_2_82

/-- Vol. I, ∗2·83, p. 113. Substitute ¬p, ¬q in ∗2·82 and convert
    the grouping of ∗2·33 to nested implications. -/
theorem Principia.PM_2_83 (p q r s : Formula) :
    Derives (imp (imp p (imp q r)) (imp (imp p (imp r s)) (imp p (imp q s)))) := by
  have h := PM_2_82 (neg p) (neg q) r s
  have a := Derives.mp (Derives.mp (PM_2_05 _ _ _) h) (PM_2_31 (neg p) (neg q) r)
  have b := Derives.mp (PM_2_06 _ _ (disj (disj (neg p) (neg q)) s)) (PM_2_31 (neg p) (neg r) s)
  have c := Derives.mp (Derives.mp (PM_2_05 _ _ _) b) a
  have d := Derives.mp (PM_2_05 (imp p (imp r s)) _ _) (PM_2_32 (neg p) (neg q) s)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) d) c

/-- Vol. I, ∗2·85, p. 113. Lift line (1) under ¬p by Add to supply
    the second premise of ∗2·83. Comm and ∗2·54 finish the argument. -/
theorem Principia.PM_2_85 (p q r : Formula) :
    Derives (imp (imp (disj p q) (disj p r)) (disj p (imp q r))) := by
  let a := imp (disj p q) (disj p r)
  let b := imp (disj p q) r
  have line1 : Derives (imp b (imp q r)) :=
    Derives.mp (PM_2_06 q (disj p q) r) (Derives.add p q)
  have h : Derives (imp (neg p) (imp a b)) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_05 (disj p q) (disj p r) r)) (PM_2_55 p r)
  have k : Derives (imp (neg p) (imp b (imp q r))) :=
    Derives.mp (Derives.add (neg (neg p)) (imp b (imp q r))) line1
  have line2 := Derives.mp (Derives.mp (PM_2_83 (neg p) a b (imp q r)) h) k
  have comm := Derives.mp (PM_2_04 _ _ _) line2
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_54 p (imp q r))) comm

/-- Vol. I, ∗2·86, p. 113. Substitute ¬p for p in ∗2·85. -/
theorem Principia.PM_2_86 (p q r : Formula) :
    Derives (imp (imp (imp p q) (imp p r)) (imp p (imp q r))) :=
  PM_2_85 (neg p) q r

#print axioms Principia.PM_2_83
#print axioms Principia.PM_2_85
#print axioms Principia.PM_2_86

/-- Vol. I, ∗3·01, p. 116. Logical product is a defined formula,
not a new connective of the elementary calculus. -/
def Principia.PM_3_01 (p q : Formula) : Formula :=
  neg (disj (neg p) (neg q))

/-- Vol. I, ∗3·02, p. 116. Paired implications, not a nested implication. -/
def Principia.PM_3_02 (p q r : Formula) : Formula :=
  PM_3_01 (imp p q) (imp q r)

/-- Vol. I, ∗3·03, p. 116. Reconstruct the three printed lines,
reading the self-citation in line (3) as ∗3·01 (E-003). The common
elementary environment is built into Formula (∗1·7, ∗1·72); ∗1·11
is the matching-premise rule Derives.mp, applied twice at the end.
This does not formalize general propositional functions or types. -/
theorem Principia.PM_3_03 (p q : Formula)
    (hp : Derives p) (hq : Derives q) : Derives (PM_3_01 p q) := by
  let a := disj (neg p) (neg q)
  -- (1) ∗2·11, instantiated at the elementary formula a.
  have line1 : Derives (disj a (neg a)) := PM_2_11 a
  -- (2) ∗2·32 regroups the disjunction; ∗1·01 reads it as implications.
  have line2 : Derives (imp p (imp q (neg a))) :=
    Derives.mp (PM_2_32 (neg p) (neg q) (neg a)) line1
  -- (3) ∗3·01 by definitional equality, not the result being proved.
  have line3 : Derives (imp p (imp q (PM_3_01 p q))) := line2
  have line4 : Derives (imp q (PM_3_01 p q)) := Derives.mp line3 hp
  exact Derives.mp line4 hq

#print axioms Principia.PM_3_01
#print axioms Principia.PM_3_02
#print axioms Principia.PM_3_03

/-! ## ∗3 · The logical product of two propositions, pp. 116–119

`PM_3_01 p q` is the printed p.q. Every statement below uses it rather than its expansion,
so the comparator checks the defined form. "Syll" steps are ∗2·05 or ∗2·06; PM's
"Transp" is the instance of ∗2·03 or ∗2·15–∗2·17 that fits the formula. -/

/-- Vol. I, ∗3·1, p. 116. ∗2·08 read through ∗3·01. -/
theorem Principia.PM_3_1 (p q : Formula) :
    Derives (imp (PM_3_01 p q) (neg (disj (neg p) (neg q)))) :=
  PM_2_08 (neg (disj (neg p) (neg q)))

/-- Vol. I, ∗3·11, p. 116. ∗2·08 read through ∗3·01. -/
theorem Principia.PM_3_11 (p q : Formula) :
    Derives (imp (neg (disj (neg p) (neg q))) (PM_3_01 p q)) :=
  PM_2_08 (neg (disj (neg p) (neg q)))

/-- Vol. I, ∗3·12, p. 116. ∗2·11 at ¬p ∨ ¬q; the triple disjunction groups left (∗2·33). -/
theorem Principia.PM_3_12 (p q : Formula) :
    Derives (disj (disj (neg p) (neg q)) (PM_3_01 p q)) :=
  PM_2_11 (disj (neg p) (neg q))

/-- Vol. I, ∗3·13, p. 116. Transp on ∗3·11. The form that applies is ∗2·15. -/
theorem Principia.PM_3_13 (p q : Formula) :
    Derives (imp (neg (PM_3_01 p q)) (disj (neg p) (neg q))) :=
  Derives.mp (PM_2_15 (disj (neg p) (neg q)) (PM_3_01 p q)) (PM_3_11 p q)

/-- Vol. I, ∗3·14, p. 116. Transp (∗2·03) on ∗3·1. -/
theorem Principia.PM_3_14 (p q : Formula) :
    Derives (imp (disj (neg p) (neg q)) (neg (PM_3_01 p q))) :=
  Derives.mp (PM_2_03 (PM_3_01 p q) (disj (neg p) (neg q))) (PM_3_1 p q)

/-- Vol. I, ∗3·2, p. 116. ∗3·12 regrouped by ∗2·32 and read through ∗1·01. -/
theorem Principia.PM_3_2 (p q : Formula) :
    Derives (imp p (imp q (PM_3_01 p q))) :=
  Derives.mp (PM_2_32 (neg p) (neg q) (PM_3_01 p q)) (PM_3_12 p q)

/-- Vol. I, ∗3·21, p. 116. Comm (∗2·04) on ∗3·2. -/
theorem Principia.PM_3_21 (p q : Formula) :
    Derives (imp q (imp p (PM_3_01 p q))) :=
  Derives.mp (PM_2_04 p q (PM_3_01 p q)) (PM_3_2 p q)

/-- Vol. I, ∗3·22, p. 116. ∗3·13, Perm and ∗3·14 give ¬(q.p) ⊃ ¬(p.q); Transp (∗2·17). -/
theorem Principia.PM_3_22 (p q : Formula) :
    Derives (imp (PM_3_01 p q) (PM_3_01 q p)) := by
  -- (1) ∗3·13, Perm: ¬(q.p) ⊃ ¬p ∨ ¬q
  have l1 := Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.perm (neg q) (neg p))) (PM_3_13 q p)
  -- (2) (1), ∗3·14: ¬(q.p) ⊃ ¬(p.q)
  have l2 := Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_3_14 p q)) l1
  -- (3) Transp
  exact Derives.mp (PM_2_17 (PM_3_01 p q) (PM_3_01 q p)) l2

/-- Vol. I, ∗3·24, p. 117. Law of contradiction: ∗2·11 at ¬p, doubly negated by ∗2·12. -/
theorem Principia.PM_3_24 (p : Formula) : Derives (neg (PM_3_01 p (neg p))) :=
  Derives.mp (PM_2_12 (disj (neg p) (neg (neg p)))) (PM_2_11 (neg p))

/-- Vol. I, ∗3·26 (Simp), p. 117. ∗2·02, ∗2·31 and ∗2·53, then ∗3·01. -/
theorem Principia.PM_3_26 (p q : Formula) : Derives (imp (PM_3_01 p q) p) := by
  -- (1) ∗2·02 with q, p: p ⊃ (q ⊃ p), that is ¬p ∨ (¬q ∨ p)
  have l1 := PM_2_02 q p
  -- (2) ∗2·31: (¬p ∨ ¬q) ∨ p
  have l2 := Derives.mp (PM_2_31 (neg p) (neg q) p) l1
  -- (3) ∗2·53: ¬(¬p ∨ ¬q) ⊃ p
  exact Derives.mp (PM_2_53 (disj (neg p) (neg q)) p) l2

/-- Vol. I, ∗3·27 (Simp), p. 117. ∗3·22, ∗3·26 and Syll. -/
theorem Principia.PM_3_27 (p q : Formula) : Derives (imp (PM_3_01 p q) q) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_3_26 q p)) (PM_3_22 p q)

/-- Vol. I, ∗3·3 (Exp), p. 117. Under the hypothesis p.q ⊃ r: Transp (∗2·15), ∗1·01,
    Comm and Transp (∗2·17), each lifted by Syll. -/
theorem Principia.PM_3_3 (p q r : Formula) :
    Derives (imp (imp (PM_3_01 p q) r) (imp p (imp q r))) := by
  let h := imp (PM_3_01 p q) r
  -- (1) Transp: h ⊃ (¬r ⊃ ¬p ∨ ¬q), that is h ⊃ (¬r ⊃ (p ⊃ ¬q))
  have l1 : Derives (imp h (imp (neg r) (imp p (neg q)))) := PM_2_15 (disj (neg p) (neg q)) r
  -- (2) Comm: h ⊃ (p ⊃ (¬r ⊃ ¬q))
  have l2 := Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_2_04 (neg r) p (neg q))) l1
  -- (3) Transp under p: h ⊃ (p ⊃ (q ⊃ r))
  have t := Derives.mp (PM_2_05 p _ _) (PM_2_17 q r)
  exact Derives.mp (Derives.mp (PM_2_05 h _ _) t) l2

/-- Vol. I, ∗3·31 (Imp), p. 117. ∗2·08, ∗2·31 and ∗2·53 under the hypothesis, then ∗3·01. -/
theorem Principia.PM_3_31 (p q r : Formula) :
    Derives (imp (imp p (imp q r)) (imp (PM_3_01 p q) r)) := by
  let h := imp p (imp q r)
  -- (1) ∗2·08: h ⊃ ¬p ∨ (¬q ∨ r)
  have l1 := PM_2_08 h
  -- (2) ∗2·31: h ⊃ (¬p ∨ ¬q) ∨ r
  have l2 := Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_2_31 (neg p) (neg q) r)) l1
  -- (3) ∗2·53: h ⊃ (¬(¬p ∨ ¬q) ⊃ r)
  exact Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_2_53 (disj (neg p) (neg q)) r)) l2

/-- Vol. I, ∗3·33 (Syll), p. 118. Imp on ∗2·06. -/
theorem Principia.PM_3_33 (p q r : Formula) :
    Derives (imp (PM_3_01 (imp p q) (imp q r)) (imp p r)) :=
  Derives.mp (PM_3_31 (imp p q) (imp q r) (imp p r)) (PM_2_06 p q r)

/-- Vol. I, ∗3·34 (Syll), p. 118. Imp on ∗2·05. -/
theorem Principia.PM_3_34 (p q r : Formula) :
    Derives (imp (PM_3_01 (imp q r) (imp p q)) (imp p r)) :=
  Derives.mp (PM_3_31 (imp q r) (imp p q) (imp p r)) (PM_2_05 p q r)

/-- Vol. I, ∗3·35 (Ass), p. 118. Imp on ∗2·27. -/
theorem Principia.PM_3_35 (p q : Formula) :
    Derives (imp (PM_3_01 p (imp p q)) q) :=
  Derives.mp (PM_3_31 p (imp p q) q) (PM_2_27 p q)

/-- Vol. I, ∗3·37 (Transp), p. 118. Transp (∗2·16) lifted under p by Syll, between Exp and Imp. -/
theorem Principia.PM_3_37 (p q r : Formula) :
    Derives (imp (imp (PM_3_01 p q) r) (imp (PM_3_01 p (neg r)) (neg q))) := by
  -- (1) Transp under p: (p ⊃ (q ⊃ r)) ⊃ (p ⊃ (¬r ⊃ ¬q))
  have l1 := Derives.mp (PM_2_05 p _ _) (PM_2_16 q r)
  -- (2) Exp, (1)
  have l2 := Derives.mp (Derives.mp (PM_2_05 _ _ _) l1) (PM_3_3 p q r)
  -- (3) (2), Imp
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_3_31 p (neg r) (neg q))) l2

/-- Vol. I, ∗3·4, p. 118. Transp on ∗2·51. The form that applies is ∗2·15. -/
theorem Principia.PM_3_4 (p q : Formula) : Derives (imp (PM_3_01 p q) (imp p q)) :=
  Derives.mp (PM_2_15 (imp p q) (imp p (neg q))) (PM_2_51 p q)

/-- Vol. I, ∗3·41, p. 118. ∗3·26 and Syll (∗2·06). -/
theorem Principia.PM_3_41 (p q r : Formula) :
    Derives (imp (imp p r) (imp (PM_3_01 p q) r)) :=
  Derives.mp (PM_2_06 (PM_3_01 p q) p r) (PM_3_26 p q)

/-- Vol. I, ∗3·42, p. 118. ∗3·27 and Syll (∗2·06). -/
theorem Principia.PM_3_42 (p q r : Formula) :
    Derives (imp (imp q r) (imp (PM_3_01 p q) r)) :=
  Derives.mp (PM_2_06 (PM_3_01 p q) q r) (PM_3_27 p q)

/-- Vol. I, ∗3·43 (Comp), p. 118. ∗3·2 lifted by Syll, ∗2·77 and Imp. -/
theorem Principia.PM_3_43 (p q r : Formula) :
    Derives (imp (PM_3_01 (imp p q) (imp p r)) (imp p (PM_3_01 q r))) := by
  -- (1) ∗3·2, Syll: (p ⊃ q) ⊃ (p ⊃ (r ⊃ q.r))
  have l1 := Derives.mp (PM_2_05 p _ _) (PM_3_2 q r)
  -- (2) ∗2·77: (p ⊃ (r ⊃ q.r)) ⊃ ((p ⊃ r) ⊃ (p ⊃ q.r))
  have l2 := PM_2_77 p r (PM_3_01 q r)
  -- (3) (1), (2), Syll
  have l3 := Derives.mp (Derives.mp (PM_2_05 _ _ _) l2) l1
  -- (4) Imp
  exact Derives.mp (PM_3_31 (imp p q) (imp p r) (imp p (PM_3_01 q r))) l3

/-- Vol. I, ∗3·44, p. 118. Reconstruction: ∗2·05 and ∗2·6 give
    (r ⊃ p) ⊃ ((¬q ⊃ r) ⊃ ((q ⊃ p) ⊃ p)); ∗2·53 replaces ¬q ⊃ r by q ∨ r;
    Comm twice and Imp. -/
theorem Principia.PM_3_44 (p q r : Formula) :
    Derives (imp (PM_3_01 (imp q p) (imp r p)) (imp (disj q r) p)) := by
  let a := imp (neg q) r
  let goal := imp (imp q p) p
  -- (1) Syll: (r ⊃ p) ⊃ (a ⊃ (¬q ⊃ p))
  have l1 := PM_2_05 (neg q) r p
  -- (2) ∗2·6 under a: (a ⊃ (¬q ⊃ p)) ⊃ (a ⊃ goal)
  have l2 := Derives.mp (PM_2_05 a _ _) (PM_2_6 q p)
  -- (3) (r ⊃ p) ⊃ (a ⊃ goal)
  have l3 := Derives.mp (Derives.mp (PM_2_05 _ _ _) l2) l1
  -- (4) ∗2·53: (a ⊃ goal) ⊃ (q ∨ r ⊃ goal)
  have l4 := Derives.mp (PM_2_06 (disj q r) a goal) (PM_2_53 q r)
  -- (5) (r ⊃ p) ⊃ (q ∨ r ⊃ goal)
  have l5 := Derives.mp (Derives.mp (PM_2_05 _ _ _) l4) l3
  -- (6) Comm inside: (r ⊃ p) ⊃ ((q ⊃ p) ⊃ (q ∨ r ⊃ p))
  have l6 := Derives.mp (Derives.mp (PM_2_05 (imp r p) _ _) (PM_2_04 (disj q r) (imp q p) p)) l5
  -- (7) Comm: (q ⊃ p) ⊃ ((r ⊃ p) ⊃ (q ∨ r ⊃ p))
  have l7 := Derives.mp (PM_2_04 _ _ _) l6
  -- (8) Imp
  exact Derives.mp (PM_3_31 (imp q p) (imp r p) (imp (disj q r) p)) l7

/-- Vol. I, ∗3·45 (Fact), p. 119. Transp (∗2·16), ∗2·38 and Transp (∗2·16) composed by Syll. -/
theorem Principia.PM_3_45 (p q r : Formula) :
    Derives (imp (imp p q) (imp (PM_3_01 p r) (PM_3_01 q r))) := by
  -- (1) (p ⊃ q) ⊃ (¬q ⊃ ¬p)
  have l1 := PM_2_16 p q
  -- (2) (¬q ⊃ ¬p) ⊃ (¬q ∨ ¬r ⊃ ¬p ∨ ¬r)
  have l2 := PM_2_38 (neg r) (neg q) (neg p)
  -- (3) (¬q ∨ ¬r ⊃ ¬p ∨ ¬r) ⊃ (¬(¬p ∨ ¬r) ⊃ ¬(¬q ∨ ¬r))
  have l3 := PM_2_16 (disj (neg q) (neg r)) (disj (neg p) (neg r))
  have l4 := Derives.mp (Derives.mp (PM_2_05 _ _ _) l2) l1
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) l3) l4

/-- Vol. I, ∗3·47, p. 119. Praeclarum theorema: ∗3·26, ∗3·27 and ∗3·45 on each factor,
    ∗3·22 to reorder, then ∗2·83. -/
theorem Principia.PM_3_47 (p q r s : Formula) :
    Derives (imp (PM_3_01 (imp p r) (imp q s)) (imp (PM_3_01 p q) (PM_3_01 r s))) := by
  let h := PM_3_01 (imp p r) (imp q s)
  -- (1) h ⊃ (p.q ⊃ r.q)
  have l1 := Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_3_45 p r q)) (PM_3_26 (imp p r) (imp q s))
  -- (2) h ⊃ (q.r ⊃ s.r)
  have l2 := Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_3_45 q s r)) (PM_3_27 (imp p r) (imp q s))
  -- (3) ∗3·22 twice: (q.r ⊃ s.r) ⊃ (r.q ⊃ r.s)
  have pre := Derives.mp (PM_2_06 (PM_3_01 r q) (PM_3_01 q r) (PM_3_01 s r)) (PM_3_22 r q)
  have post := Derives.mp (PM_2_05 (PM_3_01 r q) _ _) (PM_3_22 s r)
  have swap := Derives.mp (Derives.mp (PM_2_05 _ _ _) post) pre
  -- (4) h ⊃ (r.q ⊃ r.s)
  have l4 := Derives.mp (Derives.mp (PM_2_05 h _ _) swap) l2
  -- (5) ∗2·83
  exact Derives.mp (Derives.mp (PM_2_83 h (PM_3_01 p q) (PM_3_01 r q) (PM_3_01 r s)) l1) l4

/-- Vol. I, ∗3·48, p. 119. ∗3·26 and ∗3·27 on each factor; ∗2·38 (Perm and Sum) and
    Sum lift the two implications to disjunctions; ∗2·83 combines them. -/
theorem Principia.PM_3_48 (p q r s : Formula) :
    Derives (imp (PM_3_01 (imp p r) (imp q s)) (imp (disj p q) (disj r s))) := by
  let h := PM_3_01 (imp p r) (imp q s)
  -- (1) h ⊃ (p ∨ q ⊃ r ∨ q)
  have l1 := Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_2_38 q p r)) (PM_3_26 (imp p r) (imp q s))
  -- (2) h ⊃ (r ∨ q ⊃ r ∨ s)
  have l2 := Derives.mp (Derives.mp (PM_2_05 h _ _) (Derives.sum r q s)) (PM_3_27 (imp p r) (imp q s))
  -- (3) ∗2·83
  exact Derives.mp (Derives.mp (PM_2_83 h (disj p q) (disj r q) (disj r s)) l1) l2
#print axioms Principia.PM_3_1
#print axioms Principia.PM_3_11
#print axioms Principia.PM_3_12
#print axioms Principia.PM_3_13
#print axioms Principia.PM_3_14
#print axioms Principia.PM_3_2
#print axioms Principia.PM_3_21
#print axioms Principia.PM_3_22
#print axioms Principia.PM_3_24
#print axioms Principia.PM_3_26
#print axioms Principia.PM_3_27
#print axioms Principia.PM_3_3
#print axioms Principia.PM_3_31
#print axioms Principia.PM_3_33
#print axioms Principia.PM_3_34
#print axioms Principia.PM_3_35
#print axioms Principia.PM_3_37
#print axioms Principia.PM_3_4
#print axioms Principia.PM_3_41
#print axioms Principia.PM_3_42
#print axioms Principia.PM_3_43
#print axioms Principia.PM_3_44
#print axioms Principia.PM_3_45
#print axioms Principia.PM_3_47
#print axioms Principia.PM_3_48
