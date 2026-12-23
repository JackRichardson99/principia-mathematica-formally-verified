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

/-- Vol. I, ∗2·15, p. 106. Print order: ∗2·12 and Syll give (¬p ⊃ q) ⊃ (¬p ⊃ ¬¬q).
    Under the same hypothesis, ∗2·03 gives ¬q ⊃ ¬¬p,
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

/-- Vol. I p. 110, ∗2·36. Perm changes the output of Sum. -/
theorem Principia.PM_2_36 (p q r : Formula) :
    Derives (imp (imp q r) (imp (disj p q) (disj r p))) := by
  have l1 : Derives (imp (imp (disj p q) (disj p r)) (imp (disj p q) (disj r p))) :=
    Derives.mp (PM_2_05 (disj p q) (disj p r) (disj r p)) (Derives.perm p r)
  have l2 : Derives (imp (imp q r) (imp (disj p q) (disj p r))) :=
    Derives.sum p q r
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) l1) l2

/-- Vol. I p. 110, ∗2·37. Reconstruction of the short citation.
    Perm changes the input of Sum, so use Syll in the order ∗2·06. -/
theorem Principia.PM_2_37 (p q r : Formula) :
    Derives (imp (imp q r) (imp (disj q p) (disj p r))) := by
  have pre : Derives (imp (imp (disj p q) (disj p r)) (imp (disj q p) (disj p r))) :=
    Derives.mp (PM_2_06 (disj q p) (disj p q) (disj p r)) (Derives.perm q p)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) pre) (Derives.sum p q r)

/-- Vol. I, ∗2·38, p. 110. PM gives no demonstration; it says the proof is exactly analogous
    to that of ∗2·36. As there: Sum, then Perm on the consequent by Syll, here also Perm
    on the antecedent by Syll. (CL-114: stack 2's route through ∗2·36 itself
    is kept in Research/SectionA/Alternatives.lean.) -/
theorem Principia.PM_2_38 (p q r : Formula) :
    Derives (imp (imp q r) (imp (disj q p) (disj r p))) := by
  have h₁ := Derives.mp (PM_2_05 (disj p q) _ _) (Derives.perm p r)
  have h₂ := Derives.mp (PM_2_06 _ _ (disj r p)) (Derives.perm q p)
  have h := Derives.mp (Derives.mp (PM_2_05 _ _ _) h₁) (Derives.sum p q r)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) h₂) h

-- Alternative reconstruction. Start with the changed input from ∗2·37.
-- This is a check on the abbreviated citation, not a second ledger entry.
example (p q r : Formula) :
    Derives (imp (imp q r) (imp (disj q p) (disj r p))) := by
  have post : Derives (imp (imp (disj q p) (disj p r)) (imp (disj q p) (disj r p))) :=
    Derives.mp (PM_2_05 (disj q p) (disj p r) (disj r p)) (Derives.perm p r)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) post) (PM_2_37 p q r)

/-- Vol. I p. 111, ∗2·4. Regroup with ∗2·31, then contract on the left
    by the derived form ∗2·38. The final Syll is supplied. -/
theorem Principia.PM_2_4 (p q : Formula) :
    Derives (imp (disj p (disj p q)) (disj p q)) := by
  have regroup : Derives (imp (disj p (disj p q)) (disj (disj p p) q)) :=
    PM_2_31 p p q
  have contractLeft : Derives (imp (disj (disj p p) q) (disj p q)) :=
    Derives.mp (PM_2_38 q (disj p p) p) (Derives.taut p)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) contractLeft) regroup

/-- Vol. I p. 111, ∗2·41. Assoc at q,p,q exchanges the first two
    alternatives. Sum now contracts on the right with p fixed. -/
theorem Principia.PM_2_41 (p q : Formula) :
    Derives (imp (disj q (disj p q)) (disj p q)) := by
  have exchange : Derives (imp (disj q (disj p q)) (disj p (disj q q))) :=
    Derives.assoc q p q
  have contractRight : Derives (imp (disj p (disj q q)) (disj p q)) :=
    Derives.mp (Derives.sum p (disj q q) q) (Derives.taut q)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) contractRight) exchange

-- With distinct atoms, reassociation cannot stand in for the printed exchange.
example : disj (disj (var 1) (var 0)) (var 1) ≠ disj (var 0) (disj (var 1) (var 1)) := by
  intro h
  cases h

/-- Vol. I p. 111, ∗2·42. Substitute ¬p for p in ∗2·4 and fold ∗1·01. -/
theorem Principia.PM_2_42 (p q : Formula) :
    Derives (imp (disj (neg p) (imp p q)) (imp p q)) := PM_2_4 (neg p) q

/-- Vol. I p. 111, ∗2·43. One more fold of ∗1·01 in the antecedent. -/
theorem Principia.PM_2_43 (p q : Formula) :
    Derives (imp (imp p (imp p q)) (imp p q)) := PM_2_42 p q

/-- Vol. I p. 111. Transp here takes the direction of ∗2·16. -/
theorem Principia.PM_2_45 (p q : Formula) :
    Derives (imp (neg (disj p q)) (neg p)) :=
  Derives.mp (PM_2_16 p (disj p q)) (PM_2_2 p q)

/-- ∗2·46 uses Add directly, so the projection now ends with ¬q. -/
theorem Principia.PM_2_46 (p q : Formula) :
    Derives (imp (neg (disj p q)) (neg q)) :=
  Derives.mp (PM_2_16 q (disj p q)) (Derives.add p q)

/-- Vol. I p. 112. Insert ¬p only in ∗2·2 before composing with ∗2·45. -/
theorem Principia.PM_2_47 (p q : Formula) :
    Derives (imp (neg (disj p q)) (disj (neg p) q)) := by
  have step : Derives (imp (neg p) (disj (neg p) q)) := PM_2_2 (neg p) q
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) step) (PM_2_45 p q)

/-- ∗2·48 starts with the other projection and substitutes ¬q in Add. -/
theorem Principia.PM_2_48 (p q : Formula) :
    Derives (imp (neg (disj p q)) (disj p (neg q))) := by
  have step : Derives (imp (neg q) (disj p (neg q))) := Derives.add p (neg q)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) step) (PM_2_46 p q)

/-- ∗2·49 returns to ∗2·45 and substitutes both arguments of ∗2·2. -/
theorem Principia.PM_2_49 (p q : Formula) :
    Derives (imp (neg (disj p q)) (disj (neg p) (neg q))) := by
  have step : Derives (imp (neg p) (disj (neg p) (neg q))) := PM_2_2 (neg p) (neg q)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) step) (PM_2_45 p q)

-- Expose the three consequents before folding implication by ∗1·01.
theorem Principia.PM_2_5 (p q : Formula) :
    Derives (imp (neg (imp p q)) (imp (neg p) q)) := by
  have h : Derives (imp (neg (disj (neg p) q)) (disj (neg (neg p)) q)) :=
    PM_2_47 (neg p) q
  exact h

theorem Principia.PM_2_51 (p q : Formula) :
    Derives (imp (neg (imp p q)) (imp p (neg q))) := by
  have h : Derives (imp (neg (disj (neg p) q)) (disj (neg p) (neg q))) :=
    PM_2_48 (neg p) q
  exact h

-- Both readings are derivable. They differ as syntax for every finite p.
example (p q : Formula) : imp (neg p) (neg q) ≠ imp p (neg q) := by
  have ne : ∀ a : Formula, neg a ≠ a := by
    intro p
    induction p with
    | var _ => intro h; cases h
    | disj _ _ _ _ => intro h; cases h
    | neg _ ih => intro h; exact ih (Formula.neg.inj h)
  intro h
  exact ne (neg p) (Formula.disj.inj h).1

theorem Principia.PM_2_52 (p q : Formula) :
    Derives (imp (neg (imp p q)) (imp (neg p) (neg q))) :=
  by
    have h : Derives (imp (neg (disj (neg p) q)) (disj (neg (neg p)) (neg q))) :=
      PM_2_49 (neg p) q
    exact h

-- Semantic audit of the isolated link in ∗2·521 (see the review in #43).
-- The valuation makes p false and q true. This excludes an unrestricted
-- bridge from the short consequent, not the full implication of ∗2·51.
example : ¬ Derives (imp (imp (var 0) (neg (var 1))) (imp (var 1) (var 0))) := by
  intro d
  let v : Nat → Prop := fun i => i = 1
  have step := (Principia.bridge v _ _).mp (Principia.sound v d)
  have left : holds v (imp (var 0) (neg (var 1))) := by
    apply (Principia.bridge v _ _).mpr
    intro hp
    change (0 : Nat) = 1 at hp
    cases hp
  have bad := (Principia.bridge v _ _).mp (step left) (show holds v (var 1) from rfl)
  change (0 : Nat) = 1 at bad
  cases bad

/-- ∗2·521. The two negative arguments are required for this use of ∗2·17. -/
theorem Principia.PM_2_521 (p q : Formula) :
    Derives (imp (neg (imp p q)) (imp q p)) :=
  by
    have link : Derives (imp (imp (neg p) (neg q)) (imp q p)) := PM_2_17 q p
    exact Derives.mp (Derives.mp (PM_2_05 _ _ _) link) (PM_2_52 p q)

/-- ∗2·53. Vol. I p. 112. ∗2·12 and ∗2·38 insert double negation before folding ∗1·01. -/
theorem Principia.PM_2_53 (p q : Formula) : Derives (imp (disj p q) (imp (neg p) q)) := by
  have step : Derives (imp (disj p q) (disj (neg (neg p)) q)) :=
    Derives.mp (PM_2_38 q p (neg (neg p))) (PM_2_12 p)
  exact step

/-- ∗2·54. ∗2·14 reverses the double negation step with q still fixed. -/
theorem Principia.PM_2_54 (p q : Formula) : Derives (imp (imp (neg p) q) (disj p q)) :=
  Derives.mp (PM_2_38 q (neg (neg p)) p) (PM_2_14 p)

/-- ∗2·55. Comm exchanges the hypotheses of ∗2·53. -/
theorem Principia.PM_2_55 (p q : Formula) : Derives (imp (neg p) (imp (disj p q) q)) :=
  Derives.mp (PM_2_04 (disj p q) (neg p) q) (PM_2_53 p q)

/-- ∗2·56. Use ∗2·55 with q,p. Supply Syll to carry Perm under the hypothesis ¬q. -/
theorem Principia.PM_2_56 (p q : Formula) : Derives (imp (neg q) (imp (disj p q) p)) := by
  have pre : Derives (imp (imp (disj q p) p) (imp (disj p q) p)) :=
    Derives.mp (PM_2_06 (disj p q) (disj q p) p) (Derives.perm p q)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) pre) (PM_2_55 q p)

/-- ∗2·6. Keep the two numbered lines separate until the final Syll. -/
theorem Principia.PM_2_6 (p q : Formula) :
    Derives (imp (imp (neg p) q) (imp (imp p q) q)) := by
  have l1 : Derives (imp (imp (neg p) q) (imp (disj (neg p) q) (disj q q))) :=
    PM_2_38 q (neg p) q
  have l2 : Derives (imp (imp (disj (neg p) q) (disj q q)) (imp (disj (neg p) q) q)) :=
    Derives.mp (PM_2_05 (disj (neg p) q) (disj q q) q) (Derives.taut q)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) l2) l1

/-- ∗2·61. Comm reverses the two hypotheses of ∗2·6. -/
theorem Principia.PM_2_61 (p q : Formula) :
    Derives (imp (imp p q) (imp (imp (neg p) q) q)) :=
  Derives.mp (PM_2_04 (imp (neg p) q) (imp p q) q) (PM_2_6 p q)

/-- ∗2·62. The middle formula of Syll is ¬p ⊃ q. -/
theorem Principia.PM_2_62 (p q : Formula) :
    Derives (imp (disj p q) (imp (imp p q) q)) :=
  Derives.mp (Derives.mp (PM_2_05 (disj p q) (imp (neg p) q) (imp (imp p q) q))
    (PM_2_6 p q)) (PM_2_53 p q)

/-- ∗2·621. Comm interchanges the premises of ∗2·62. -/
theorem Principia.PM_2_621 (p q : Formula) :
    Derives (imp (imp p q) (imp (disj p q) q)) :=
  Derives.mp (PM_2_04 (disj p q) (imp p q) q) (PM_2_62 p q)

/-- ∗2·63. Expand the inner implication of ∗2·62 by ∗1·01. -/
theorem Principia.PM_2_63 (p q : Formula) :
    Derives (imp (disj p q) (imp (disj (neg p) q) q)) :=
  PM_2_62 p q

/-- ∗2·64. After ∗2·63 with q,p, Perm restores both disjunctions. The order is editorial. -/
theorem Principia.PM_2_64 (p q : Formula) :
    Derives (imp (disj p q) (imp (disj p (neg q)) p)) := by
  have outerStep : Derives (imp (disj p q) (imp (disj (neg q) p) p)) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_63 q p)) (Derives.perm p q)
  have innerStep : Derives (imp (imp (disj (neg q) p) p) (imp (disj p (neg q)) p)) :=
    Derives.mp (PM_2_06 _ _ p) (Derives.perm p (neg q))
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) innerStep) outerStep

-- Alternate order. This example adds no historical theorem.
example (p q : Formula) : Derives (imp (disj p q) (imp (disj p (neg q)) p)) := by
  have pre := Derives.mp (PM_2_06 _ _ p) (Derives.perm p (neg q))
  have innerFirst : Derives (imp (disj q p) (imp (disj p (neg q)) p)) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) pre) (PM_2_63 q p)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) innerFirst) (Derives.perm p q)

/-- ∗2·65. Substitute ¬p for p in both disjunctions and fold ∗1·01. -/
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

/-- Vol. I, p. 113. In (1) the antecedent ¬p ∨ q of the inner
    implication in ∗2·67[¬p/p] is definitionally p ⊃ q. -/
theorem Principia.PM_2_68 (p q : Formula) :
    Derives (imp (imp (imp p q) q) (disj p q)) :=
  by
    have line1 : Derives (imp (imp (imp p q) q) (imp (neg p) q)) :=
      PM_2_67 (neg p) q
    exact Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_54 p q)) line1

/-- ∗2·69. The two compositions expand the bracketed chain.
    Perm acts on the consequent of ∗2·68 before ∗2·62[q,p/p,q]. -/
theorem Principia.PM_2_69 (p q : Formula) :
    Derives (imp (imp (imp p q) q) (imp (imp q p) p)) :=
  by
    have exchanged : Derives (imp (imp (imp p q) q) (disj q p)) :=
      Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.perm p q)) (PM_2_68 p q)
    exact Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_62 q p)) exchanged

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

-- Comparison only. With left grouping, ∗2·38 transports Perm across
-- the final disjunct directly. Keep the cited Assoc in the named proof.
example (p q r : Formula) :
    Derives (imp (imp q p) (imp (disj (disj p q) r) (disj p r))) := by
  have swap : Derives (imp (disj (disj p q) r) (disj (disj q p) r)) :=
    Derives.mp (PM_2_38 r (disj p q) (disj q p)) (Derives.perm p q)
  have pre := Derives.mp (PM_2_06 _ _ (disj p r)) swap
  exact Derives.mp (Derives.mp (PM_2_05 (imp q p) _ _) pre) (PM_2_73 q p r)

#print axioms Principia.PM_2_74

/-- Vol. I, ∗2·75, p. 113. The bracket cites ∗2·74[¬q/q], ∗2·53 and
    ∗2·31. The first needs ¬q ⊃ p, whereas ∗2·53 at p,q gives ¬p ⊃ q.
    Supply Perm as in the nearby ∗2·8. The bracket leaves this choice open. -/
theorem Principia.PM_2_75 (p q r : Formula) :
    Derives (imp (disj p q) (imp (disj p (imp q r)) (disj p r))) := by
  have h : Derives (imp (disj p q) (imp (neg q) p)) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_53 q p)) (Derives.perm p q)
  have k : Derives (imp (disj p q) (imp (disj (disj p (neg q)) r) (disj p r))) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_74 p (neg q) r)) h
  have pre := Derives.mp (PM_2_06 _ _ (disj p r)) (PM_2_31 p (neg q) r)
  exact Derives.mp (Derives.mp (PM_2_05 (disj p q) _ _) pre) k

-- Comparison. Use ∗2·53 in the original order and apply ∗2·15
-- to its consequent. This supplies the same premise after ∗2·53.
example (p q r : Formula) :
    Derives (imp (disj p q) (imp (disj p (imp q r)) (disj p r))) := by
  have h : Derives (imp (disj p q) (imp (neg q) p)) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_15 p q)) (PM_2_53 p q)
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
  have h : Derives (imp (disj q r) (imp (neg r) q)) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_53 r q)) (Derives.perm q r)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_38 s (neg r) q)) h

/-- Vol. I, ∗2·81, p. 113. Sum gives line (1). Apply Syll to ∗2·76 for line (2). -/
theorem Principia.PM_2_81 (p q r s : Formula) :
    Derives (imp (imp q (imp r s))
      (imp (disj p q) (imp (disj p r) (disj p s)))) := by
  have h : Derives (imp (imp q (imp r s)) (imp (disj p q) (disj p (imp r s)))) :=
    Derives.sum p q (imp r s)
  have k : Derives (imp (imp (disj p q) (disj p (imp r s)))
      (imp (disj p q) (imp (disj p r) (disj p s)))) :=
    Derives.mp (PM_2_05 (disj p q) _ _) (PM_2_76 p r s)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) k) h

/-- Vol. I, ∗2·82, p. 113. The printed substitution gives right grouping.
    Use ∗2·32 on both premises and ∗2·31 on the conclusion for ∗2·33. -/
theorem Principia.PM_2_82 (p q r s : Formula) :
    Derives (imp (disj (disj p q) r)
      (imp (disj (disj p (neg r)) s) (disj (disj p q) s))) := by
  have h : Derives (imp (disj p (disj q r))
      (imp (disj p (disj (neg r) s)) (disj p (disj q s)))) :=
    Derives.mp (PM_2_81 p (disj q r) (disj (neg r) s) (disj q s)) (PM_2_8 q r s)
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
  have h : Derives (imp (disj (disj (neg p) (neg q)) r)
      (imp (disj (disj (neg p) (neg r)) s) (disj (disj (neg p) (neg q)) s))) :=
    PM_2_82 (neg p) (neg q) r s
  have a := Derives.mp (Derives.mp (PM_2_05 _ _ _) h) (PM_2_31 (neg p) (neg q) r)
  have b := Derives.mp (PM_2_06 _ _ (disj (disj (neg p) (neg q)) s)) (PM_2_31 (neg p) (neg r) s)
  have c := Derives.mp (Derives.mp (PM_2_05 _ _ _) b) a
  have d := Derives.mp (PM_2_05 (imp p (imp r s)) _ _) (PM_2_32 (neg p) (neg q) s)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) d) c

-- Comparison for ∗2·83. Specialize the intermediate, right-grouped
-- result of ∗2·82 before applying the ∗2·33 convention. All three
-- occurrences then unfold directly. The named proof keeps the ∗2·82 citation.
example (p q r s : Formula) :
    Derives (imp (imp p (imp q r)) (imp (imp p (imp r s)) (imp p (imp q s)))) :=
  Derives.mp (PM_2_81 (neg p) (imp q r) (imp r s) (imp q s)) (PM_2_8 (neg q) r s)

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
  -- The printed [(1).∗2·83] leaves the lift implicit. With ¬p as
  -- common antecedent, ∗2·83 needs ¬p ⊃ (b ⊃ (q ⊃ r)), not (1) alone.
  have k : Derives (imp (neg p) (imp b (imp q r))) :=
    Derives.mp (Derives.add (neg (neg p)) (imp b (imp q r))) line1
  have step : Derives (imp (imp (neg p) (imp b (imp q r)))
      (imp (neg p) (imp a (imp q r)))) :=
    Derives.mp (PM_2_83 (neg p) a b (imp q r)) h
  have line2 : Derives (imp (neg p) (imp a (imp q r))) := Derives.mp step k
  have comm : Derives (imp a (imp (neg p) (imp q r))) :=
    Derives.mp (PM_2_04 _ _ _) line2
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_54 p (imp q r))) comm

-- Comparison for the inference to (2). With d = ¬p, a and b as
-- above and c = q ⊃ r, two uses of Syll suffice. This route bypasses
-- the printed ∗2·83 citation, so it stays separate from the numbered proof.
example (d a b c : Formula) (h : Derives (imp d (imp a b)))
    (line1 : Derives (imp b c)) : Derives (imp d (imp a c)) := by
  have post : Derives (imp (imp a b) (imp a c)) :=
    Derives.mp (PM_2_05 a b c) line1
  exact Derives.mp (Derives.mp (PM_2_05 d _ _) post) h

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

-- E-003. Keep the citation issue separate from the repeated ψ in
-- the Gutenberg demonstration. The repeated product fits the target
-- as a formula exactly when the two arguments coincide.
example (p q : Formula) : PM_3_01 p q = PM_3_01 q q ↔ p = q := by
  constructor
  · intro h
    exact Formula.neg.inj (Formula.disj.inj (Formula.neg.inj h)).1
  · intro h
    cases h
    rfl

-- Both inputs are asserted and have distinct syntax. A diagonal test
-- alone would fail to distinguish the two transcriptions.
example (p : Formula) :
    Derives (PM_3_01 (imp p p) (disj p (neg p))) ∧
    PM_3_01 (imp p p) (disj p (neg p)) ≠ PM_3_01 (disj p (neg p)) (disj p (neg p)) := by
  refine ⟨PM_3_03 _ _ (PM_2_08 p) (PM_2_11 p), ?_⟩
  intro h
  have e : neg p = p := (Formula.disj.inj
    (Formula.neg.inj (Formula.disj.inj (Formula.neg.inj h)).1)).1
  clear h
  induction p with
  | var => cases e
  | disj => cases e
  | neg a ih => exact ih (Formula.neg.inj e)

#print axioms Principia.PM_3_01
#print axioms Principia.PM_3_02
#print axioms Principia.PM_3_03

/-! ## ∗3 · The logical product of two propositions, pp. 116–119

`PM_3_01 p q` is the printed p.q. The statements of ∗3·1 and ∗3·11 display
its expansion on one side. "Syll" steps are ∗2·05 or ∗2·06; PM's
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

-- Check the direction of both Transp readings independently. On
-- unfolding ∗3·01, ∗3·13 eliminates a double negation and ∗3·14
-- introduces it. The numbered proofs retain ∗3·11 and ∗3·1 respectively.
example (p q : Formula) :
    Derives (imp (neg (PM_3_01 p q)) (disj (neg p) (neg q))) ∧
    Derives (imp (disj (neg p) (neg q)) (neg (PM_3_01 p q))) :=
  ⟨PM_2_14 (disj (neg p) (neg q)), PM_2_12 (disj (neg p) (neg q))⟩

/-- Vol. I, ∗3·2, p. 116. ∗3·12 regrouped by ∗2·32 and read through ∗1·01. -/
theorem Principia.PM_3_2 (p q : Formula) :
    Derives (imp p (imp q (PM_3_01 p q))) :=
  Derives.mp (PM_2_32 (neg p) (neg q) (PM_3_01 p q)) (PM_3_12 p q)

-- Recover the *form* of ∗3·03 from the later ∗3·2 by detaching
-- twice. This comparison cannot supply a historical premise at ∗3·03.
example (p q : Formula) (hp : Derives p) (hq : Derives q) :
    Derives (PM_3_01 p q) :=
  Derives.mp (Derives.mp (PM_3_2 p q) hp) hq

/-- Vol. I, ∗3·21, p. 116. Comm (∗2·04) on ∗3·2. -/
theorem Principia.PM_3_21 (p q : Formula) :
    Derives (imp q (imp p (PM_3_01 p q))) :=
  Derives.mp (PM_2_04 p q (PM_3_01 p q)) (PM_3_2 p q)

/-- Vol. I, ∗3·22, p. 116. ∗3·13, Perm and ∗3·14 give ¬(q.p) ⊃ ¬(p.q); Transp (∗2·17). -/
theorem Principia.PM_3_22 (p q : Formula) :
    Derives (imp (PM_3_01 p q) (PM_3_01 q p)) := by
  have exchanged : Derives (imp (neg (PM_3_01 q p)) (disj (neg p) (neg q))) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (Derives.perm (neg q) (neg p))) (PM_3_13 q p)
  -- The printed (1) ends after ∗3·14. Transp then reverses the products.
  have line1 : Derives (imp (neg (PM_3_01 q p)) (neg (PM_3_01 p q))) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_3_14 p q)) exchanged
  exact Derives.mp (PM_2_17 (PM_3_01 p q) (PM_3_01 q p)) line1

-- Ledger comparison for ∗3·22(1), pp. 103, 108 and 116. Transp
-- names a family. The ledger's ∗2·03 is the first step inside ∗2·17.
-- Check its actual output before using ∗2·14 and Syll.
example (p q : Formula)
    (line1 : Derives (imp (neg (PM_3_01 q p)) (neg (PM_3_01 p q)))) :
    Derives (imp (PM_3_01 p q) (PM_3_01 q p)) := by
  let a := PM_3_01 p q
  let b := PM_3_01 q p
  have via03 : Derives (imp a (neg (neg b))) :=
    Derives.mp (PM_2_03 (neg b) a) line1
  fail_if_success exact via03
  have finish : Derives (imp (imp a (neg (neg b))) (imp a b)) :=
    Derives.mp (PM_2_05 a (neg (neg b)) b) (PM_2_14 b)
  exact Derives.mp finish via03

-- Comparison. Unfold both products and contrapose Perm directly.
-- This bypasses the cited ∗3·13 and ∗3·14 and does not replace them.
example (p q : Formula) : Derives (imp (PM_3_01 p q) (PM_3_01 q p)) :=
  Derives.mp (PM_2_16 (disj (neg q) (neg p)) (disj (neg p) (neg q)))
    (Derives.perm (neg q) (neg p))

/-- Vol. I, ∗3·24, p. 117. Law of contradiction: ∗2·11 at ¬p, then ∗3·14 with q := ¬p. -/
theorem Principia.PM_3_24 (p : Formula) : Derives (neg (PM_3_01 p (neg p))) :=
  Derives.mp (PM_3_14 p (neg p)) (PM_2_11 (neg p))

/-- Vol. I, ∗3·26 (Simp), p. 117. ∗2·02, ∗2·31 and ∗2·53, then ∗3·01. -/
theorem Principia.PM_3_26 (p q : Formula) : Derives (imp (PM_3_01 p q) p) := by
  have line1 : Derives (imp p (imp q p)) := PM_2_02 q p
  have expanded : Derives (disj (neg p) (disj (neg q) p)) := line1
  have grouped : Derives (disj (disj (neg p) (neg q)) p) :=
    Derives.mp (PM_2_31 (neg p) (neg q) p) expanded
  -- Printed (2) includes ∗2·53. Only the fold by ∗3·01 remains.
  have line2 : Derives (imp (neg (disj (neg p) (neg q))) p) :=
    Derives.mp (PM_2_53 (disj (neg p) (neg q)) p) grouped
  exact line2

/-- Vol. I, ∗3·27 (Simp), p. 117. ∗3·22, ∗3·26 and Syll. -/
theorem Principia.PM_3_27 (p q : Formula) : Derives (imp (PM_3_01 p q) q) :=
  Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_3_26 q p)) (PM_3_22 p q)

-- Comparison for ∗3·27. Project the second factor directly from
-- excluded middle, without the product exchange used in the book.
example (p q : Formula) : Derives (imp (PM_3_01 p q) q) := by
  have expanded : Derives (disj (neg p) (disj (neg q) q)) :=
    Derives.mp (Derives.add (neg p) (disj (neg q) q)) (PM_2_1 q)
  have grouped := Derives.mp (PM_2_31 (neg p) (neg q) q) expanded
  exact Derives.mp (PM_2_53 (disj (neg p) (neg q)) q) grouped

/-- Vol. I, ∗3·3 (Exp), p. 117. Follows the printed demonstration: Id with ∗3·01 (1),
    ∗2·15 (2), Syll on (1) and (2), Id with ∗1·01 and Comm (∗2·04), then Transp (∗2·17)
    carried under p by Syll. Both printed identity steps are kept. (CL-114: this term is
    stack 1's (#20); stack 2's #83 docstring described the earlier main-branch term.) -/
theorem Principia.PM_3_3 (p q r : Formula) :
    Derives (imp (imp (PM_3_01 p q) r) (imp p (imp q r))) := by
  let h := imp (PM_3_01 p q) r
  let d := disj (neg p) (neg q)
  -- Id with ∗3·01, then Transp
  have start : Derives (imp h (imp (neg d) r)) := PM_2_08 h
  have trans := Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_2_15 d r)) start
  -- Id with ∗1·01, then Comm
  have rewriteImp : Derives (imp (imp (neg r) d) (imp (neg r) (imp p (neg q)))) :=
    PM_2_08 (imp (neg r) d)
  have mid := Derives.mp (Derives.mp (PM_2_05 h _ _) rewriteImp) trans
  have comm := Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_2_04 (neg r) p (neg q))) mid
  have t := Derives.mp (PM_2_05 p _ _) (PM_2_17 q r)
  exact Derives.mp (Derives.mp (PM_2_05 h _ _) t) comm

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

-- Both ledger rows list ∗2·05. Importation preserves the order of
-- its arguments. Test both mismatches only after the inputs elaborate.
example (p q r : Formula) :
    Derives (imp (PM_3_01 (imp p q) (imp q r)) (imp p r)) ∧
    Derives (imp (PM_3_01 (imp q r) (imp p q)) (imp p r)) := by
  let a := imp p q
  let b := imp q r
  let c := imp p r
  have ba : Derives (imp b (imp a c)) := PM_2_05 p q r
  have ab : Derives (imp a (imp b c)) := Derives.mp (PM_2_04 b a c) ba
  have left := Derives.mp (PM_3_31 a b c) ab
  have right := Derives.mp (PM_3_31 b a c) ba
  constructor
  · fail_if_success exact right
    exact left
  · fail_if_success exact left
    exact right

-- Alternatively exchange the product after importing ∗2·05.
-- This uses ∗3·22 rather than Comm and adds no numbered theorem.
example (p q r : Formula) :
    Derives (imp (PM_3_01 (imp p q) (imp q r)) (imp p r)) := by
  have swapped := PM_3_22 (imp p q) (imp q r)
  have imported := Derives.mp (PM_3_31 (imp q r) (imp p q) (imp p r)) (PM_2_05 p q r)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) imported) swapped

/-- Vol. I, ∗3·35 (Ass), p. 118. Imp on ∗2·27. -/
theorem Principia.PM_3_35 (p q : Formula) :
    Derives (imp (PM_3_01 p (imp p q)) q) :=
  Derives.mp (PM_3_31 p (imp p q) q) (PM_2_27 p q)

/-- Vol. I, ∗3·37 (Transp), p. 118. Transp (∗2·16) lifted under p by Syll, between Exp and Imp. -/
theorem Principia.PM_3_37 (p q r : Formula) :
    Derives (imp (imp (PM_3_01 p q) r) (imp (PM_3_01 p (neg r)) (neg q))) := by
  have transp : Derives (imp (imp q r) (imp (neg r) (neg q))) := PM_2_16 q r
  -- (1) Syll carries Transp under the common hypothesis p.
  have line1 : Derives (imp (imp p (imp q r)) (imp p (imp (neg r) (neg q)))) :=
    Derives.mp (PM_2_05 p _ _) transp
  -- (2) Exp and (3) Imp are separate premises of the final Syll.
  have line2 : Derives (imp (imp (PM_3_01 p q) r) (imp p (imp q r))) :=
    PM_3_3 p q r
  have line3 : Derives (imp (imp p (imp (neg r) (neg q)))
      (imp (PM_3_01 p (neg r)) (neg q))) := PM_3_31 p (neg r) (neg q)
  -- (2), (1), (3). The intermediate association is editorial.
  have first := Derives.mp (Derives.mp (PM_2_05 _ _ _) line1) line2
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) line3) first

-- Ledger comparison. ∗2·03 at q, ¬r requires q ⊃ ¬¬r.
-- Test that this extra premise cannot be omitted, then expand ∗2·16.
example (q r : Formula) : Derives (imp (imp q r) (imp (neg r) (neg q))) := by
  have via03 : Derives (imp (imp q (neg (neg r))) (imp (neg r) (neg q))) :=
    PM_2_03 q (neg r)
  fail_if_success exact via03
  have lift := Derives.mp (PM_2_05 q r (neg (neg r))) (PM_2_12 r)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) via03) lift

/-- Vol. I, ∗3·4, p. 118. Transp on ∗2·51. The form that applies is ∗2·15. -/
theorem Principia.PM_3_4 (p q : Formula) : Derives (imp (PM_3_01 p q) (imp p q)) :=
  Derives.mp (PM_2_15 (imp p q) (imp p (neg q))) (PM_2_51 p q)

-- ∗3·4. Expand the imported ∗2·03 route alongside the direct ∗2·15.
-- The input is ¬A ⊃ B. Both B and A need a double-negation step.
example (p q : Formula) : Derives (imp (PM_3_01 p q) (imp p q)) := by
  let a := imp p q
  let b := imp p (neg q)
  have premise : Derives (imp (neg a) b) := PM_2_51 p q
  have lifted : Derives (imp (neg a) (neg (neg b))) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_12 b)) premise
  have mid : Derives (imp (neg b) (neg (neg a))) :=
    Derives.mp (PM_2_03 (neg a) (neg b)) lifted
  fail_if_success exact mid
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_14 a)) mid

/-- Vol. I, ∗3·41, p. 118. ∗3·26 and Syll (∗2·06). -/
theorem Principia.PM_3_41 (p q r : Formula) :
    Derives (imp (imp p r) (imp (PM_3_01 p q) r)) :=
  Derives.mp (PM_2_06 (PM_3_01 p q) p r) (PM_3_26 p q)

/-- Vol. I, ∗3·42, p. 118. ∗3·27 and Syll (∗2·06). -/
theorem Principia.PM_3_42 (p q r : Formula) :
    Derives (imp (imp q r) (imp (PM_3_01 p q) r)) :=
  Derives.mp (PM_2_06 (PM_3_01 p q) q r) (PM_3_27 p q)

-- ∗3·41–42. The ledger records ∗2·05. Comm puts the projection
-- first so that it can be detached without assuming the other premise.
example (p q r : Formula) :
    Derives (imp (imp p r) (imp (PM_3_01 p q) r)) ∧
    Derives (imp (imp q r) (imp (PM_3_01 p q) r)) := by
  let a := PM_3_01 p q
  have project (s : Formula) (h : Derives (imp a s)) :
      Derives (imp (imp s r) (imp a r)) := by
    have raw := PM_2_05 a s r
    have ordered := Derives.mp (PM_2_04 (imp s r) (imp a s) (imp a r)) raw
    exact Derives.mp ordered h
  exact ⟨project p (PM_3_26 p q), project q (PM_3_27 p q)⟩

/-- Vol. I, ∗3·43 (Comp), p. 118. ∗3·2 lifted by Syll, ∗2·77 and Imp. -/
theorem Principia.PM_3_43 (p q r : Formula) :
    Derives (imp (PM_3_01 (imp p q) (imp p r)) (imp p (PM_3_01 q r))) := by
  -- Printed (1) is ∗3·2 alone. Syll begins the next inference.
  have line1 : Derives (imp q (imp r (PM_3_01 q r))) := PM_3_2 q r
  have syllStep43 : Derives (imp (imp p q) (imp p (imp r (PM_3_01 q r)))) :=
    Derives.mp (PM_2_05 p _ _) line1
  -- (2) ends after the instance of ∗2·77, before Imp.
  have line2 : Derives (imp (imp p q) (imp (imp p r) (imp p (PM_3_01 q r)))) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_77 p r (PM_3_01 q r))) syllStep43
  exact Derives.mp (PM_3_31 (imp p q) (imp p r) (imp p (PM_3_01 q r))) line2

/-- Vol. I, ∗3·44, p. 118. Preserve both numbered lines before ∗2·53. -/
theorem Principia.PM_3_44 (p q r : Formula) :
    Derives (imp (PM_3_01 (imp q p) (imp r p)) (imp (disj q r) p)) := by
  let a := imp (neg q) r
  let b := imp r p
  let c := imp q p
  let h := PM_3_01 c b
  -- Line (1): express Syll on a product, then ∗2·6.
  have syllProd := Derives.mp (PM_3_31 a b (imp (neg q) p)) (PM_2_06 (neg q) r p)
  have l1 : Derives (imp (PM_3_01 a b) (imp c p)) :=
    Derives.mp (Derives.mp (PM_2_05 _ _ _) (PM_2_6 q p)) syllProd
  -- Line (2): Exp, then Comm and Imp under a.
  have expLine := Derives.mp (PM_3_3 a b (imp c p)) l1
  have swap := Derives.mp (Derives.mp (PM_2_05 a _ _) (PM_2_04 b c p)) expLine
  have l2 : Derives (imp a (imp h p)) :=
    Derives.mp (Derives.mp (PM_2_05 a _ _) (PM_3_31 c b p)) swap
  -- Comm, then precompose with ∗2·53.
  have comm := Derives.mp (PM_2_04 a h p) l2
  have pre := Derives.mp (PM_2_06 (disj q r) a p) (PM_2_53 q r)
  exact Derives.mp (Derives.mp (PM_2_05 h _ _) pre) comm

/-- Vol. I, ∗3·45 (Fact), p. 119. Syll at ¬r, Transp, then Id. -/
theorem Principia.PM_3_45 (p q r : Formula) :
    Derives (imp (imp p q) (imp (PM_3_01 p r) (PM_3_01 q r))) := by
  let a := imp p q
  let b := imp (PM_3_01 p r) (PM_3_01 q r)
  have l1 := PM_2_06 p q (neg r)
  have l2 := PM_2_16 (imp q (neg r)) (imp p (neg r))
  have l3 : Derives (imp a b) := Derives.mp (Derives.mp (PM_2_05 a _ _) l2) l1
  -- The two definitions make the final rewrite an instance of identity.
  exact Derives.mp (Derives.mp (PM_2_05 a b b) (PM_2_08 b)) l3

/-- Vol. I, ∗3·47, p. 119. Join lines (1) and (2) by ∗3·03.
    Imp (∗3·31) adapts the curried ∗2·83 to the resulting product. -/
theorem Principia.PM_3_47 (p q r s : Formula) :
    Derives (imp (PM_3_01 (imp p r) (imp q s)) (imp (PM_3_01 p q) (PM_3_01 r s))) := by
  let h := PM_3_01 (imp p r) (imp q s)
  let a := PM_3_01 p q
  let b := PM_3_01 q r
  let c := PM_3_01 r s
  have left := Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_3_45 p r q)) (PM_3_26 (imp p r) (imp q s))
  have right := Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_3_45 q s r)) (PM_3_27 (imp p r) (imp q s))
  have l1 : Derives (imp h (imp a b)) :=
    Derives.mp (Derives.mp (PM_2_05 h _ _) (Derives.mp (PM_2_05 a _ _) (PM_3_22 r q))) left
  have l2 : Derives (imp h (imp b c)) :=
    Derives.mp (Derives.mp (PM_2_05 h _ _) (Derives.mp (PM_2_05 b _ _) (PM_3_22 s r))) right
  have both := PM_3_03 _ _ l1 l2
  have join := Derives.mp (PM_3_31 _ _ _) (PM_2_83 h a b c)
  exact Derives.mp join both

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

/-! ## ∗4 · Equivalence and formal rules, pp. 120–127

`PM_4_01 p q` is the printed p ≡ q, a product of two implications. -/

/-- Vol. I, ∗4·01, p. 122. Equivalence is the product of two implications. -/
def Principia.PM_4_01 (p q : Formula) : Formula :=
  PM_3_01 (imp p q) (imp q p)

/-- Vol. I, ∗4·02, p. 122. p ≡ q ≡ r abbreviates p ≡ q . q ≡ r. -/
def Principia.PM_4_02 (p q r : Formula) : Formula :=
  PM_3_01 (PM_4_01 p q) (PM_4_01 q r)

/-! Derived rules used in ∗4. Each is a short derivation in the calculus, named here because
PM applies it without a number: composition by Syll, ∗3·03 with ∗3·43 (Comp) or ∗3·47, and
reading an asserted equivalence as either implication. They add no rule or axiom. -/

namespace Principia.Rule

/-- From ⊢ a ⊃ b and ⊢ b ⊃ c infer ⊢ a ⊃ c, by ∗2·05 and ∗1·11. -/
theorem syll {a b c : Formula} (h₁ : Derives (imp a b)) (h₂ : Derives (imp b c)) :
    Derives (imp a c) :=
  Derives.mp (Derives.mp (PM_2_05 a b c) h₂) h₁

/-- From ⊢ a infer ⊢ h ⊃ a, by ∗2·02. -/
theorem lift {h a : Formula} (ha : Derives a) : Derives (imp h a) :=
  Derives.mp (PM_2_02 h a) ha

/-- From ⊢ h ⊃ a and ⊢ h ⊃ b infer ⊢ h ⊃ a.b, by ∗3·03 and ∗3·43 (Comp). -/
theorem comp {h a b : Formula} (h₁ : Derives (imp h a)) (h₂ : Derives (imp h b)) :
    Derives (imp h (PM_3_01 a b)) :=
  Derives.mp (PM_3_43 h a b) (PM_3_03 _ _ h₁ h₂)

/-- From ⊢ a ⊃ c and ⊢ b ⊃ d infer ⊢ a.b ⊃ c.d, by ∗3·03 and ∗3·47. -/
theorem fact {a b c d : Formula} (h₁ : Derives (imp a c)) (h₂ : Derives (imp b d)) :
    Derives (imp (PM_3_01 a b) (PM_3_01 c d)) :=
  Derives.mp (PM_3_47 a b c d) (PM_3_03 _ _ h₁ h₂)

/-- From ⊢ a ⊃ b and ⊢ b ⊃ a infer ⊢ a ≡ b, by ∗3·03 and ∗4·01. -/
theorem eqv {a b : Formula} (h₁ : Derives (imp a b)) (h₂ : Derives (imp b a)) :
    Derives (PM_4_01 a b) :=
  PM_3_03 _ _ h₁ h₂

/-- From ⊢ a ≡ b infer ⊢ a ⊃ b, by ∗3·26. -/
theorem mp_of {a b : Formula} (h : Derives (PM_4_01 a b)) : Derives (imp a b) :=
  Derives.mp (PM_3_26 _ _) h

/-- From ⊢ a ≡ b infer ⊢ b ⊃ a, by ∗3·27. -/
theorem mpr_of {a b : Formula} (h : Derives (PM_4_01 a b)) : Derives (imp b a) :=
  Derives.mp (PM_3_27 _ _) h

/-- From ⊢ a ≡ b and ⊢ a infer ⊢ b. -/
theorem mpe {a b : Formula} (h : Derives (PM_4_01 a b)) (ha : Derives a) : Derives b :=
  Derives.mp (mp_of h) ha

/-- From ⊢ a′ ⊃ a and ⊢ b ⊃ b′ infer ⊢ (a ⊃ b) ⊃ (a′ ⊃ b′), by ∗2·06 and ∗2·05. -/
theorem impCongr {a a' b b' : Formula} (ha : Derives (imp a' a)) (hb : Derives (imp b b')) :
    Derives (imp (imp a b) (imp a' b')) :=
  syll (Derives.mp (PM_2_06 a' a b) ha) (Derives.mp (PM_2_05 a' b b') hb)

/-- From ⊢ a ⊃ a′ and ⊢ b ⊃ b′ infer ⊢ a ∨ b ⊃ a′ ∨ b′, by ∗2·38 and Sum. -/
theorem disjCongr {a a' b b' : Formula} (ha : Derives (imp a a')) (hb : Derives (imp b b')) :
    Derives (imp (disj a b) (disj a' b')) :=
  syll (Derives.mp (PM_2_38 b a a') ha) (Derives.mp (Derives.sum a' b b') hb)

/-- From ⊢ a ≡ a′ and ⊢ b ≡ b′ infer ⊢ ¬(a ∨ b) ≡ ¬(a′ ∨ b′): replacement of equivalents
    inside a negated disjunction, by disjCongr in each direction, Transp (∗2·16) and eqv. -/
theorem negDisjCongr {a a' b b' : Formula} (ha : Derives (PM_4_01 a a')) (hb : Derives (PM_4_01 b b')) :
    Derives (PM_4_01 (neg (disj a b)) (neg (disj a' b'))) :=
  eqv (Derives.mp (PM_2_16 _ _) (disjCongr (mpr_of ha) (mpr_of hb)))
    (Derives.mp (PM_2_16 _ _) (disjCongr (mp_of ha) (mp_of hb)))

end Principia.Rule

open Principia.Rule

/-- Vol. I, ∗4·1 (Transp), p. 122. ∗2·16 and ∗2·17. -/
theorem Principia.PM_4_1 (p q : Formula) :
    Derives (PM_4_01 (imp p q) (imp (neg q) (neg p))) :=
  eqv (PM_2_16 p q) (PM_2_17 p q)

/-- Vol. I, ∗4·11 (Transp), p. 122. ∗2·16 and ∗2·17 on each factor by ∗3·47; ∗3·22 reorders. -/
theorem Principia.PM_4_11 (p q : Formula) :
    Derives (PM_4_01 (PM_4_01 p q) (PM_4_01 (neg p) (neg q))) :=
  eqv (syll (fact (PM_2_16 p q) (PM_2_16 q p)) (PM_3_22 _ _))
    (syll (fact (PM_2_17 q p) (PM_2_17 p q)) (PM_3_22 _ _))

/-- Vol. I, ∗4·12, p. 122. ∗2·03 and ∗2·15 on each factor by ∗3·47. -/
theorem Principia.PM_4_12 (p q : Formula) :
    Derives (PM_4_01 (PM_4_01 p (neg q)) (PM_4_01 q (neg p))) :=
  eqv (fact (PM_2_03 p q) (PM_2_15 q p)) (fact (PM_2_03 q p) (PM_2_15 p q))

/-- Vol. I, ∗4·13, p. 122. Double negation: ∗2·12 and ∗2·14. -/
theorem Principia.PM_4_13 (p : Formula) : Derives (PM_4_01 p (neg (neg p))) :=
  eqv (PM_2_12 p) (PM_2_14 p)

/-- Vol. I, ∗4·14, p. 122. ∗3·37 each way; ∗4·13 removes the double negations. -/
theorem Principia.PM_4_14 (p q r : Formula) :
    Derives (PM_4_01 (imp (PM_3_01 p q) r) (imp (PM_3_01 p (neg r)) (neg q))) :=
  eqv (PM_3_37 p q r)
    (syll (PM_3_37 p (neg r) (neg q))
      (impCongr (fact (PM_2_08 p) (mp_of (PM_4_13 q))) (mpr_of (PM_4_13 r))))

/-- Vol. I, ∗4·15, p. 122. ∗4·14 with q, p and ∼r; ∗3·22 reorders the product and ∗4·13
    replaces ∼(∼r) by r, each way. -/
theorem Principia.PM_4_15 (p q r : Formula) :
    Derives (PM_4_01 (imp (PM_3_01 p q) (neg r)) (imp (PM_3_01 q r) (neg p))) :=
  eqv
    (syll (impCongr (PM_3_22 q p) (PM_2_08 (neg r)))
      (syll (mp_of (PM_4_14 q p (neg r)))
        (impCongr (fact (PM_2_08 q) (mp_of (PM_4_13 r))) (PM_2_08 (neg p)))))
    (syll (impCongr (fact (PM_2_08 q) (mpr_of (PM_4_13 r))) (PM_2_08 (neg p)))
      (syll (mpr_of (PM_4_14 q p (neg r)))
        (impCongr (PM_3_22 p q) (PM_2_08 (neg r)))))

/-- Vol. I, ∗4·2, p. 122. [Id.∗3·2]: ∗3·2 applied to ∗2·08 twice. -/
theorem Principia.PM_4_2 (p : Formula) : Derives (PM_4_01 p p) :=
  Derives.mp (Derives.mp (PM_3_2 (imp p p) (imp p p)) (PM_2_08 p)) (PM_2_08 p)

/-- Vol. I, ∗4·21, p. 122. ∗3·22 each way. -/
theorem Principia.PM_4_21 (p q : Formula) :
    Derives (PM_4_01 (PM_4_01 p q) (PM_4_01 q p)) :=
  eqv (PM_3_22 _ _) (PM_3_22 _ _)

/-- Vol. I, ∗4·22, p. 122. ∗3·26 and ∗3·27 extract the four implications; ∗2·83 chains
    them under the hypothesis; Comp (∗3·43) forms the product. -/
theorem Principia.PM_4_22 (p q r : Formula) :
    Derives (imp (PM_3_01 (PM_4_01 p q) (PM_4_01 q r)) (PM_4_01 p r)) := by
  let h := PM_3_01 (PM_4_01 p q) (PM_4_01 q r)
  have pq : Derives (imp h (imp p q)) := syll (PM_3_26 _ _) (PM_3_26 _ _)
  have qp : Derives (imp h (imp q p)) := syll (PM_3_26 _ _) (PM_3_27 _ _)
  have qr : Derives (imp h (imp q r)) := syll (PM_3_27 _ _) (PM_3_26 _ _)
  have rq : Derives (imp h (imp r q)) := syll (PM_3_27 _ _) (PM_3_27 _ _)
  have pr := Derives.mp (Derives.mp (PM_2_83 h p q r) pq) qr
  have rp := Derives.mp (Derives.mp (PM_2_83 h r q p) rq) qp
  exact comp pr rp

/-- Vol. I, ∗4·24, p. 123. ∗3·2 and ∗2·43 one way, ∗3·26 the other. -/
theorem Principia.PM_4_24 (p : Formula) : Derives (PM_4_01 p (PM_3_01 p p)) :=
  eqv (Derives.mp (PM_2_43 p (PM_3_01 p p)) (PM_3_2 p p)) (PM_3_26 p p)

/-- Vol. I, ∗4·25, p. 123. Add (∗1·3) and Taut (∗1·2). -/
theorem Principia.PM_4_25 (p : Formula) : Derives (PM_4_01 p (disj p p)) :=
  eqv (Derives.add p p) (Derives.taut p)

/-- Vol. I, ∗4·3, p. 123. ∗3·22 each way. -/
theorem Principia.PM_4_3 (p q : Formula) :
    Derives (PM_4_01 (PM_3_01 p q) (PM_3_01 q p)) :=
  eqv (PM_3_22 p q) (PM_3_22 q p)

/-- Vol. I, ∗4·31, p. 123. Perm (∗1·4) each way. -/
theorem Principia.PM_4_31 (p q : Formula) : Derives (PM_4_01 (disj p q) (disj q p)) :=
  eqv (Derives.perm p q) (Derives.perm q p)

/-- Vol. I, ∗4·32, p. 123. Follow ∗4·15 and the tacit ∗4·22. Expand the printed
    ∗4·12 step at implication level by applying ∗2·03 in both directions. -/
theorem Principia.PM_4_32 (p q r : Formula) :
    Derives (PM_4_01 (PM_3_01 (PM_3_01 p q) r) (PM_3_01 p (PM_3_01 q r))) := by
  let a := imp (PM_3_01 p q) (neg r)
  let b := imp (PM_3_01 q r) (neg p)
  let c := imp p (neg (PM_3_01 q r))
  have bc : Derives (PM_4_01 b c) :=
    eqv (PM_2_03 (PM_3_01 q r) p) (PM_2_03 p (PM_3_01 q r))
  have line1 := Derives.mp (PM_4_22 a b c) (PM_3_03 _ _ (PM_4_15 p q r) bc)
  exact Derives.mp (mp_of (PM_4_11 a c)) line1

/-- Vol. I, ∗4·33, p. 123. ∗2·32 and ∗2·31. -/
theorem Principia.PM_4_33 (p q r : Formula) :
    Derives (PM_4_01 (disj (disj p q) r) (disj p (disj q r))) :=
  eqv (PM_2_32 p q r) (PM_2_31 p q r)

/-- Vol. I, ∗4·34, p. 124. p.q.r abbreviates (p.q).r. -/
def Principia.PM_4_34 (p q r : Formula) : Formula :=
  PM_3_01 (PM_3_01 p q) r

/-- Vol. I, ∗4·36, p. 124. ∗3·45 on each factor by ∗3·47. -/
theorem Principia.PM_4_36 (p q r : Formula) :
    Derives (imp (PM_4_01 p q) (PM_4_01 (PM_3_01 p r) (PM_3_01 q r))) :=
  fact (PM_3_45 p q r) (PM_3_45 q p r)

/-- Vol. I, ∗4·37, p. 124. Sum, in the form ∗2·38, on each factor by ∗3·47. -/
theorem Principia.PM_4_37 (p q r : Formula) :
    Derives (imp (PM_4_01 p q) (PM_4_01 (disj p r) (disj q r))) :=
  fact (PM_2_38 r p q) (PM_2_38 r q p)

namespace Principia.Rule

/-- Regroup (a.b).(c.d) into (a.c).(b.d) for the two citations on p. 124.
    Only the middle factors change places. -/
theorem middleFactors (a b c d : Formula) :
    Derives (imp (PM_3_01 (PM_3_01 a b) (PM_3_01 c d))
                 (PM_3_01 (PM_3_01 a c) (PM_3_01 b d))) := by
  have swap := syll (mp_of (PM_4_32 a b c))
    (syll (fact (PM_2_08 a) (PM_3_22 b c)) (mpr_of (PM_4_32 a c b)))
  exact syll (mpr_of (PM_4_32 (PM_3_01 a b) c d))
    (syll (fact swap (PM_2_08 d)) (mp_of (PM_4_32 (PM_3_01 a c) b d)))

end Principia.Rule

/-- Vol. I, ∗4·38, p. 124. Pair the two forward and two reverse implications
    by ∗4·32 and ∗3·22, then use ∗3·47 in both directions. -/
theorem Principia.PM_4_38 (p q r s : Formula) :
    Derives (imp (PM_3_01 (PM_4_01 p r) (PM_4_01 q s)) (PM_4_01 (PM_3_01 p q) (PM_3_01 r s))) :=
  syll (middleFactors (imp p r) (imp r p) (imp q s) (imp s q))
    (fact (PM_3_47 p q r s) (PM_3_47 r s p q))

/-- Vol. I, ∗4·39, p. 124. Pair the two forward and two reverse implications
    by ∗4·32 and ∗3·22, then use ∗3·48 in both directions. -/
theorem Principia.PM_4_39 (p q r s : Formula) :
    Derives (imp (PM_3_01 (PM_4_01 p r) (PM_4_01 q s)) (PM_4_01 (disj p q) (disj r s))) :=
  syll (middleFactors (imp p r) (imp r p) (imp q s) (imp s q))
    (fact (PM_3_48 p q r s) (PM_3_48 r s p q))

/-- Vol. I, ∗4·4, p. 124. Distribution. One way: ∗3·2 twice, Comp, ∗3·48 and Imp (∗3·31).
    The other: Simp, Comp and ∗3·44. -/
theorem Principia.PM_4_4 (p q r : Formula) :
    Derives (PM_4_01 (PM_3_01 p (disj q r)) (disj (PM_3_01 p q) (PM_3_01 p r))) := by
  have fwd := Derives.mp (PM_3_31 p (disj q r) _)
    (syll (comp (PM_3_2 p q) (PM_3_2 p r)) (PM_3_48 q r (PM_3_01 p q) (PM_3_01 p r)))
  have hq : Derives (imp (PM_3_01 p q) (PM_3_01 p (disj q r))) :=
    comp (PM_3_26 p q) (syll (PM_3_27 p q) (PM_2_2 q r))
  have hr : Derives (imp (PM_3_01 p r) (PM_3_01 p (disj q r))) :=
    comp (PM_3_26 p r) (syll (PM_3_27 p r) (Derives.add q r))
  exact eqv fwd (Derives.mp (PM_3_44 _ _ _) (PM_3_03 _ _ hq hr))

/-- Vol. I, ∗4·41, p. 124. Distribution. One way: Sum with ∗3·26 and ∗3·27, then Comp.
    The other: ∗2·53 on each factor by ∗3·47, Comp (∗3·43) and ∗2·54. -/
theorem Principia.PM_4_41 (p q r : Formula) :
    Derives (PM_4_01 (disj p (PM_3_01 q r)) (PM_3_01 (disj p q) (disj p r))) := by
  have fwd := comp (Derives.mp (Derives.sum p (PM_3_01 q r) q) (PM_3_26 q r))
    (Derives.mp (Derives.sum p (PM_3_01 q r) r) (PM_3_27 q r))
  have bwd := syll (syll (fact (PM_2_53 p q) (PM_2_53 p r)) (PM_3_43 (neg p) q r))
    (PM_2_54 p (PM_3_01 q r))
  exact eqv fwd bwd

/-- Vol. I, ∗4·42, p. 124. ∗2·11 and ∗3·21 give p ⊃ p.(q ∨ ¬q); ∗4·4 distributes.
    ∗3·26 and ∗3·44 give the converse. -/
theorem Principia.PM_4_42 (p q : Formula) :
    Derives (PM_4_01 p (disj (PM_3_01 p q) (PM_3_01 p (neg q)))) := by
  have l1 := Derives.mp (PM_3_21 p (disj q (neg q))) (PM_2_11 q)
  have fwd := syll l1 (mp_of (PM_4_4 p q (neg q)))
  exact eqv fwd (Derives.mp (PM_3_44 _ _ _) (PM_3_03 _ _ (PM_3_26 p q) (PM_3_26 p (neg q))))

/-- Vol. I, ∗4·43, p. 125. ∗2·2 twice and Comp. For the converse, ∗2·53 on each factor by
    ∗3·47, Imp (∗3·31) on ∗2·65 at ¬p, and ∗2·14 to remove the double negation. -/
theorem Principia.PM_4_43 (p q : Formula) :
    Derives (PM_4_01 p (PM_3_01 (disj p q) (disj p (neg q)))) :=
  eqv (comp (PM_2_2 p q) (PM_2_2 p (neg q)))
    (syll (syll (fact (PM_2_53 p q) (PM_2_53 p (neg q)))
      (Derives.mp (PM_3_31 _ _ _) (PM_2_65 (neg p) q))) (PM_2_14 p))

/-- Vol. I, ∗4·44 (Absorption), p. 125. ∗2·2; for the converse ∗2·08, ∗3·26 and ∗3·44. -/
theorem Principia.PM_4_44 (p q : Formula) :
    Derives (PM_4_01 p (disj p (PM_3_01 p q))) :=
  eqv (PM_2_2 p (PM_3_01 p q))
    (Derives.mp (PM_3_44 p p (PM_3_01 p q)) (PM_3_03 _ _ (PM_2_08 p) (PM_3_26 p q)))

/-- Vol. I, ∗4·45 (Absorption), p. 125. ∗2·08 and ∗2·2 by Comp; ∗3·26. -/
theorem Principia.PM_4_45 (p q : Formula) :
    Derives (PM_4_01 p (PM_3_01 p (disj p q))) :=
  eqv (comp (PM_2_08 p) (PM_2_2 p q)) (PM_3_26 p (disj p q))

/-- Vol. I, ∗4·5 (De Morgan), p. 125. ∗4·2 read through ∗3·01. -/
theorem Principia.PM_4_5 (p q : Formula) :
    Derives (PM_4_01 (PM_3_01 p q) (neg (disj (neg p) (neg q)))) :=
  PM_4_2 (neg (disj (neg p) (neg q)))

/-- Vol. I, ∗4·51 (De Morgan), p. 125. ∗4·12 on ∗4·5; ∗4·21 turns the result round. -/
theorem Principia.PM_4_51 (p q : Formula) :
    Derives (PM_4_01 (neg (PM_3_01 p q)) (disj (neg p) (neg q))) :=
  mpe (PM_4_21 _ _) (mpe (PM_4_12 (PM_3_01 p q) (disj (neg p) (neg q))) (PM_4_5 p q))

/-- Vol. I, ∗4·52, p. 125. ∗4·5 with ¬q for q; ∗4·13 replaces ¬¬q by q; ∗4·22 chains. -/
theorem Principia.PM_4_52 (p q : Formula) :
    Derives (PM_4_01 (PM_3_01 p (neg q)) (neg (disj (neg p) q))) :=
  Derives.mp (PM_4_22 _ _ _) (PM_3_03 _ _ (PM_4_5 p (neg q))
    (negDisjCongr (PM_4_2 (neg p)) (mpe (PM_4_21 _ _) (PM_4_13 q))))

/-- Vol. I, ∗4·53, p. 125. ∗4·12 on ∗4·52, then ∗4·21. -/
theorem Principia.PM_4_53 (p q : Formula) :
    Derives (PM_4_01 (neg (PM_3_01 p (neg q))) (disj (neg p) q)) :=
  mpe (PM_4_21 _ _) (mpe (PM_4_12 (PM_3_01 p (neg q)) (disj (neg p) q)) (PM_4_52 p q))

/-- Vol. I, ∗4·54, p. 125. ∗4·5 with ¬p for p; ∗4·13 replaces ¬¬p by p; ∗4·22 chains. -/
theorem Principia.PM_4_54 (p q : Formula) :
    Derives (PM_4_01 (PM_3_01 (neg p) q) (neg (disj p (neg q)))) :=
  Derives.mp (PM_4_22 _ _ _) (PM_3_03 _ _ (PM_4_5 (neg p) q)
    (negDisjCongr (mpe (PM_4_21 _ _) (PM_4_13 p)) (PM_4_2 (neg q))))

/-- Vol. I, ∗4·55, p. 125. ∗4·12 on ∗4·54, then ∗4·21. -/
theorem Principia.PM_4_55 (p q : Formula) :
    Derives (PM_4_01 (neg (PM_3_01 (neg p) q)) (disj p (neg q))) :=
  mpe (PM_4_21 _ _) (mpe (PM_4_12 (PM_3_01 (neg p) q) (disj p (neg q))) (PM_4_54 p q))

/-- Vol. I, ∗4·56, p. 125. ∗4·54 with ¬q for q; ∗4·13 replaces ¬¬q by q; ∗4·22 chains. -/
theorem Principia.PM_4_56 (p q : Formula) :
    Derives (PM_4_01 (PM_3_01 (neg p) (neg q)) (neg (disj p q))) :=
  Derives.mp (PM_4_22 _ _ _) (PM_3_03 _ _ (PM_4_54 p (neg q))
    (negDisjCongr (PM_4_2 p) (mpe (PM_4_21 _ _) (PM_4_13 q))))

/-- Vol. I, ∗4·57, p. 125. ∗4·12 on ∗4·56, then ∗4·21. -/
theorem Principia.PM_4_57 (p q : Formula) :
    Derives (PM_4_01 (neg (PM_3_01 (neg p) (neg q))) (disj p q)) :=
  mpe (PM_4_21 _ _) (mpe (PM_4_12 (PM_3_01 (neg p) (neg q)) (disj p q)) (PM_4_56 p q))

/-- Vol. I, ∗4·6, p. 126. ∗4·2 read through ∗1·01. -/
theorem Principia.PM_4_6 (p q : Formula) :
    Derives (PM_4_01 (imp p q) (disj (neg p) q)) :=
  PM_4_2 (imp p q)

/-- Vol. I, ∗4·61, p. 126. ∗4·6, ∗4·11 and ∗4·52: ∗4·11 negates both sides of the first, ∗4·21 turns the
    second round, ∗4·22 chains. -/
theorem Principia.PM_4_61 (p q : Formula) :
    Derives (PM_4_01 (neg (imp p q)) (PM_3_01 p (neg q))) :=
  Derives.mp (PM_4_22 _ _ _) (PM_3_03 _ _ (mpe (PM_4_11 _ _) (PM_4_6 p q)) (mpe (PM_4_21 _ _) (PM_4_52 p q)))

/-- Vol. I, ∗4·62, p. 126. ∗4·6 with ¬q for q. -/
theorem Principia.PM_4_62 (p q : Formula) :
    Derives (PM_4_01 (imp p (neg q)) (disj (neg p) (neg q))) :=
  PM_4_6 p (neg q)

/-- Vol. I, ∗4·63, p. 126. ∗4·62, ∗4·11 and ∗4·5: ∗4·11 negates both sides of the first, ∗4·21 turns the
    second round, ∗4·22 chains. -/
theorem Principia.PM_4_63 (p q : Formula) :
    Derives (PM_4_01 (neg (imp p (neg q))) (PM_3_01 p q)) :=
  Derives.mp (PM_4_22 _ _ _) (PM_3_03 _ _ (mpe (PM_4_11 _ _) (PM_4_62 p q)) (mpe (PM_4_21 _ _) (PM_4_5 p q)))

/-- Vol. I, ∗4·64, p. 126. ∗2·54 and ∗2·53. -/
theorem Principia.PM_4_64 (p q : Formula) :
    Derives (PM_4_01 (imp (neg p) q) (disj p q)) :=
  eqv (PM_2_54 p q) (PM_2_53 p q)

/-- Vol. I, ∗4·65, p. 126. ∗4·64, ∗4·11 and ∗4·56: ∗4·11 negates both sides of the first, ∗4·21 turns the
    second round, ∗4·22 chains. -/
theorem Principia.PM_4_65 (p q : Formula) :
    Derives (PM_4_01 (neg (imp (neg p) q)) (PM_3_01 (neg p) (neg q))) :=
  Derives.mp (PM_4_22 _ _ _) (PM_3_03 _ _ (mpe (PM_4_11 _ _) (PM_4_64 p q)) (mpe (PM_4_21 _ _) (PM_4_56 p q)))

/-- Vol. I, ∗4·66, p. 126. ∗4·64 with ¬q for q. -/
theorem Principia.PM_4_66 (p q : Formula) :
    Derives (PM_4_01 (imp (neg p) (neg q)) (disj p (neg q))) :=
  PM_4_64 p (neg q)

/-- Vol. I, ∗4·67, p. 126. ∗4·66, ∗4·11 and ∗4·54: ∗4·11 negates both sides of the first, ∗4·21 turns the
    second round, ∗4·22 chains. -/
theorem Principia.PM_4_67 (p q : Formula) :
    Derives (PM_4_01 (neg (imp (neg p) (neg q))) (PM_3_01 (neg p) q)) :=
  Derives.mp (PM_4_22 _ _ _) (PM_3_03 _ _ (mpe (PM_4_11 _ _) (PM_4_66 p q)) (mpe (PM_4_21 _ _) (PM_4_54 p q)))

/-- Vol. I, ∗4·7, p. 126. Comp (∗3·43) exported by ∗3·3 and detached with ∗2·08;
    the converse by ∗3·27 and Syll (∗2·05). -/
theorem Principia.PM_4_7 (p q : Formula) :
    Derives (PM_4_01 (imp p q) (imp p (PM_3_01 p q))) :=
  eqv (Derives.mp (Derives.mp (PM_3_3 (imp p p) (imp p q) (imp p (PM_3_01 p q))) (PM_3_43 p p q))
      (PM_2_08 p))
    (Derives.mp (PM_2_05 p (PM_3_01 p q) q) (PM_3_27 p q))

/-- Vol. I, ∗4·71, p. 126. In this reconstruction ∗3·21 applied to ∗3·26
    supplies the forward implication. A second instance of ∗3·26 projects
    the converse. Combine them by eqv and chain with ∗4·7 by ∗4·22. -/
theorem Principia.PM_4_71 (p q : Formula) :
    Derives (PM_4_01 (imp p q) (PM_4_01 p (PM_3_01 p q))) := by
  let a := imp p (PM_3_01 p q)
  let b := imp (PM_3_01 p q) p
  have fwd : Derives (imp a (PM_4_01 p (PM_3_01 p q))) :=
    Derives.mp (PM_3_21 a b) (PM_3_26 p q)
  have back : Derives (imp (PM_4_01 p (PM_3_01 p q)) a) :=
    PM_3_26 a b
  exact Derives.mp (PM_4_22 _ _ _) (PM_3_03 _ _ (PM_4_7 p q) (eqv fwd back))

/-- Vol. I, ∗4·72, p. 126. ∗4·1, ∗4·71, ∗4·12, ∗4·57 and ∗4·31.
    Supply symmetry before reading ∗4·12 backwards and expand replacement under q ≡ _. -/
theorem Principia.PM_4_72 (p q : Formula) :
    Derives (PM_4_01 (imp p q) (PM_4_01 q (disj p q))) :=
  by
    have joinEquiv {a b c : Formula} (ab : Derives (PM_4_01 a b))
        (bc : Derives (PM_4_01 b c)) : Derives (PM_4_01 a c) :=
      Derives.mp (PM_4_22 a b c) (PM_3_03 _ _ ab bc)
    have underQ {a b : Formula} (ab : Derives (PM_4_01 a b)) :
        Derives (PM_4_01 (PM_4_01 q a) (PM_4_01 q b)) :=
      eqv (syll (Derives.mp (PM_3_21 _ _) ab) (PM_4_22 q a b))
        (syll (Derives.mp (PM_3_21 _ _) (mpe (PM_4_21 a b) ab)) (PM_4_22 q b a))
    let m := PM_3_01 (neg q) (neg p)
    have first := joinEquiv (PM_4_1 p q) (PM_4_71 (neg q) (neg p))
    have turn := joinEquiv (PM_4_21 (neg q) m) (mpe (PM_4_21 _ _) (PM_4_12 q m))
    have third := joinEquiv first turn
    have fourth := joinEquiv third (underQ (PM_4_57 q p))
    exact joinEquiv fourth (underQ (PM_4_31 q p))

/-- Vol. I, ∗4·73, p. 127. ∗2·02 and ∗4·71 by Syll. -/
theorem Principia.PM_4_73 (p q : Formula) :
    Derives (imp q (PM_4_01 p (PM_3_01 p q))) :=
  syll (PM_2_02 p q) (mp_of (PM_4_71 p q))

/-- Vol. I, ∗4·74, p. 127. ∗2·21 and ∗4·72 by Syll. -/
theorem Principia.PM_4_74 (p q : Formula) :
    Derives (imp (neg p) (PM_4_01 q (disj p q))) :=
  syll (PM_2_21 p q) (mp_of (PM_4_72 p q))

/-- Vol. I, ∗4·76, p. 127. ∗4·41 with ¬p for p, turned round by ∗4·21 and read through ∗1·01. -/
theorem Principia.PM_4_76 (p q r : Formula) :
    Derives (PM_4_01 (PM_3_01 (imp p q) (imp p r)) (imp p (PM_3_01 q r))) :=
  mpe (PM_4_21 _ _) (PM_4_41 (neg p) q r)

/-- Vol. I, ∗4·77, p. 127. ∗3·44; for the converse ∗2·2 and Add with Syll (∗2·06). -/
theorem Principia.PM_4_77 (p q r : Formula) :
    Derives (PM_4_01 (PM_3_01 (imp q p) (imp r p)) (imp (disj q r) p)) :=
  eqv (PM_3_44 p q r)
    (comp (Derives.mp (PM_2_06 q (disj q r) p) (PM_2_2 q r))
      (Derives.mp (PM_2_06 r (disj q r) p) (Derives.add q r)))

/-- Vol. I, ∗4·78, p. 127. Expand the middle interchange by ∗4·33,
    ∗4·31 and ∗4·37. The two uses of ∗1·01 are definitional. -/
theorem Principia.PM_4_78 (p q r : Formula) :
    Derives (PM_4_01 (disj (imp p q) (imp p r)) (imp p (disj q r))) := by
  have joinEquiv {x y z : Formula} (xy : Derives (PM_4_01 x y))
      (yz : Derives (PM_4_01 y z)) : Derives (PM_4_01 x z) :=
    Derives.mp (PM_4_22 x y z) (PM_3_03 _ _ xy yz)
  have revEquiv {x y : Formula} (xy : Derives (PM_4_01 x y)) :
      Derives (PM_4_01 y x) := mpe (PM_4_21 x y) xy
  let a := neg p
  have start := PM_4_2 (disj (imp p q) (imp p r))
  have regroup : Derives (PM_4_01 (disj (imp p q) (imp p r))
      (disj a (disj q (disj a r)))) := joinEquiv start (PM_4_33 a q (disj a r))
  -- q ∨ (a ∨ r) ≡ a ∨ (q ∨ r)
  have swap := joinEquiv (revEquiv (PM_4_33 q a r))
    (joinEquiv (Derives.mp (PM_4_37 _ _ r) (PM_4_31 q a)) (PM_4_33 a q r))
  -- ∗4·37 changes the left operand, so commute the outer disjunction twice.
  have middle : Derives (PM_4_01 (disj a (disj q (disj a r)))
      (disj a (disj a (disj q r)))) := joinEquiv (PM_4_31 a (disj q (disj a r)))
    (joinEquiv (Derives.mp (PM_4_37 _ _ a) swap) (PM_4_31 (disj a (disj q r)) a))
  have adjacent : Derives (PM_4_01 (disj (imp p q) (imp p r))
      (disj (disj a a) (disj q r))) := joinEquiv (joinEquiv regroup middle) (revEquiv (PM_4_33 a a (disj q r)))
  have reduce := Derives.mp (PM_4_37 _ _ (disj q r)) (revEquiv (PM_4_25 a))
  exact joinEquiv (joinEquiv adjacent reduce) (PM_4_2 (imp p (disj q r)))

/-- Vol. I, ∗4·79, p. 127. Transpose both implications by ∗4·1 and ∗4·39,
    apply ∗4·78 and read ∗2·15 in both orders. ∗3·01 is definitional. -/
theorem Principia.PM_4_79 (p q r : Formula) :
    Derives (PM_4_01 (disj (imp q p) (imp r p)) (imp (PM_3_01 q r) p)) := by
  let d := disj (neg q) (neg r)
  have first := Derives.mp (PM_4_39 _ _ _ _) (PM_3_03 _ _ (PM_4_1 q p) (PM_4_1 r p))
  have second := Derives.mp (PM_4_22 _ _ _)
    (PM_3_03 _ _ first (PM_4_78 (neg p) (neg q) (neg r)))
  have transpose : Derives (PM_4_01 (imp (neg p) d) (imp (neg d) p)) :=
    eqv (PM_2_15 p d) (PM_2_15 d p)
  have third := Derives.mp (PM_4_22 _ _ _) (PM_3_03 _ _ second transpose)
  exact Derives.mp (PM_4_22 _ _ _) (PM_3_03 _ _ third (PM_4_2 (imp (PM_3_01 q r) p)))

/-- Vol. I, ∗4·8, p. 127. ∗2·01 and ∗2·02. -/
theorem Principia.PM_4_8 (p : Formula) : Derives (PM_4_01 (imp p (neg p)) (neg p)) :=
  eqv (PM_2_01 p) (PM_2_02 p (neg p))

/-- Vol. I, ∗4·81, p. 127. ∗2·18 and ∗2·02. -/
theorem Principia.PM_4_81 (p : Formula) : Derives (PM_4_01 (imp (neg p) p) p) :=
  eqv (PM_2_18 p) (PM_2_02 (neg p) p)

/-- Vol. I, ∗4·82, p. 127. Imp (∗3·31) on ∗2·65; ∗2·21 twice and Comp (∗3·43). -/
theorem Principia.PM_4_82 (p q : Formula) :
    Derives (PM_4_01 (PM_3_01 (imp p q) (imp p (neg q))) (neg p)) :=
  eqv (Derives.mp (PM_3_31 _ _ _) (PM_2_65 p q)) (comp (PM_2_21 p q) (PM_2_21 p (neg q)))

/-- Vol. I, ∗4·83, p. 127. Imp (∗3·31) on ∗2·61; ∗2·02 twice and Comp (∗3·43). -/
theorem Principia.PM_4_83 (p q : Formula) :
    Derives (PM_4_01 (PM_3_01 (imp p q) (imp (neg p) q)) q) :=
  eqv (Derives.mp (PM_3_31 _ _ _) (PM_2_61 p q)) (comp (PM_2_02 p q) (PM_2_02 (neg p) q))

/-- Vol. I, ∗4·84, p. 127. ∗2·06 on each factor by ∗3·47, after ∗3·22 reorders. -/
theorem Principia.PM_4_84 (p q r : Formula) :
    Derives (imp (PM_4_01 p q) (PM_4_01 (imp p r) (imp q r))) :=
  syll (PM_3_22 _ _) (fact (PM_2_06 q p r) (PM_2_06 p q r))

/-- Vol. I, ∗4·85, p. 127. ∗2·05 on each factor by ∗3·47. -/
theorem Principia.PM_4_85 (p q r : Formula) :
    Derives (imp (PM_4_01 p q) (PM_4_01 (imp r p) (imp r q))) :=
  fact (PM_2_05 r p q) (PM_2_05 r q p)

/-- Vol. I, ∗4·86, p. 127. ∗4·22 exported (∗3·3) each way, ∗4·21 to reverse the hypothesis,
    then Comp. -/
theorem Principia.PM_4_86 (p q r : Formula) :
    Derives (imp (PM_4_01 p q) (PM_4_01 (PM_4_01 p r) (PM_4_01 q r))) :=
  comp (syll (mp_of (PM_4_21 p q)) (Derives.mp (PM_3_3 _ _ _) (PM_4_22 q p r)))
    (Derives.mp (PM_3_3 _ _ _) (PM_4_22 p q r))

/-- Vol. I, ∗4·87, p. 127. Exp, Imp and Comm combined. The four-term chain of equivalences
    is read by ∗4·02 as three adjacent equivalences, grouped by ∗4·34. -/
theorem Principia.PM_4_87 (p q r : Formula) :
    Derives (PM_4_34
      (PM_4_01 (imp (PM_3_01 p q) r) (imp p (imp q r)))
      (PM_4_01 (imp p (imp q r)) (imp q (imp p r)))
      (PM_4_01 (imp q (imp p r)) (imp (PM_3_01 q p) r))) :=
  PM_3_03 _ _
    (PM_3_03 _ _ (eqv (PM_3_3 p q r) (PM_3_31 p q r)) (eqv (PM_2_04 p q r) (PM_2_04 q p r)))
    (eqv (PM_3_31 q p r) (PM_3_3 q p r))

#print axioms Principia.PM_4_01
#print axioms Principia.PM_4_02
#print axioms Principia.PM_4_1
#print axioms Principia.PM_4_11
#print axioms Principia.PM_4_12
#print axioms Principia.PM_4_13
#print axioms Principia.PM_4_14
#print axioms Principia.PM_4_15
#print axioms Principia.PM_4_2
#print axioms Principia.PM_4_21
#print axioms Principia.PM_4_22
#print axioms Principia.PM_4_24
#print axioms Principia.PM_4_25
#print axioms Principia.PM_4_3
#print axioms Principia.PM_4_31
#print axioms Principia.PM_4_32
#print axioms Principia.PM_4_33
#print axioms Principia.PM_4_34
#print axioms Principia.PM_4_36
#print axioms Principia.PM_4_37
#print axioms Principia.PM_4_38
#print axioms Principia.PM_4_39
#print axioms Principia.PM_4_4
#print axioms Principia.PM_4_41
#print axioms Principia.PM_4_42
#print axioms Principia.PM_4_43
#print axioms Principia.PM_4_44
#print axioms Principia.PM_4_45
#print axioms Principia.PM_4_5
#print axioms Principia.PM_4_51
#print axioms Principia.PM_4_52
#print axioms Principia.PM_4_53
#print axioms Principia.PM_4_54
#print axioms Principia.PM_4_55
#print axioms Principia.PM_4_56
#print axioms Principia.PM_4_57
#print axioms Principia.PM_4_6
#print axioms Principia.PM_4_61
#print axioms Principia.PM_4_62
#print axioms Principia.PM_4_63
#print axioms Principia.PM_4_64
#print axioms Principia.PM_4_65
#print axioms Principia.PM_4_66
#print axioms Principia.PM_4_67
#print axioms Principia.PM_4_7
#print axioms Principia.PM_4_71
#print axioms Principia.PM_4_72
#print axioms Principia.PM_4_73
#print axioms Principia.PM_4_74
#print axioms Principia.PM_4_76
#print axioms Principia.PM_4_77
#print axioms Principia.PM_4_78
#print axioms Principia.PM_4_79
#print axioms Principia.PM_4_8
#print axioms Principia.PM_4_81
#print axioms Principia.PM_4_82
#print axioms Principia.PM_4_83
#print axioms Principia.PM_4_84
#print axioms Principia.PM_4_85
#print axioms Principia.PM_4_86
#print axioms Principia.PM_4_87

/-! ## ∗5 · Miscellaneous propositions, pp. 128–131 -/

namespace Principia.Rule

/-- From ⊢ a ≡ b and ⊢ b ≡ c infer ⊢ a ≡ c, by ∗4·22. -/
theorem etrans {a b c : Formula} (h₁ : Derives (PM_4_01 a b)) (h₂ : Derives (PM_4_01 b c)) :
    Derives (PM_4_01 a c) :=
  Derives.mp (PM_4_22 a b c) (PM_3_03 _ _ h₁ h₂)

/-- From ⊢ a ≡ b infer ⊢ b ≡ a, by ∗4·21. -/
theorem esymm {a b : Formula} (h : Derives (PM_4_01 a b)) : Derives (PM_4_01 b a) :=
  mpe (PM_4_21 a b) h

/-- From ⊢ a ≡ a′ and ⊢ b ≡ b′ infer ⊢ a.b ≡ a′.b′, by ∗3·47 each way. -/
theorem conjCongr {a a' b b' : Formula} (ha : Derives (PM_4_01 a a')) (hb : Derives (PM_4_01 b b')) :
    Derives (PM_4_01 (PM_3_01 a b) (PM_3_01 a' b')) :=
  eqv (fact (mp_of ha) (mp_of hb)) (fact (mpr_of ha) (mpr_of hb))

/-- From ⊢ a ⊃ c and ⊢ b ⊃ c infer ⊢ a ∨ b ⊃ c, by ∗3·03 and ∗3·44. -/
theorem cases {a b c : Formula} (h₁ : Derives (imp a c)) (h₂ : Derives (imp b c)) :
    Derives (imp (disj a b) c) :=
  Derives.mp (PM_3_44 c a b) (PM_3_03 _ _ h₁ h₂)

/-- From ⊢ h ⊃ (a ⊃ b) and ⊢ h ⊃ (b ⊃ c) infer ⊢ h ⊃ (a ⊃ c), by ∗2·83. -/
theorem chain {h a b c : Formula} (h₁ : Derives (imp h (imp a b))) (h₂ : Derives (imp h (imp b c))) :
    Derives (imp h (imp a c)) :=
  Derives.mp (Derives.mp (PM_2_83 h a b c) h₁) h₂

/-- From ⊢ h ⊃ (a ⊃ b) and ⊢ h ⊃ a infer ⊢ h ⊃ b, by ∗2·77. -/
theorem mpUnder {h a b : Formula} (h₁ : Derives (imp h (imp a b))) (h₂ : Derives (imp h a)) :
    Derives (imp h b) :=
  Derives.mp (Derives.mp (PM_2_77 h a b) h₁) h₂

end Principia.Rule

/-- Vol. I, ∗5·1, p. 129. ∗3·4 each way, with ∗3·22 for the converse, then Comp. -/
theorem Principia.PM_5_1 (p q : Formula) : Derives (imp (PM_3_01 p q) (PM_4_01 p q)) :=
  comp (PM_3_4 p q) (syll (PM_3_22 p q) (PM_3_4 q p))

/-- Vol. I, ∗5·11, p. 129. ∗2·54 on ∗2·5. -/
theorem Principia.PM_5_11 (p q : Formula) : Derives (disj (imp p q) (imp (neg p) q)) :=
  Derives.mp (PM_2_54 _ _) (PM_2_5 p q)

/-- Vol. I, ∗5·12, p. 129. ∗2·54 on ∗2·51. -/
theorem Principia.PM_5_12 (p q : Formula) : Derives (disj (imp p q) (imp p (neg q))) :=
  Derives.mp (PM_2_54 _ _) (PM_2_51 p q)

/-- Vol. I, ∗5·13, p. 129. ∗2·54 on ∗2·521. -/
theorem Principia.PM_5_13 (p q : Formula) : Derives (disj (imp p q) (imp q p)) :=
  Derives.mp (PM_2_54 _ _) (PM_2_521 p q)

/-- Vol. I, ∗5·14, p. 129. ∗2·02 transposed (∗2·16) gives ¬(p ⊃ q) ⊃ ¬q; ∗2·21 and ∗2·54. -/
theorem Principia.PM_5_14 (p q r : Formula) : Derives (disj (imp p q) (imp q r)) :=
  Derives.mp (PM_2_54 _ _) (syll (Derives.mp (PM_2_16 q (imp p q)) (PM_2_02 p q)) (PM_2_21 q r))

/-- Vol. I, ∗5·15, p. 129. Keep both numbered disjunctions in print order.
    Perm aligns their common right disjunct with ∗4·41. -/
theorem Principia.PM_5_15 (p q : Formula) :
    Derives (disj (PM_4_01 p q) (PM_4_01 p (neg q))) := by
  let e := PM_4_01 p (neg q)
  have line1 : Derives (disj (imp p q) e) :=
    Derives.mp (PM_2_54 _ _) (syll (mp_of (PM_4_61 p q)) (PM_5_1 p (neg q)))
  have line2 : Derives (disj (imp q p) e) :=
    Derives.mp (PM_2_54 _ _) (syll (mp_of (PM_4_61 q p))
      (syll (PM_5_1 q (neg p)) (mp_of (PM_4_12 q p))))
  have pair := PM_3_03 _ _ (Derives.mp (Derives.perm _ _) line1)
    (Derives.mp (Derives.perm _ _) line2)
  have dist := Derives.mp (mpr_of (PM_4_41 e (imp p q) (imp q p))) pair
  exact Derives.mp (Derives.perm e (PM_4_01 p q)) dist

/-- Vol. I, ∗5·16, p. 129. The shared hypothesis of (1)–(3) contains
    only the forward implication of the second equivalence. -/
theorem Principia.PM_5_16 (p q : Formula) :
    Derives (neg (PM_3_01 (PM_4_01 p q) (PM_4_01 p (neg q)))) := by
  let e := PM_4_01 p q
  let a := imp p (neg q)
  let b := imp (neg q) p
  let h := PM_3_01 e a
  have line1 : Derives (imp h (neg p)) :=
    syll (fact (PM_3_26 (imp p q) (imp q p)) (PM_2_08 a)) (mp_of (PM_4_82 p q))
  have line2 : Derives (imp h (neg q)) :=
    syll (fact (PM_3_27 (imp p q) (imp q p)) (PM_2_08 a))
      (syll (PM_3_33 q p (neg q)) (PM_2_01 q))
  -- The printed product is ∼p.∼q, but ∗4·65 at q,p takes ∼q.∼p.
  have line3 : Derives (imp h (neg b)) :=
    syll (comp line1 line2) (syll (PM_3_22 (neg p) (neg q)) (mpr_of (PM_4_65 q p)))
  have exported := Derives.mp (PM_3_3 e a (neg b)) line3
  have rewriteImp : Derives (imp (imp a (neg b)) (disj (neg a) (neg b))) :=
    PM_2_08 (imp a (neg b))
  have last : Derives (imp e (neg (PM_4_01 p (neg q)))) :=
    syll (syll exported rewriteImp) (mpr_of (PM_4_51 a b))
  exact Derives.mp (mpr_of (PM_4_51 e (PM_4_01 p (neg q)))) last

/-- Vol. I, ∗5·17, p. 129. Supply ∗4·31 in (1) to align the disjuncts.
    In (2) read Transp as ∗4·12 between two uses of symmetry. -/
theorem Principia.PM_5_17 (p q : Formula) :
    Derives (PM_4_01 (PM_3_01 (disj p q) (neg (PM_3_01 p q))) (PM_4_01 p (neg q))) := by
  have line1 : Derives (PM_4_01 (disj p q) (imp (neg q) p)) :=
    etrans (PM_4_31 p q) (esymm (PM_4_64 q p))
  have line2 : Derives (PM_4_01 (neg (PM_3_01 p q)) (imp p (neg q))) :=
    esymm (mpe (PM_4_12 (PM_3_01 p q) (imp p (neg q))) (esymm (PM_4_63 p q)))
  have paired := Derives.mp (PM_4_38 _ _ _ _) (PM_3_03 _ _ line1 line2)
  exact etrans paired (PM_4_21 (neg q) p)

/-- Vol. I, ∗5·18, p. 130. Apply ∗5·17 to the disjunction of ∗5·15 and the exclusion of ∗5·16. -/
theorem Principia.PM_5_18 (p q : Formula) :
    Derives (PM_4_01 (PM_4_01 p q) (neg (PM_4_01 p (neg q)))) :=
  mpe (PM_5_17 (PM_4_01 p q) (PM_4_01 p (neg q)))
    (PM_3_03 _ _ (PM_5_15 p q) (PM_5_16 p q))

/-- Vol. I, ∗5·19, p. 130. ∗5·18 with p for q, detached with ∗4·2. -/
theorem Principia.PM_5_19 (p : Formula) : Derives (neg (PM_4_01 p (neg p))) :=
  mpe (PM_5_18 p p) (PM_4_2 p)

/-- Vol. I, ∗5·21, p. 130. ∗5·1 at ¬p, ¬q and ∗4·11. -/
theorem Principia.PM_5_21 (p q : Formula) :
    Derives (imp (PM_3_01 (neg p) (neg q)) (PM_4_01 p q)) :=
  syll (PM_5_1 (neg p) (neg q)) (mpr_of (PM_4_11 p q))

/-- Vol. I, ∗5·22, p. 130. ∗4·51, then ∗4·61 on each disjunct by ∗4·39. -/
theorem Principia.PM_5_22 (p q : Formula) :
    Derives (PM_4_01 (neg (PM_4_01 p q))
      (disj (PM_3_01 p (neg q)) (PM_3_01 q (neg p)))) :=
  etrans (PM_4_51 (imp p q) (imp q p))
    (Derives.mp (PM_4_39 _ _ _ _) (PM_3_03 _ _ (PM_4_61 p q) (PM_4_61 q p)))

/-- Vol. I, ∗5·23, p. 130. ∗5·18 and ∗5·22 with ¬q for q; use ∗4·36 with ∗4·13
    on the first factor after commuting. ∗4·39 combines the adjusted products. -/
theorem Principia.PM_5_23 (p q : Formula) :
    Derives (PM_4_01 (PM_4_01 p q)
      (disj (PM_3_01 p q) (PM_3_01 (neg p) (neg q)))) := by
  have replaceQ := Derives.mp (PM_4_36 (neg (neg q)) q p) (esymm (PM_4_13 q))
  have e3 := etrans (PM_4_3 p (neg (neg q))) (etrans replaceQ (PM_4_3 q p))
  have e5 := Derives.mp (PM_4_39 _ _ _ _) (PM_3_03 _ _ e3 (PM_4_3 (neg q) (neg p)))
  exact etrans (PM_5_18 p q) (etrans (PM_5_22 p (neg q)) e5)

/-- Vol. I, ∗5·24, p. 130. ∗5·23 negated on both sides (∗4·11), then ∗5·22. -/
theorem Principia.PM_5_24 (p q : Formula) :
    Derives (PM_4_01 (neg (disj (PM_3_01 p q) (PM_3_01 (neg p) (neg q))))
      (disj (PM_3_01 p (neg q)) (PM_3_01 q (neg p)))) :=
  etrans (esymm (mpe (PM_4_11 _ _) (PM_5_23 p q))) (PM_5_22 p q)

/-- Vol. I, ∗5·25, p. 130. ∗2·62 and ∗2·68. -/
theorem Principia.PM_5_25 (p q : Formula) :
    Derives (PM_4_01 (disj p q) (imp (imp p q) q)) :=
  eqv (PM_2_62 p q) (PM_2_68 p q)

/-- Vol. I, ∗5·3, p. 130. Comp (∗3·43) with ∗3·26 one way; ∗3·27 and Syll the other. -/
theorem Principia.PM_5_3 (p q r : Formula) :
    Derives (PM_4_01 (imp (PM_3_01 p q) r) (imp (PM_3_01 p q) (PM_3_01 p r))) :=
  eqv (syll (comp (lift (PM_3_26 p q)) (PM_2_08 _)) (PM_3_43 _ _ _))
    (Derives.mp (PM_2_05 _ _ r) (PM_3_27 p r))

/-- Vol. I, ∗5·31, p. 130. Simp supplies the implication and the constant factor.
    Comp (∗3·43) combines them under the common antecedent. -/
theorem Principia.PM_5_31 (p q r : Formula) :
    Derives (imp (PM_3_01 r (imp p q)) (imp p (PM_3_01 q r))) := by
  let h := PM_3_01 r (imp p q)
  have pq : Derives (imp h (imp p q)) := PM_3_27 r (imp p q)
  have pr : Derives (imp h (imp p r)) :=
    syll (PM_3_26 r (imp p q)) (PM_2_02 p r)
  exact syll (comp pq pr) (PM_3_43 p q r)

/-- Vol. I, ∗5·32, p. 130. ∗4·76 splits p ⊃ (q ≡ r); Exp, Imp and ∗5·3 convert each factor;
    ∗4·38 combines. -/
theorem Principia.PM_5_32 (p q r : Formula) :
    Derives (PM_4_01 (imp p (PM_4_01 q r)) (PM_4_01 (PM_3_01 p q) (PM_3_01 p r))) := by
  have a1 := etrans (eqv (PM_3_31 p q r) (PM_3_3 p q r)) (PM_5_3 p q r)
  have a2 := etrans (eqv (PM_3_31 p r q) (PM_3_3 p r q)) (PM_5_3 p r q)
  exact etrans (esymm (PM_4_76 p (imp q r) (imp r q)))
    (Derives.mp (PM_4_38 _ _ _ _) (PM_3_03 _ _ a1 a2))

/-- Vol. I, ∗5·33, p. 130. Under p, ∗4·73 gives q ≡ q.p. Commute before ∗4·84 and ∗5·32. -/
theorem Principia.PM_5_33 (p q r : Formula) :
    Derives (PM_4_01 (PM_3_01 p (imp q r)) (PM_3_01 p (imp (PM_3_01 p q) r))) :=
  mpe (PM_5_32 _ _ _)
    (syll (syll (comp (PM_4_73 q p) (lift (PM_4_3 q p))) (PM_4_22 _ _ _))
      (PM_4_84 q (PM_3_01 p q) r))

/-- Vol. I, ∗5·35, p. 130. Comp (∗3·43) and ∗5·1 under p. -/
theorem Principia.PM_5_35 (p q r : Formula) :
    Derives (imp (PM_3_01 (imp p q) (imp p r)) (imp p (PM_4_01 q r))) :=
  syll (PM_3_43 p q r) (Derives.mp (PM_2_05 p _ _) (PM_5_1 q r))

/-- Vol. I, ∗5·36, p. 130. Under h, ∗4·38 changes only the first
    factor. Each side supplies h, so Ass detaches the corresponding direction. -/
theorem Principia.PM_5_36 (p q : Formula) :
    Derives (PM_4_01 (PM_3_01 p (PM_4_01 p q)) (PM_3_01 q (PM_4_01 p q))) := by
  let h := PM_4_01 p q
  let a := PM_3_01 p h
  let b := PM_3_01 q h
  have underH : Derives (imp h (PM_4_01 a b)) :=
    syll (comp (PM_2_08 h) (lift (PM_4_2 h))) (PM_4_38 p h q h)
  have ab : Derives (imp a (imp a b)) :=
    syll (PM_3_27 p h) (syll underH (PM_3_26 (imp a b) (imp b a)))
  have ba : Derives (imp b (imp b a)) :=
    syll (PM_3_27 q h) (syll underH (PM_3_27 (imp a b) (imp b a)))
  exact eqv (syll (comp (PM_2_08 a) ab) (PM_3_35 a b))
    (syll (comp (PM_2_08 b) ba) (PM_3_35 b a))

/-- Vol. I, ∗5·4, p. 130. ∗2·43 and ∗2·02. -/
theorem Principia.PM_5_4 (p q : Formula) :
    Derives (PM_4_01 (imp p (imp p q)) (imp p q)) :=
  eqv (PM_2_43 p q) (PM_2_02 p (imp p q))

/-- Vol. I, ∗5·41, p. 130. ∗2·86 and ∗2·77. -/
theorem Principia.PM_5_41 (p q r : Formula) :
    Derives (PM_4_01 (imp (imp p q) (imp p r)) (imp p (imp q r))) :=
  eqv (PM_2_86 p q r) (PM_2_77 p q r)

namespace Principia.Rule

/-- Select the first link of the left-associated product in ∗4·87. -/
theorem exportEquiv (p q r : Formula) :
    Derives (PM_4_01 (imp (PM_3_01 p q) r) (imp p (imp q r))) :=
  Derives.mp (PM_3_26 _ _) (Derives.mp (PM_3_26 _ _) (PM_4_87 p q r))

end Principia.Rule

/-- Vol. I, ∗5·42, p. 130. Read ∗4·87 in opposite directions around ∗5·3. -/
theorem Principia.PM_5_42 (p q r : Formula) :
    Derives (PM_4_01 (imp p (imp q r)) (imp p (imp q (PM_3_01 p r)))) :=
  etrans (etrans (esymm (exportEquiv p q r)) (PM_5_3 p q r))
    (exportEquiv p q (PM_3_01 p r))

/-- Vol. I, ∗5·44, p. 130. ∗4·76 gives h.b ≡ c. Apply ∗5·3 to
    its forward direction and use ∗5·32 backwards to discharge h. -/
theorem Principia.PM_5_44 (p q r : Formula) :
    Derives (imp (imp p q) (PM_4_01 (imp p r) (imp p (PM_3_01 q r)))) := by
  let h := imp p q
  let b := imp p r
  let c := imp p (PM_3_01 q r)
  have split := PM_4_76 p q r
  have fwd := mpe (PM_5_3 h b c) (mp_of split)
  -- Project C first. The reverse of ∗4·76 already returns both factors.
  have back : Derives (imp (PM_3_01 h c) (PM_3_01 h b)) :=
    syll (PM_3_27 h c) (mpr_of split)
  exact Derives.mp (mpr_of (PM_5_32 h b c)) (eqv fwd back)

/-- Vol. I, ∗5·5, p. 130. Ass (∗3·35) exported by ∗3·3 gives p ⊃ ((p ⊃ q) ⊃ q); ∗2·02 gives
    q ⊃ (p ⊃ q); Comp. -/
theorem Principia.PM_5_5 (p q : Formula) :
    Derives (imp p (PM_4_01 (imp p q) q)) :=
  comp (Derives.mp (PM_3_3 _ _ _) (PM_3_35 p q)) (lift (PM_2_02 p q))

/-- Vol. I, ∗5·501, p. 130. ∗5·1 exported by ∗3·3 gives p ⊃ (q ⊃ p ≡ q); Ass (∗3·35) after
    Simp, exported, gives p ⊃ (p ≡ q ⊃ q); Comp. -/
theorem Principia.PM_5_501 (p q : Formula) :
    Derives (imp p (PM_4_01 q (PM_4_01 p q))) :=
  comp (Derives.mp (PM_3_3 _ _ _) (PM_5_1 p q))
    (Derives.mp (PM_3_3 _ _ _)
      (syll (fact (PM_2_08 p) (PM_3_26 (imp p q) (imp q p))) (PM_3_35 p q)))

/-- Vol. I, ∗5·53, p. 130. ∗4·77 twice. The triple disjunction groups left (∗2·33) and the
    triple product left (∗4·34). -/
theorem Principia.PM_5_53 (p q r s : Formula) :
    Derives (PM_4_01 (imp (disj (disj p q) r) s) (PM_4_34 (imp p s) (imp q s) (imp r s))) :=
  etrans (esymm (PM_4_77 s (disj p q) r)) (conjCongr (esymm (PM_4_77 s p q)) (PM_4_2 _))

/-- Vol. I, ∗5·54, p. 130. Transpose ∗4·73 after reversing the
    equivalence. Absorption (∗4·44) supplies the other negated factor. -/
theorem Principia.PM_5_54 (p q : Formula) :
    Derives (disj (PM_4_01 (PM_3_01 p q) p) (PM_4_01 (PM_3_01 p q) q)) := by
  let m := PM_3_01 p q
  let a := PM_4_01 m p
  have qa : Derives (imp q a) := syll (PM_4_73 p q) (mp_of (PM_4_21 p m))
  have mq : Derives (imp m q) :=
    syll (PM_3_22 p q) (syll (Derives.add q (PM_3_01 q p)) (mpr_of (PM_4_44 q p)))
  have nq : Derives (imp (neg a) (neg q)) := Derives.mp (PM_2_16 q a) qa
  have nm : Derives (imp (neg a) (neg m)) := syll nq (Derives.mp (PM_2_16 m q) mq)
  have both := syll (comp nm nq) (PM_5_1 (neg m) (neg q))
  exact Derives.mp (PM_2_54 a (PM_4_01 m q)) (syll both (mpr_of (PM_4_11 m q)))

/-- Vol. I, ∗5·55, p. 130. Under q, Add (∗1·3) and ∗5·1 give p ∨ q ≡ q. Under ∼q, ∗4·74 gives
    p ≡ q ∨ p, turned by ∗4·21, ∗4·31 and ∗4·22 into p ∨ q ≡ p. ∗2·54 and Sum combine the cases. -/
theorem Principia.PM_5_55 (p q : Formula) :
    Derives (disj (PM_4_01 (disj p q) p) (PM_4_01 (disj p q) q)) := by
  have hq : Derives (imp q (PM_4_01 (disj p q) q)) :=
    syll (syll (comp (PM_2_08 q) (Derives.add p q)) (PM_5_1 q (disj p q)))
      (mp_of (PM_4_21 q (disj p q)))
  have adj : Derives (imp (PM_4_01 p (disj q p)) (PM_4_01 (disj p q) p)) :=
    syll (comp (lift (PM_4_31 p q)) (mp_of (PM_4_21 p (disj q p))))
      (PM_4_22 (disj p q) (disj q p) p)
  have hnq : Derives (imp (neg q) (PM_4_01 (disj p q) p)) := syll (PM_4_74 q p) adj
  have split := Derives.mp (PM_2_54 q _) hnq
  exact Derives.mp (Derives.perm _ _) (Derives.mp (disjCongr hq (PM_2_08 _)) split)
/-- Vol. I, ∗5·6, p. 130. ∗4·87 with ∼q, then ∗4·64 under p by ∗4·85. -/
theorem Principia.PM_5_6 (p q r : Formula) :
    Derives (PM_4_01 (imp (PM_3_01 p (neg q)) r) (imp p (disj q r))) :=
  etrans (exportEquiv p (neg q) r) (Derives.mp (PM_4_85 _ _ p) (PM_4_64 q r))

/-- Vol. I, ∗5·61, p. 130. ∗4·74 gives ∼q ⊃ (p ≡ q ∨ p), adjusted by ∗4·31 and ∗4·22;
    ∗5·32 turns it into ∼q.p ≡ ∼q.(p ∨ q), reordered by ∗4·3. -/
theorem Principia.PM_5_61 (p q : Formula) :
    Derives (PM_4_01 (PM_3_01 (disj p q) (neg q)) (PM_3_01 p (neg q))) := by
  have adj : Derives (imp (PM_4_01 p (disj q p)) (PM_4_01 p (disj p q))) :=
    syll (comp (PM_2_08 _) (lift (esymm (PM_4_31 p q)))) (PM_4_22 p (disj q p) (disj p q))
  have h := mpe (PM_5_32 (neg q) p (disj p q)) (syll (PM_4_74 q p) adj)
  exact etrans (PM_4_3 _ _) (etrans (esymm h) (PM_4_3 _ _))
/-- Vol. I, ∗5·62, p. 130. Use the entire printed instance of ∗4·7
    backwards. ∗4·85 transports the factor exchange beneath q ⊃. -/
theorem Principia.PM_5_62 (p q : Formula) :
    Derives (PM_4_01 (disj (PM_3_01 p q) (neg q)) (disj p (neg q))) := by
  have flip : Derives (PM_4_01 (imp q (PM_3_01 p q)) (imp q (PM_3_01 q p))) :=
    Derives.mp (PM_4_85 _ _ q) (PM_4_3 p q)
  have cited : Derives (PM_4_01 (imp q p) (imp q (PM_3_01 q p))) := PM_4_7 q p
  exact etrans (PM_4_31 (PM_3_01 p q) (neg q))
    (etrans flip (etrans (esymm cited) (PM_4_31 (neg q) p)))

/-- Vol. I, ∗5·63, p. 131. ∗5·62 with q for p and ∼p for q, then ∗4·13, ∗4·3 and ∗4·31
    replace equivalents inside the disjunctions. -/
theorem Principia.PM_5_63 (p q : Formula) :
    Derives (PM_4_01 (disj p q) (disj p (PM_3_01 (neg p) q))) := by
  have e1 : Derives (PM_4_01 (disj (PM_3_01 q (neg p)) (neg (neg p)))
      (disj q (neg (neg p)))) := PM_5_62 q (neg p)
  have e2 : Derives (PM_4_01 (disj q p) (disj q (neg (neg p)))) :=
    Derives.mp (PM_4_39 _ _ _ _) (PM_3_03 _ _ (PM_4_2 q) (PM_4_13 p))
  have e3 : Derives (PM_4_01 (disj (PM_3_01 q (neg p)) (neg (neg p))) (disj (PM_3_01 (neg p) q) p)) :=
    Derives.mp (PM_4_39 _ _ _ _) (PM_3_03 _ _ (PM_4_3 q (neg p)) (esymm (PM_4_13 p)))
  exact etrans (PM_4_31 p q) (etrans e2 (etrans (esymm e1) (etrans e3 (PM_4_31 _ _))))

/-- Vol. I, ∗5·7, p. 131. Under ¬r, ∗4·74 removes r on each side.
    Supply commutativity to put r in the position required by ∗4·74. -/
theorem Principia.PM_5_7 (p q r : Formula) :
    Derives (PM_4_01 (PM_4_01 (disj p r) (disj q r)) (disj r (PM_4_01 p q))) := by
  let x := PM_4_01 (disj p r) (disj q r)
  let z := PM_3_01 x (neg r)
  have joinE {a b c : Formula} (ab : Derives (imp z (PM_4_01 a b)))
      (bc : Derives (imp z (PM_4_01 b c))) : Derives (imp z (PM_4_01 a c)) :=
    syll (comp ab bc) (PM_4_22 a b c)
  have keep (a : Formula) : Derives (imp z (PM_4_01 a (disj a r))) :=
    joinE (syll (PM_3_27 x (neg r)) (PM_4_74 r a)) (lift (PM_4_31 r a))
  have last := syll (keep q) (mp_of (PM_4_21 q (disj q r)))
  have pq := joinE (joinE (keep p) (PM_3_26 x (neg r))) last
  have fwd := syll (Derives.mp (PM_3_3 x (neg r) (PM_4_01 p q)) pq)
    (PM_2_54 r (PM_4_01 p q))
  have bwd := cases (syll (comp (Derives.add p r) (Derives.add q r)) (PM_5_1 _ _)) (PM_4_37 p q r)
  exact eqv fwd bwd

/-- Vol. I, ∗5·71, p. 131. Align the products in (1) and the disjunction
    in (2) by commutativity before using ∗4·22. -/
theorem Principia.PM_5_71 (p q r : Formula) :
    Derives (imp (imp q (neg r)) (PM_4_01 (PM_3_01 (disj p q) r) (PM_3_01 p r))) := by
  let a := PM_3_01 p r
  let b := PM_3_01 q r
  have line1 : Derives (PM_4_01 (PM_3_01 (disj p q) r) (disj a b)) :=
    etrans (PM_4_3 (disj p q) r) (etrans (PM_4_4 r p q)
      (Derives.mp (PM_4_39 _ _ _ _) (PM_3_03 _ _ (PM_4_3 r p) (PM_4_3 r q))))
  have absent : Derives (imp (imp q (neg r)) (neg b)) :=
    syll (mp_of (PM_4_62 q r)) (mpr_of (PM_4_51 q r))
  have elimB : Derives (imp (imp q (neg r)) (PM_4_01 (disj b a) a)) :=
    syll (syll absent (PM_4_74 b a)) (mp_of (PM_4_21 a (disj b a)))
  have line2 : Derives (imp (imp q (neg r)) (PM_4_01 (disj a b) a)) :=
    syll (comp (lift (PM_4_31 a b)) elimB) (PM_4_22 _ _ _)
  exact syll (comp (lift line1) line2) (PM_4_22 _ _ _)

/-- Vol. I, ∗5·74, p. 131. Read (1) in the printed direction, combine
    by ∗4·38 and chain with ∗4·76. Turn the complete chain once. -/
theorem Principia.PM_5_74 (p q r : Formula) :
    Derives (PM_4_01 (imp p (PM_4_01 q r)) (PM_4_01 (imp p q) (imp p r))) := by
  have line1 := PM_3_03 _ _ (PM_5_41 p q r) (PM_5_41 p r q)
  have paired : Derives (PM_4_01 (PM_4_01 (imp p q) (imp p r))
      (PM_3_01 (imp p (imp q r)) (imp p (imp r q)))) :=
    Derives.mp (PM_4_38 _ _ _ _) line1
  have printedDirection : Derives (PM_4_01 (PM_4_01 (imp p q) (imp p r))
      (imp p (PM_4_01 q r))) :=
    etrans paired (PM_4_76 p (imp q r) (imp r q))
  exact esymm printedDirection

/-- Vol. I, ∗5·75, p. 131. The four displayed steps under Hp. -/
theorem Principia.PM_5_75 (p q r : Formula) :
    Derives (imp (PM_3_01 (imp r (neg q)) (PM_4_01 p (disj q r))) (PM_4_01 (PM_3_01 p (neg q)) r)) := by
  let h := PM_3_01 (imp r (neg q)) (PM_4_01 p (disj q r))
  have line1 : Derives (imp h (imp (PM_3_01 p (neg q)) r)) :=
    syll (syll (PM_3_27 _ _) (PM_3_26 _ _)) (mpr_of (PM_5_6 p q r))
  have line2 : Derives (imp h (imp r p)) :=
    syll (syll (syll (PM_3_27 _ _) (PM_3_27 _ _)) (mpr_of (PM_4_77 p q r)))
      (PM_3_27 (imp q p) (imp r p))
  have line3 : Derives (imp h (imp r (neg q))) := PM_3_26 _ _
  have paired : Derives (imp h (PM_3_01 (imp r p) (imp r (neg q)))) := comp line2 line3
  have line4 : Derives (imp h (imp r (PM_3_01 p (neg q)))) :=
    syll paired (PM_3_43 r p (neg q))
  exact comp line1 line4

#print axioms Principia.PM_5_1
#print axioms Principia.PM_5_11
#print axioms Principia.PM_5_12
#print axioms Principia.PM_5_13
#print axioms Principia.PM_5_14
#print axioms Principia.PM_5_15
#print axioms Principia.PM_5_16
#print axioms Principia.PM_5_17
#print axioms Principia.PM_5_18
#print axioms Principia.PM_5_19
#print axioms Principia.PM_5_21
#print axioms Principia.PM_5_22
#print axioms Principia.PM_5_23
#print axioms Principia.PM_5_24
#print axioms Principia.PM_5_25
#print axioms Principia.PM_5_3
#print axioms Principia.PM_5_31
#print axioms Principia.PM_5_32
#print axioms Principia.PM_5_33
#print axioms Principia.PM_5_35
#print axioms Principia.PM_5_36
#print axioms Principia.PM_5_4
#print axioms Principia.PM_5_41
#print axioms Principia.PM_5_42
#print axioms Principia.PM_5_44
#print axioms Principia.PM_5_5
#print axioms Principia.PM_5_501
#print axioms Principia.PM_5_53
#print axioms Principia.PM_5_54
#print axioms Principia.PM_5_55
#print axioms Principia.PM_5_6
#print axioms Principia.PM_5_61
#print axioms Principia.PM_5_62
#print axioms Principia.PM_5_63
#print axioms Principia.PM_5_7
#print axioms Principia.PM_5_71
#print axioms Principia.PM_5_74
#print axioms Principia.PM_5_75

/-! ## ∗1 audit evidence, issue #2

These are not comparator targets and earn no ledger credit. With `Principia.sound` above they
check two properties of the representation of ∗1: the calculus cannot derive a formula and its
negation, and a bare variable is not derivable, so the five schemata and detachment do not
assert everything. Both rest on soundness, which is proved in Lean's classical metatheory. The
historical derivations use no axiom at all. -/

/-- No formula is derivable together with its negation. Classical, through `sound`. -/
theorem Principia.consistent (p : Formula) : ¬(Derives p ∧ Derives (neg p)) :=
  fun ⟨h₁, h₂⟩ => Principia.sound (fun _ => True) h₂ (Principia.sound (fun _ => True) h₁)

/-- A bare elementary proposition p is not asserted by the primitives. Classical, through `sound`. -/
theorem Principia.not_derives_var (i : Nat) : ¬Derives (var i) :=
  fun h => Principia.sound (fun _ => False) h

#print axioms Principia.consistent
#print axioms Principia.not_derives_var

/-- Citation check for ∗4·32 (1). Even with independent substitutions,
    the conclusion schema of ∗4·12 cannot literally supply the bridge.
    This compares syntax only. Both schemata are derivable. -/
theorem Principia.transp_shapes_ne (u v w z : Formula) :
    PM_4_01 (PM_4_01 u (neg v)) (PM_4_01 v (neg u)) ≠
    PM_4_01 (imp w (neg z)) (imp z (neg w)) := by
  unfold PM_4_01 PM_3_01 imp
  intro h
  cases h

#print axioms Principia.transp_shapes_ne

-- Check the actual declarations as well as the two formula shapes.
example (p q r : Formula) :
    Derives (PM_4_01 (imp (PM_3_01 q r) (neg p)) (imp p (neg (PM_3_01 q r)))) := by
  have literal : Derives (PM_4_01 (PM_4_01 (PM_3_01 q r) (neg p))
      (PM_4_01 p (neg (PM_3_01 q r)))) := PM_4_12 (PM_3_01 q r) p
  fail_if_success exact literal
  exact eqv (PM_2_03 (PM_3_01 q r) p) (PM_2_03 p (PM_3_01 q r))

/-- Modern two-point witnesses for the warning after ∗4·79 (p. 127).
    Read the inner implications as inclusion and the outer ∨ as
    propositional disjunction. These are checks outside Derives. -/
theorem Principia.class_limits :
    let sub := fun (u v : Bool → Prop) => ∀ i, u i → v i
    let q := fun i : Bool => i = false
    let r := fun i : Bool => i = true
    let top := fun _ : Bool => True
    let bot := fun _ : Bool => False
    (sub top (fun i => q i ∨ r i) ∧ ¬ (sub top q ∨ sub top r)) ∧
    (sub (fun i => q i ∧ r i) bot ∧ ¬ (sub q bot ∨ sub r bot)) := by
  intro sub q r top bot
  constructor
  · constructor
    · intro i _
      cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · have bad : true = false := h true trivial
        cases bad
      · have bad : false = true := h false trivial
        cases bad
  · constructor
    · intro i both
      have bad : false = true := Eq.trans (Eq.symm both.1) both.2
      cases bad
    · rintro (h | h)
      · exact h false rfl
      · exact h true rfl

#print axioms Principia.class_limits

-- The two scope conventions in ∗5·53 are definitional. A right-nested
-- tree needs an associativity proof and cannot pass this literal check.
example (p q r s : Formula) :
    Derives (PM_4_01 (imp (PM_2_33 p q r) s)
      (PM_3_01 (PM_3_01 (imp p s) (imp q s)) (imp r s))) := by
  have printed := PM_5_53 p q r s
  fail_if_success
    have wrong : Derives (PM_4_01 (imp (disj p (disj q r)) s)
      (PM_4_34 (imp p s) (imp q s) (imp r s))) := printed
  fail_if_success
    have wrong : Derives (PM_4_01 (imp (PM_2_33 p q r) s)
      (PM_3_01 (imp p s) (PM_3_01 (imp q s) (imp r s)))) := printed
  exact printed

/-- Modern scope check, not a numbered PM theorem. Holding p ≡ q∨r
    fixed, the first assumption in ∗5·75 is necessary as well as sufficient. -/
theorem Principia.scope_575 (p q r : Formula) :
    Derives (imp (PM_4_01 p (disj q r))
      (PM_4_01 (imp r (neg q)) (PM_4_01 (PM_3_01 p (neg q)) r))) := by
  let a := imp r (neg q)
  let b := PM_4_01 p (disj q r)
  let c := PM_4_01 (PM_3_01 p (neg q)) r
  have forward : Derives (imp b (imp a c)) :=
    Derives.mp (mp_of (exportEquiv b a c)) (syll (PM_3_22 b a) (PM_5_75 p q r))
  have back : Derives (imp c a) :=
    syll (PM_3_27 _ _) (Derives.mp (PM_2_05 r (PM_3_01 p (neg q)) (neg q)) (PM_3_27 p (neg q)))
  exact comp forward (Derives.mp (PM_2_02 b (imp c a)) back)

#print axioms Principia.scope_575

/-- Modern cross-check for ∗5·54–55. The product's first alternative
    corresponds to the sum's second, before taking the disjunction. -/
theorem Principia.cross_554 (p q : Formula) :
    Derives (PM_4_01 (PM_4_01 (PM_3_01 p q) p) (PM_4_01 (disj p q) q)) :=
  etrans (PM_4_21 (PM_3_01 p q) p)
    (etrans (esymm (PM_4_71 p q))
      (etrans (PM_4_72 p q) (PM_4_21 q (disj p q))))

/-- Recover the exact ∗5·55 target from ∗5·54 by the two crossed
    correspondences. This is a test, not the proof credited to the book. -/
theorem Principia.cross_555 (p q : Formula) :
    Derives (disj (PM_4_01 (disj p q) p) (PM_4_01 (disj p q) q)) := by
  have left := Derives.mp (PM_4_86 _ _ q) (eqv (PM_3_22 p q) (PM_3_22 q p))
  have right := Derives.mp (PM_4_86 _ _ p) (PM_4_31 q p)
  have other := etrans left (etrans (cross_554 q p) right)
  have exchanged := Derives.mp (PM_4_39 _ _ _ _) (PM_3_03 _ _ (cross_554 p q) other)
  exact Derives.mp (Derives.perm _ _) (mpe exchanged (PM_5_54 p q))

#print axioms Principia.cross_554
#print axioms Principia.cross_555

/-- Modern diagnostic for ∗5·71. Distribution followed by absorption
    identifies the exact condition. The printed proof uses a sufficient
    condition and remains separate from this calculation. -/
theorem Principia.condition_571 (p q r : Formula) :
    Derives (PM_4_01 (PM_4_01 (PM_3_01 (disj p q) r) (PM_3_01 p r))
      (imp (PM_3_01 q r) (PM_3_01 p r))) := by
  let a := PM_3_01 p r
  let b := PM_3_01 q r
  have dist : Derives (PM_4_01 (PM_3_01 (disj p q) r) (disj a b)) :=
    etrans (PM_4_3 (disj p q) r) (etrans (PM_4_4 r p q)
      (Derives.mp (PM_4_39 _ _ _ _) (PM_3_03 _ _ (PM_4_3 r p) (PM_4_3 r q))))
  have swap := etrans dist (PM_4_31 a b)
  exact etrans (Derives.mp (PM_4_86 _ _ a) swap)
    (etrans (PM_4_21 (disj b a) a) (esymm (PM_4_72 b a)))

#print axioms Principia.condition_571
