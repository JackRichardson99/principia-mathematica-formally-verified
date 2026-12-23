import Solution

/-!
# The nine remaining dependency proposals (CL-147)

Experimental, AI-drafted, pending review by Codex. Nothing here changes the
ledger.

PM cites "Transp" (∗2·03, ∗2·15, ∗2·16, ∗2·17) and "Syll" (∗2·05, ∗2·06) by
name. PM-MATS, and so the ledger's `deps_pm`, reads each Transp as ∗2·03 and
each Syll as ∗2·05. For each of the nine entries this file states the step
that the citation justifies, as a `Formula`, and proves which member of the
family it is an instance of and which it is not. Equality is equality of
`Formula` terms, with ⊃, the product and ≡ unfolded.

Two kinds of argument are used.

* **Whole step.** Where the premise and the conclusion of the step are both
  printed (a numbered proposition and the theorem itself), the step formula is
  fixed, and the six disjointness theorems decide the member.
* **Premise only.** Where only the premise is fixed, the result says which
  members can take that premise at all.

For ∗5·54 the result goes the other way: ∗2·03 applies directly to the step's
premise, because ≡ is a product and so a negation in this encoding.
-/

namespace Principia.SectionAProposals
open Principia Principia.Formula

private theorem size_neg (a : Formula) : sizeOf (neg a) = 1 + sizeOf a := by simp

@[simp] theorem neg_eq_self (a : Formula) : neg a = a ↔ False :=
  ⟨fun h => by have := congrArg sizeOf h; rw [size_neg] at this; omega, False.elim⟩
@[simp] theorem self_eq_neg (a : Formula) : a = neg a ↔ False :=
  ⟨fun h => by have := congrArg sizeOf h; rw [size_neg] at this; omega, False.elim⟩
@[simp] theorem neg_neg_eq_self (a : Formula) : neg (neg a) = a ↔ False :=
  ⟨fun h => by have := congrArg sizeOf h; rw [size_neg, size_neg] at this; omega, False.elim⟩
@[simp] theorem self_eq_neg_neg (a : Formula) : a = neg (neg a) ↔ False :=
  ⟨fun h => by have := congrArg sizeOf h; rw [size_neg, size_neg] at this; omega, False.elim⟩

abbrev T03 (a b : Formula) : Formula := imp (imp a (neg b)) (imp b (neg a))
abbrev T15 (a b : Formula) : Formula := imp (imp (neg a) b) (imp (neg b) a)
abbrev T16 (a b : Formula) : Formula := imp (imp a b) (imp (neg b) (neg a))
abbrev T17 (a b : Formula) : Formula := imp (imp (neg b) (neg a)) (imp a b)
abbrev S05 (a b c : Formula) : Formula := imp (imp b c) (imp (imp a b) (imp a c))
abbrev S06 (a b c : Formula) : Formula := imp (imp a b) (imp (imp b c) (imp a c))

example (a b : Formula) : Derives (T03 a b) := PM_2_03 a b
example (a b : Formula) : Derives (T15 a b) := PM_2_15 a b
example (a b : Formula) : Derives (T16 a b) := PM_2_16 a b
example (a b : Formula) : Derives (T17 a b) := PM_2_17 a b
example (a b c : Formula) : Derives (S05 a b c) := PM_2_05 a b c
example (a b c : Formula) : Derives (S06 a b c) := PM_2_06 a b c

macro "disjoint" : tactic => `(tactic| (
  intro h
  simp only [T03, T15, T16, T17, imp, disj.injEq, neg.injEq] at h
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩
  subst_vars
  simp_all))

theorem t03_ne_t15 (a b c d : Formula) : T03 a b ≠ T15 c d := by disjoint
theorem t03_ne_t16 (a b c d : Formula) : T03 a b ≠ T16 c d := by disjoint
theorem t03_ne_t17 (a b c d : Formula) : T03 a b ≠ T17 c d := by disjoint
theorem t15_ne_t16 (a b c d : Formula) : T15 a b ≠ T16 c d := by disjoint
theorem t15_ne_t17 (a b c d : Formula) : T15 a b ≠ T17 c d := by disjoint
theorem t16_ne_t17 (a b c d : Formula) : T16 a b ≠ T17 c d := by disjoint

theorem syll_overlap (a b c d e f : Formula) :
    S06 a b c = S05 d e f ↔ a = b ∧ b = c ∧ d = a ∧ e = a ∧ f = a := by
  constructor
  · intro h
    simp only [S05, S06, imp, disj.injEq, neg.injEq] at h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
    subst_vars
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

private theorem prod_ne_left (p q : Formula) : PM_3_01 p q ≠ p := by
  intro h; have := congrArg sizeOf h
  simp [PM_3_01] at this; omega

private theorem prod_ne_right (p q : Formula) : PM_3_01 p q ≠ q := by
  intro h; have := congrArg sizeOf h
  simp [PM_3_01] at this; omega

/-! ## ∗3·13 (Transp on ∗3·11): whole step -/

/-- From ∗3·11, ∼(∼p∨∼q) ⊃ p.q, to ∗3·13, ∼(p.q) ⊃ ∼p∨∼q. -/
abbrev step313 (p q : Formula) : Formula :=
  imp (imp (neg (disj (neg p) (neg q))) (PM_3_01 p q)) (imp (neg (PM_3_01 p q)) (disj (neg p) (neg q)))

theorem step313_is_2_15 (p q : Formula) : step313 p q = T15 (disj (neg p) (neg q)) (PM_3_01 p q) := rfl
theorem step313_not_2_03 (p q a b : Formula) : T03 a b ≠ step313 p q := t03_ne_t15 a b _ _
theorem step313_not_2_16 (p q a b : Formula) : T16 a b ≠ step313 p q := fun h => t15_ne_t16 _ _ a b h.symm
theorem step313_not_2_17 (p q a b : Formula) : T17 a b ≠ step313 p q := fun h => t15_ne_t17 _ _ a b h.symm
/-- Detaching the step from ∗3·11 gives exactly ∗3·13's statement. -/
example (p q : Formula) : Derives (imp (neg (PM_3_01 p q)) (disj (neg p) (neg q))) :=
  Derives.mp (PM_2_15 (disj (neg p) (neg q)) (PM_3_01 p q)) (PM_3_11 p q)

/-! ## ∗3·4 (Transp on ∗2·51): whole step -/

/-- From ∗2·51, ∼(p ⊃ q) ⊃ (p ⊃ ∼q), to ∗3·4, p.q ⊃ (p ⊃ q). -/
abbrev step34 (p q : Formula) : Formula :=
  imp (imp (neg (imp p q)) (imp p (neg q))) (imp (PM_3_01 p q) (imp p q))

theorem step34_is_2_15 (p q : Formula) : step34 p q = T15 (imp p q) (imp p (neg q)) := rfl
theorem step34_not_2_03 (p q a b : Formula) : T03 a b ≠ step34 p q := t03_ne_t15 a b _ _
theorem step34_not_2_16 (p q a b : Formula) : T16 a b ≠ step34 p q := fun h => t15_ne_t16 _ _ a b h.symm
theorem step34_not_2_17 (p q a b : Formula) : T17 a b ≠ step34 p q := fun h => t15_ne_t17 _ _ a b h.symm

/-! ## ∗3·22: whole step, if Transp is the printed citation -/

/-- From ∼(q.p) ⊃ ∼(p.q) to p.q ⊃ q.p. -/
abbrev step322 (p q : Formula) : Formula :=
  imp (imp (neg (PM_3_01 q p)) (neg (PM_3_01 p q))) (imp (PM_3_01 p q) (PM_3_01 q p))

theorem step322_is_2_17 (p q : Formula) : step322 p q = T17 (PM_3_01 p q) (PM_3_01 q p) := rfl
theorem step322_not_2_03 (p q a b : Formula) : T03 a b ≠ step322 p q := t03_ne_t17 a b _ _
theorem step322_not_2_15 (p q a b : Formula) : T15 a b ≠ step322 p q := t15_ne_t17 a b _ _
theorem step322_not_2_16 (p q a b : Formula) : T16 a b ≠ step322 p q := t16_ne_t17 a b _ _

/-! ## ∗3·45: premise only -/

/-- The premise of ∗3·45's Transp step, (x ⊃ ∼r) ⊃ (y ⊃ ∼r), is the antecedent
    of no instance of ∗2·03, ∗2·15 or ∗2·17, for any x, y, r. -/
theorem prem345_only_2_16 (x y r a b c : Formula) :
    T03 a b ≠ imp (imp (imp x (neg r)) (imp y (neg r))) c ∧
    T15 a b ≠ imp (imp (imp x (neg r)) (imp y (neg r))) c ∧
    T17 a b ≠ imp (imp (imp x (neg r)) (imp y (neg r))) c := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp only [T03, T15, T17, imp, disj.injEq, neg.injEq] at h <;>
    rcases h with ⟨⟨h1, h2⟩, h3⟩ <;> cases h2 <;> cases h1

theorem prem345_by_2_16 (x y r : Formula) :
    T16 (imp x (neg r)) (imp y (neg r)) =
      imp (imp (imp x (neg r)) (imp y (neg r))) (imp (neg (imp y (neg r))) (neg (imp x (neg r)))) := rfl

/-! ## ∗5·14 (Transp on Simp, ∗2·02): premise only -/

/-- The premise q ⊃ (p ⊃ q) is the antecedent of no ∗2·03 or ∗2·17 instance for
    any p, q, and of no ∗2·15 instance when q is the variable q. -/
theorem prem514_only_2_16 (p q a b c : Formula) :
    T03 a b ≠ imp (imp q (imp p q)) c ∧ T17 a b ≠ imp (imp q (imp p q)) c := by
  refine ⟨?_, ?_⟩ <;> intro h <;> simp only [T03, T17, imp, disj.injEq, neg.injEq] at h <;>
    rcases h with ⟨⟨h1, h2⟩, h3⟩ <;> cases h2

theorem prem514_not_2_15 (a b c : Formula) :
    T15 a b ≠ imp (imp (var 1) (imp (var 0) (var 1))) c := by
  intro h; simp only [T15, imp, disj.injEq, neg.injEq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩; cases h1

theorem prem514_by_2_16 (p q : Formula) :
    T16 q (imp p q) = imp (imp q (imp p q)) (imp (neg (imp p q)) (neg q)) := rfl

/-! ## ∗5·54: ∗2·03 applies too -/

/-- In the Lean route the Transp premise is q ⊃ (p.q ≡ p). Because ≡ is a
    product and a product is a negation here, that premise is exactly the
    antecedent of ∗2·03 at q and the negated matrix: ∗2·03 applies directly,
    with a conclusion that differs from ∗2·16's by a double negation. -/
theorem prem554_by_2_03 (p q : Formula) :
    ∃ x, PM_4_01 (PM_3_01 p q) p = neg x ∧
      T03 q x = imp (imp q (PM_4_01 (PM_3_01 p q) p)) (imp x (neg q)) :=
  ⟨_, rfl, rfl⟩

theorem prem554_by_2_16 (p q : Formula) :
    T16 q (PM_4_01 (PM_3_01 p q) p) =
      imp (imp q (PM_4_01 (PM_3_01 p q) p)) (imp (neg (PM_4_01 (PM_3_01 p q) p)) (neg q)) := rfl

/-! ## Syll: ∗3·33, ∗3·41, ∗3·42 -/

/-- ∗3·33 exports ∗2·06 at p, q, r by ∗3·31 (Imp). At the variables p, q, r the
    Syll used is not an instance of ∗2·05. -/
theorem syll333 (d e f : Formula) : S06 (var 0) (var 1) (var 2) ≠ S05 d e f := by
  intro h; have := ((syll_overlap _ _ _ _ _ _).mp h).1; cases this

example (p q r : Formula) : Derives (imp (PM_3_01 (imp p q) (imp q r)) (imp p r)) :=
  Derives.mp (PM_3_31 (imp p q) (imp q r) (imp p r)) (PM_2_06 p q r)

/-- ∗3·41: from ∗3·26, p.q ⊃ p, to (p ⊃ r) ⊃ (p.q ⊃ r): the step is ∗2·06 at
    p.q, p, r, and never an instance of ∗2·05. -/
theorem step341_is_2_06 (p q r : Formula) :
    imp (imp (PM_3_01 p q) p) (imp (imp p r) (imp (PM_3_01 p q) r)) = S06 (PM_3_01 p q) p r := rfl
theorem step341_not_2_05 (p q r d e f : Formula) : S06 (PM_3_01 p q) p r ≠ S05 d e f := fun h =>
  prod_ne_left p q ((syll_overlap _ _ _ _ _ _).mp h).1

/-- ∗3·42: from ∗3·27, p.q ⊃ q, to (q ⊃ r) ⊃ (p.q ⊃ r). -/
theorem step342_is_2_06 (p q r : Formula) :
    imp (imp (PM_3_01 p q) q) (imp (imp q r) (imp (PM_3_01 p q) r)) = S06 (PM_3_01 p q) q r := rfl
theorem step342_not_2_05 (p q r d e f : Formula) : S06 (PM_3_01 p q) q r ≠ S05 d e f := fun h =>
  prod_ne_right p q ((syll_overlap _ _ _ _ _ _).mp h).1

end Principia.SectionAProposals

#print axioms Principia.SectionAProposals.t03_ne_t15
#print axioms Principia.SectionAProposals.t03_ne_t16
#print axioms Principia.SectionAProposals.t03_ne_t17
#print axioms Principia.SectionAProposals.t15_ne_t16
#print axioms Principia.SectionAProposals.t15_ne_t17
#print axioms Principia.SectionAProposals.t16_ne_t17
#print axioms Principia.SectionAProposals.syll_overlap
#print axioms Principia.SectionAProposals.step313_is_2_15
#print axioms Principia.SectionAProposals.step313_not_2_03
#print axioms Principia.SectionAProposals.step313_not_2_16
#print axioms Principia.SectionAProposals.step313_not_2_17
#print axioms Principia.SectionAProposals.step34_is_2_15
#print axioms Principia.SectionAProposals.step34_not_2_03
#print axioms Principia.SectionAProposals.step34_not_2_16
#print axioms Principia.SectionAProposals.step34_not_2_17
#print axioms Principia.SectionAProposals.step322_is_2_17
#print axioms Principia.SectionAProposals.step322_not_2_03
#print axioms Principia.SectionAProposals.step322_not_2_15
#print axioms Principia.SectionAProposals.step322_not_2_16
#print axioms Principia.SectionAProposals.prem345_only_2_16
#print axioms Principia.SectionAProposals.prem345_by_2_16
#print axioms Principia.SectionAProposals.prem514_only_2_16
#print axioms Principia.SectionAProposals.prem514_not_2_15
#print axioms Principia.SectionAProposals.prem514_by_2_16
#print axioms Principia.SectionAProposals.prem554_by_2_03
#print axioms Principia.SectionAProposals.prem554_by_2_16
#print axioms Principia.SectionAProposals.syll333
#print axioms Principia.SectionAProposals.step341_is_2_06
#print axioms Principia.SectionAProposals.step341_not_2_05
#print axioms Principia.SectionAProposals.step342_is_2_06
#print axioms Principia.SectionAProposals.step342_not_2_05
