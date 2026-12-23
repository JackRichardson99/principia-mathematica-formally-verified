import Solution

/-!
# Printed citation families: Transp and Syll (CL-136)

Experimental, AI-drafted, pending review by Codex.

PM cites some propositions by name. "Transp" names ∗2·03, ∗2·15, ∗2·16 and
∗2·17 (1910 p. 103), and "Syll" names ∗2·05 and ∗2·06. The ledger's `deps_pm`,
filled from PM-MATS, resolves each "Transp" to ∗2·03 and each "Syll" to ∗2·05.

This file proves, for arbitrary formulas:

* no formula is an instance of two different Transp propositions (six
  disjointness theorems), so a step that is an instance of ∗2·15, ∗2·16 or
  ∗2·17 is never an instance of ∗2·03;
* a formula is an instance of both ∗2·05 and ∗2·06 only when all three of its
  arguments coincide (`syll_overlap`);
* ∗3·37's printed Transp step, from q ⊃ r to ∼r ⊃ ∼q, is an instance of ∗2·16
  and of no other Transp proposition, for every q and r.

Equality is equality of `Formula` terms, with ⊃ and the product unfolded.
-/

namespace Principia.SectionACitations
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

/-- The statement of ∗2·03 at a, b: (a ⊃ ∼b) ⊃ (b ⊃ ∼a). -/
abbrev T03 (a b : Formula) : Formula := imp (imp a (neg b)) (imp b (neg a))
/-- ∗2·15: (∼a ⊃ b) ⊃ (∼b ⊃ a). -/
abbrev T15 (a b : Formula) : Formula := imp (imp (neg a) b) (imp (neg b) a)
/-- ∗2·16: (a ⊃ b) ⊃ (∼b ⊃ ∼a). -/
abbrev T16 (a b : Formula) : Formula := imp (imp a b) (imp (neg b) (neg a))
/-- ∗2·17: (∼b ⊃ ∼a) ⊃ (a ⊃ b). -/
abbrev T17 (a b : Formula) : Formula := imp (imp (neg b) (neg a)) (imp a b)

/-- The abbreviations are the Lean statements of the four propositions. -/
example (a b : Formula) : Derives (T03 a b) := PM_2_03 a b
example (a b : Formula) : Derives (T15 a b) := PM_2_15 a b
example (a b : Formula) : Derives (T16 a b) := PM_2_16 a b
example (a b : Formula) : Derives (T17 a b) := PM_2_17 a b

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

/-- ∗2·05 at a, b, c: (b ⊃ c) ⊃ ((a ⊃ b) ⊃ (a ⊃ c)). -/
abbrev S05 (a b c : Formula) : Formula := imp (imp b c) (imp (imp a b) (imp a c))
/-- ∗2·06 at a, b, c: (a ⊃ b) ⊃ ((b ⊃ c) ⊃ (a ⊃ c)). -/
abbrev S06 (a b c : Formula) : Formula := imp (imp a b) (imp (imp b c) (imp a c))

example (a b c : Formula) : Derives (S05 a b c) := PM_2_05 a b c
example (a b c : Formula) : Derives (S06 a b c) := PM_2_06 a b c

/-- An instance of ∗2·06 is an instance of ∗2·05 only when its three
    arguments coincide. -/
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

/-! ## ∗3·37 -/

/-- The printed Transp step of ∗3·37 (Vol. I, p. 118): q ⊃ r .⊃. ∼r ⊃ ∼q. -/
abbrev line337 (q r : Formula) : Formula := imp (imp q r) (imp (neg r) (neg q))

/-- It is ∗2·16 at q, r: the argument the Lean proof of ∗3·37 uses. -/
theorem line337_is_2_16 (q r : Formula) : line337 q r = T16 q r := rfl

theorem line337_by_2_16 (q r : Formula) : Derives (line337 q r) := PM_2_16 q r

theorem line337_not_2_03 (q r a b : Formula) : T03 a b ≠ line337 q r := t03_ne_t16 a b q r
theorem line337_not_2_15 (q r a b : Formula) : T15 a b ≠ line337 q r := t15_ne_t16 a b q r
theorem line337_not_2_17 (q r a b : Formula) : T17 a b ≠ line337 q r := fun h =>
  t16_ne_t17 q r a b (by rw [← line337_is_2_16, h])

/-! ## The three Syll entries -/

/-- ∗3·33's Syll step, ∗2·06 at p, q, r, is an instance of ∗2·05 only if
    p, q and r coincide; at distinct variables it is not one. -/
theorem syll_333_distinct (d e f : Formula) : S06 (var 0) (var 1) (var 2) ≠ S05 d e f := by
  intro h; have := ((syll_overlap _ _ _ _ _ _).mp h).1; cases this

private theorem prod_ne_left (p q : Formula) : PM_3_01 p q ≠ p := by
  intro h; have := congrArg sizeOf h
  simp [PM_3_01] at this; omega

private theorem prod_ne_right (p q : Formula) : PM_3_01 p q ≠ q := by
  intro h; have := congrArg sizeOf h
  simp [PM_3_01] at this; omega

/-- ∗3·41's Syll step, ∗2·06 at p.q, p, r, is never an instance of ∗2·05. -/
theorem syll_341 (p q r d e f : Formula) : S06 (PM_3_01 p q) p r ≠ S05 d e f := fun h =>
  prod_ne_left p q ((syll_overlap _ _ _ _ _ _).mp h).1

/-- ∗3·42's Syll step, ∗2·06 at p.q, q, r, is never an instance of ∗2·05. -/
theorem syll_342 (p q r d e f : Formula) : S06 (PM_3_01 p q) q r ≠ S05 d e f := fun h =>
  prod_ne_right p q ((syll_overlap _ _ _ _ _ _).mp h).1

end Principia.SectionACitations

#print axioms Principia.SectionACitations.t03_ne_t15
#print axioms Principia.SectionACitations.t03_ne_t16
#print axioms Principia.SectionACitations.t03_ne_t17
#print axioms Principia.SectionACitations.t15_ne_t16
#print axioms Principia.SectionACitations.t15_ne_t17
#print axioms Principia.SectionACitations.t16_ne_t17
#print axioms Principia.SectionACitations.syll_overlap
#print axioms Principia.SectionACitations.line337_is_2_16
#print axioms Principia.SectionACitations.line337_by_2_16
#print axioms Principia.SectionACitations.line337_not_2_03
#print axioms Principia.SectionACitations.line337_not_2_15
#print axioms Principia.SectionACitations.line337_not_2_17
#print axioms Principia.SectionACitations.syll_333_distinct
#print axioms Principia.SectionACitations.syll_341
#print axioms Principia.SectionACitations.syll_342
