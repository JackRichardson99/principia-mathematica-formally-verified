import Solution

/-!
# ∗3·37: the printed Transp step (CL-136, CL-146)

Experimental, AI-drafted, pending review by Codex.

∗3·37's printed proof (Vol. I, p. 118) cites "Transp", which names ∗2·03,
∗2·15, ∗2·16 and ∗2·17 (1910 p. 103). The ledger's `deps_pm`, filled from
PM-MATS, resolved it to ∗2·03. The step is q ⊃ r .⊃. ∼r ⊃ ∼q. This file proves,
for arbitrary formulas, that the step is ∗2·16 and is an instance of no other
Transp proposition. The four propositions are pairwise disjoint as formula
shapes, so no reading of the step can be two of them at once.

This is the part of #159's `CitationFamilies.lean` (77f0a27) that bears on
∗3·37; the Syll results there concern other, unapplied proposals and are not
carried here. Equality is equality of `Formula` terms, with ⊃ unfolded.
-/

namespace Principia.SectionAStar337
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

/-- The printed Transp step of ∗3·37 (Vol. I, p. 118): q ⊃ r .⊃. ∼r ⊃ ∼q. -/
abbrev line337 (q r : Formula) : Formula := imp (imp q r) (imp (neg r) (neg q))

/-- It is ∗2·16 at q, r: the argument the Lean proof of ∗3·37 uses. -/
theorem line337_is_2_16 (q r : Formula) : line337 q r = T16 q r := rfl

theorem line337_by_2_16 (q r : Formula) : Derives (line337 q r) := PM_2_16 q r

theorem line337_not_2_03 (q r a b : Formula) : T03 a b ≠ line337 q r := t03_ne_t16 a b q r
theorem line337_not_2_15 (q r a b : Formula) : T15 a b ≠ line337 q r := t15_ne_t16 a b q r
theorem line337_not_2_17 (q r a b : Formula) : T17 a b ≠ line337 q r := fun h =>
  t16_ne_t17 q r a b (by rw [← line337_is_2_16, h])

/-- Regression control: ∗3·37 itself is unchanged and still proved. -/
theorem star337_unchanged (p q r : Formula) :
    Derives (imp (imp (PM_3_01 p q) r) (imp (PM_3_01 p (neg r)) (neg q))) := PM_3_37 p q r

end Principia.SectionAStar337

#print axioms Principia.SectionAStar337.t03_ne_t15
#print axioms Principia.SectionAStar337.t03_ne_t16
#print axioms Principia.SectionAStar337.t03_ne_t17
#print axioms Principia.SectionAStar337.t15_ne_t16
#print axioms Principia.SectionAStar337.t15_ne_t17
#print axioms Principia.SectionAStar337.t16_ne_t17
#print axioms Principia.SectionAStar337.line337_is_2_16
#print axioms Principia.SectionAStar337.line337_by_2_16
#print axioms Principia.SectionAStar337.line337_not_2_03
#print axioms Principia.SectionAStar337.line337_not_2_15
#print axioms Principia.SectionAStar337.line337_not_2_17
#print axioms Principia.SectionAStar337.star337_unchanged
