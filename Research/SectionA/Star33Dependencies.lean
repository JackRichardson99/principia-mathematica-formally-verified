import Solution

/-!
# ∗3·3 (Exp): which Transp the printed demonstration can use (CL-127)

Experimental, AI-drafted, pending review by Codex.

The printed demonstration of ∗3·3 (Vol. I, p. 117) names "Transp" twice, with
no number. Transp is the printed name of ∗2·03, ∗2·15, ∗2·16 and ∗2·17
(Vol. I, p. 103). The ledger's `deps_pm`, filled from PM-MATS, records ∗2·03.

The two Transp steps take these formulas, writing X for ∼p ∨ ∼q:

* line 2: from ∼X ⊃ r to ∼r ⊃ X;
* line 5 (under p): from ∼r ⊃ ∼q to q ⊃ r.

This file shows, for arbitrary formulas p, q, r, that line 2 is an instance of
∗2·15 and of no other Transp, and that line 5 is an instance of ∗2·17 and of no
other Transp. Equality is equality of `Formula` terms, so the defined signs
∗1·01 and ∗3·01 are already unfolded on both sides. ∗2·03 is still a
transitive dependency of the Lean term, because the Lean proofs of ∗2·15 and
∗2·17 use it.
-/

namespace Principia.SectionAStar33
open Principia Principia.Formula

/-- The implication that the printed line 2 asserts, with X = ∼p ∨ ∼q. -/
def line2 (p q r : Formula) : Formula :=
  imp (imp (neg (disj (neg p) (neg q))) r) (imp (neg r) (disj (neg p) (neg q)))

/-- The implication that the printed line 5 applies under p. -/
def line5 (q r : Formula) : Formula :=
  imp (imp (neg r) (neg q)) (imp q r)

private theorem size_neg (a : Formula) : sizeOf (neg a) = 1 + sizeOf a := by simp

@[simp] theorem neg_eq_self (a : Formula) : neg a = a ↔ False :=
  ⟨fun h => by have := congrArg sizeOf h; rw [size_neg] at this; omega, False.elim⟩

@[simp] theorem self_eq_neg (a : Formula) : a = neg a ↔ False :=
  ⟨fun h => by have := congrArg sizeOf h; rw [size_neg] at this; omega, False.elim⟩

@[simp] theorem neg_neg_eq_self (a : Formula) : neg (neg a) = a ↔ False :=
  ⟨fun h => by have := congrArg sizeOf h; rw [size_neg, size_neg] at this; omega, False.elim⟩

@[simp] theorem self_eq_neg_neg (a : Formula) : a = neg (neg a) ↔ False :=
  ⟨fun h => by have := congrArg sizeOf h; rw [size_neg, size_neg] at this; omega, False.elim⟩

/-- Line 2 is ∗2·15 with p := ∼p ∨ ∼q and q := r. -/
theorem line2_by_2_15 (p q r : Formula) : Derives (line2 p q r) :=
  PM_2_15 (disj (neg p) (neg q)) r

/-- Line 5 is ∗2·17 with p := q and q := r. -/
theorem line5_by_2_17 (q r : Formula) : Derives (line5 q r) :=
  PM_2_17 q r

/-- No instance of ∗2·03, (a ⊃ ∼b) ⊃ (b ⊃ ∼a), is line 2. -/
theorem line2_not_2_03 (p q r a b : Formula) :
    imp (imp a (neg b)) (imp b (neg a)) ≠ line2 p q r := by
  intro h
  simp only [line2, imp, disj.injEq, neg.injEq] at h
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩
  subst_vars
  simp_all

/-- No instance of ∗2·16, (a ⊃ b) ⊃ (∼b ⊃ ∼a), is line 2. -/
theorem line2_not_2_16 (p q r a b : Formula) :
    imp (imp a b) (imp (neg b) (neg a)) ≠ line2 p q r := by
  intro h
  simp only [line2, imp, disj.injEq, neg.injEq] at h
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩
  subst_vars
  simp_all

/-- No instance of ∗2·17, (∼b ⊃ ∼a) ⊃ (a ⊃ b), is line 2. -/
theorem line2_not_2_17 (p q r a b : Formula) :
    imp (imp (neg b) (neg a)) (imp a b) ≠ line2 p q r := by
  intro h
  simp only [line2, imp, disj.injEq, neg.injEq] at h
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩
  subst_vars
  simp_all

/-- No instance of ∗2·03 is line 5. -/
theorem line5_not_2_03 (q r a b : Formula) :
    imp (imp a (neg b)) (imp b (neg a)) ≠ line5 q r := by
  intro h
  simp only [line5, imp, disj.injEq, neg.injEq] at h
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩
  subst_vars
  simp_all

/-- No instance of ∗2·15, (∼a ⊃ b) ⊃ (∼b ⊃ a), is line 5. -/
theorem line5_not_2_15 (q r a b : Formula) :
    imp (imp (neg a) b) (imp (neg b) a) ≠ line5 q r := by
  intro h
  simp only [line5, imp, disj.injEq, neg.injEq] at h
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩
  subst_vars
  simp_all

/-- No instance of ∗2·16 is line 5. -/
theorem line5_not_2_16 (q r a b : Formula) :
    imp (imp a b) (imp (neg b) (neg a)) ≠ line5 q r := by
  intro h
  simp only [line5, imp, disj.injEq, neg.injEq] at h
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩
  subst_vars
  simp_all

end Principia.SectionAStar33

#print axioms Principia.SectionAStar33.line2_by_2_15
#print axioms Principia.SectionAStar33.line5_by_2_17
#print axioms Principia.SectionAStar33.line2_not_2_03
#print axioms Principia.SectionAStar33.line2_not_2_16
#print axioms Principia.SectionAStar33.line2_not_2_17
#print axioms Principia.SectionAStar33.line5_not_2_03
#print axioms Principia.SectionAStar33.line5_not_2_15
#print axioms Principia.SectionAStar33.line5_not_2_16
