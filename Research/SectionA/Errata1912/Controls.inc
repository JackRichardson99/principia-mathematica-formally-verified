/- Supplement to the Section A comparison. Append after Solution.lean at
   6e09e76764ee7e3939bcc9a2c50367e78a5dee93 in a scratch copy. Lean 4.35.0.
   These are comparison proofs, not historical attributions. -/
namespace SectionAReview

-- Book, p. 124, reverse direction: (3), (4), then Comp.
theorem reverse44Printed (p q r : Formula) :
    Derives (imp (disj (PM_3_01 p q) (PM_3_01 p r)) (PM_3_01 p (disj q r))) := by
  have hp := Derives.mp (PM_3_44 _ _ _)
    (PM_3_03 _ _ (PM_3_26 p q) (PM_3_26 p r))
  have hqr := Derives.mp (PM_3_48 _ _ _ _)
    (PM_3_03 _ _ (PM_3_27 p q) (PM_3_27 p r))
  exact comp hp hqr

-- Two controls with the same SET of numbered references after expanding
-- helper names (not the same multiplicities). Both use the same four projections.
theorem reverse44Inside (p q r : Formula) :
    Derives (imp (disj (PM_3_01 p q) (PM_3_01 p r)) (PM_3_01 p (disj q r))) := by
  have a := PM_3_26 p q
  have b := PM_3_26 p r
  have c := syll (PM_3_27 p q) (PM_2_2 q r)
  have d := syll (PM_3_27 p r) (Derives.add q r)
  exact Derives.mp (PM_3_44 _ _ _) (PM_3_03 _ _ (comp a c) (comp b d))

theorem reverse44Outside (p q r : Formula) :
    Derives (imp (disj (PM_3_01 p q) (PM_3_01 p r)) (PM_3_01 p (disj q r))) := by
  have a := PM_3_26 p q
  have b := PM_3_26 p r
  have c := syll (PM_3_27 p q) (PM_2_2 q r)
  have d := syll (PM_3_27 p r) (Derives.add q r)
  exact comp (Derives.mp (PM_3_44 _ _ _) (PM_3_03 _ _ a b))
    (Derives.mp (PM_3_44 _ _ _) (PM_3_03 _ _ c d))

#print axioms reverse44Printed
#print axioms reverse44Inside
#print axioms reverse44Outside
end SectionAReview

-- Keep the transcribed (uncorrected) reference at 5.12 while varying its formula.
-- T is the formula also carried by 2.51, and R is integrated 2.52.
namespace SectionAReview
theorem viaShort (p q : Formula) :
    Derives (disj (imp p q) (imp p (neg q))) :=
  Derives.mp (PM_2_54 _ _) (PM_2_51 p q)

theorem viaLong (p q : Formula) :
    Derives (disj (imp p q) (imp (neg p) (neg q))) :=
  Derives.mp (PM_2_54 _ _) (PM_2_52 p q)

-- Syntax, not inequality of truth values.
theorem differentOutputs (p q : Formula) :
    disj (imp p q) (imp (neg p) (neg q)) ≠ disj (imp p q) (imp p (neg q)) := by
  intro h
  have ne : ∀ a : Formula, neg a ≠ a := by
    intro a
    induction a with
    | var _ => intro h; cases h
    | disj _ _ _ _ => intro h; cases h
    | neg _ ih => intro h; exact ih (Formula.neg.inj h)
  exact ne (neg p) (Formula.disj.inj (Formula.disj.inj h).2).1

#print axioms viaShort
#print axioms viaLong
#print axioms differentOutputs
end SectionAReview

