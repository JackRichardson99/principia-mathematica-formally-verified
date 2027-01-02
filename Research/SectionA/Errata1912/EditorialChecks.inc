/- Section A editorial checks. Append to the pinned solution and Controls.inc.
   The first result concerns Formula (data). The last two are equalities of
   terms inhabiting propositions. No claim about historical proof identity follows. -/
namespace EditorialAudit
open SectionAReview

-- The conditional cited at ∗3·24 and the earlier instance of ∗2·12.
theorem conditional314 (p q : Formula) :
    imp (disj (neg p) (neg q)) (neg (PM_3_01 p q)) =
    imp (disj (neg p) (neg q)) (neg (neg (disj (neg p) (neg q)))) := rfl

theorem conclusion324 (p : Formula) :
    Derives.mp (PM_2_12 (disj (neg p) (neg (neg p)))) (PM_2_11 (neg p)) =
    Derives.mp (PM_3_14 p (neg p)) (PM_2_11 (neg p)) := rfl

-- Proof irrelevance is a feature of Prop, not an identity of citation histories.
theorem witnesses44 (p q r : Formula) :
    reverse44Inside p q r = reverse44Outside p q r := rfl

-- Test what each cited premise actually produces in the neighbouring correction.
theorem transcribed511 (p q : Formula) :
    Derives (disj (imp p q) (imp p (neg q))) :=
  Derives.mp (PM_2_54 _ _) (PM_2_51 p q)

theorem corrected511 (p q : Formula) :
    Derives (disj (imp p q) (imp (neg p) q)) :=
  Derives.mp (PM_2_54 _ _) (PM_2_5 p q)

theorem outputs511 (p q : Formula) :
    disj (imp p q) (imp p (neg q)) ≠ disj (imp p q) (imp (neg p) q) := by
  have ne : ∀ a : Formula, neg a ≠ a := by
    intro a
    induction a with
    | var _ => intro h; cases h
    | disj _ _ _ _ => intro h; cases h
    | neg _ ih => intro h; exact ih (Formula.neg.inj h)
  intro h
  exact ne q (Formula.disj.inj (Formula.disj.inj h).2).2

#print axioms conditional314
#print axioms conclusion324
#print axioms witnesses44
#print axioms transcribed511
#print axioms corrected511
#print axioms outputs511

-- A constructed alternative that actually uses the four numbered citations
-- and Comp (∗3·43) from lines (3)–(5). As in reverse44Printed, ∗3·03
-- joins the premises needed to apply ∗3·44 and ∗3·48.
-- Extra resources ∗2·2, ∗1·3 and ∗2·05 all precede ∗4·4.
theorem reverse44AllInside (p q r : Formula) :
    Derives (imp (disj (PM_3_01 p q) (PM_3_01 p r)) (PM_3_01 p (disj q r))) := by
  have hqr := Derives.mp (PM_3_48 _ _ _ _)
    (PM_3_03 _ _ (PM_3_27 p q) (PM_3_27 p r))
  have left := syll (PM_2_2 (PM_3_01 p q) (PM_3_01 p r)) hqr
  have right := syll (Derives.add (PM_3_01 p q) (PM_3_01 p r)) hqr
  have a := comp (PM_3_26 p q) left
  have b := comp (PM_3_26 p r) right
  exact Derives.mp (PM_3_44 _ _ _) (PM_3_03 _ _ a b)

#print axioms reverse44AllInside
end EditorialAudit
