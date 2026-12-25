import Solution

/-!
# Section A: alternatives kept by the CL-114 reconciliation

Experimental, AI-drafted, pending review by Codex.

When the two Section A review stacks and #125 revised the same proposition,
the reconciliation kept one route in `Solution.lean` (the one closest to the
printed text) and keeps the other here, so neither proof is lost. Each
theorem has the printed statement, word for word as in `Solution.lean`.
See `SECTION-A-RECONCILIATION.md`.
-/

namespace Principia.SectionAAlternatives
open Principia Principia.Formula Principia.Rule

/-- ∗2·38 as stack 2 (#86) proved it: use ∗2·36 itself, then permute the input.
    The printed text (p. 110) gives no Dem and says only that the proof is
    "exactly analogous" to that of ∗2·36, so `Solution.lean` now replays
    ∗2·36's method (#125). This route cites ∗2·36 as a lemma instead. -/
theorem PM_2_38_via_2_36 (p q r : Formula) :
    Derives (imp (imp q r) (imp (disj q p) (disj r p))) := by
  have pre : Derives (imp (imp (disj p q) (disj r p)) (imp (disj q p) (disj r p))) :=
    Derives.mp (PM_2_06 (disj q p) (disj p q) (disj r p)) (Derives.perm q p)
  exact Derives.mp (Derives.mp (PM_2_05 _ _ _) pre) (PM_2_36 p q r)

/-- ∗4·2 as main proved it: form the equivalence with the calculus's ∗3·03
    rule (`eqv`). The printed citation is [Id.∗3·2], so `Solution.lean` now
    applies ∗3·2 to ∗2·08 twice (#125). -/
theorem PM_4_2_via_3_03 (p : Formula) : Derives (PM_4_01 p p) :=
  eqv (PM_2_08 p) (PM_2_08 p)

/-- ∗3·3 as main proved it, before #20: Transp (∗2·15) applied directly,
    then Comm (∗2·04) and Transp (∗2·17), each lifted by Syll. Stack 1 (#20)
    replaced it in `Solution.lean` with the route that keeps both printed Id
    steps. Copied verbatim from main 18a14c9. -/
theorem PM_3_3_main_route (p q r : Formula) :
    Derives (imp (imp (PM_3_01 p q) r) (imp p (imp q r))) := by
  let h := imp (PM_3_01 p q) r
  have l1 : Derives (imp h (imp (neg r) (imp p (neg q)))) := PM_2_15 (disj (neg p) (neg q)) r
  have l2 := Derives.mp (Derives.mp (PM_2_05 h _ _) (PM_2_04 (neg r) p (neg q))) l1
  have t := Derives.mp (PM_2_05 p _ _) (PM_2_17 q r)
  exact Derives.mp (Derives.mp (PM_2_05 h _ _) t) l2

/-! Regression checks (CL-126): each alternative has exactly the statement of
the theorem it stands beside in `Solution.lean`. If either statement drifts,
these fail to elaborate. -/

example : type_of% @PM_2_38_via_2_36 = type_of% @Principia.PM_2_38 := rfl
example : type_of% @PM_4_2_via_3_03 = type_of% @Principia.PM_4_2 := rfl
example : type_of% @PM_3_3_main_route = type_of% @Principia.PM_3_3 := rfl

end Principia.SectionAAlternatives

#print axioms Principia.SectionAAlternatives.PM_2_38_via_2_36
#print axioms Principia.SectionAAlternatives.PM_4_2_via_3_03
#print axioms Principia.SectionAAlternatives.PM_3_3_main_route
