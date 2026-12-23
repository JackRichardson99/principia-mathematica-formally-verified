import Research.M2.ContractionSearch2

/-
CL-094 · Section A proofs that become free of ∗1·2 once the search results
are available. Each is the proof in `Solution.lean`, copied with `Derives`
read as `DerivesC` and with every cited proposition replaced by its
∗1·2-free version: a `Search.free_…`, `Search2.free_…` or `Lift.D_…` theorem, or another copy here. Lean
checks every copy. AI-drafted, pending review by Codex.
-/
namespace Principia.NoTaut.Lift2
open Principia Principia.Formula Principia.NoTaut

theorem D_PM_3_37 (p q r : Formula) :
    DerivesC (imp (imp (PM_3_01 p q) r) (imp (PM_3_01 p (neg r)) (neg q))) := by
  -- (1) Transp under p: (p ⊃ (q ⊃ r)) ⊃ (p ⊃ (¬r ⊃ ¬q))
  have l1 := DerivesC.mp (Lift.D_PM_2_05 p _ _) (Search.free_2_16 q r)
  -- (2) Exp, (1)
  have l2 := DerivesC.mp (DerivesC.mp (Lift.D_PM_2_05 _ _ _) l1) (Search2.free_3_3 p q r)
  -- (3) (2), Imp
  exact DerivesC.mp (DerivesC.mp (Lift.D_PM_2_05 _ _ _) (Lift.D_PM_3_31 p (neg r) (neg q))) l2

theorem D_PM_4_1 (p q : Formula) :
    DerivesC (PM_4_01 (imp p q) (imp (neg q) (neg p))) :=
  Lift.D_eqv (Search.free_2_16 p q) (Search2.free_2_17 p q)

theorem D_PM_4_21 (p q : Formula) :
    DerivesC (PM_4_01 (PM_4_01 p q) (PM_4_01 q p)) :=
  Lift.D_eqv (Search2.free_3_22 _ _) (Search2.free_3_22 _ _)

theorem D_PM_4_3 (p q : Formula) :
    DerivesC (PM_4_01 (PM_3_01 p q) (PM_3_01 q p)) :=
  Lift.D_eqv (Search2.free_3_22 p q) (Search2.free_3_22 q p)

theorem D_PM_4_87 (p q r : Formula) :
    DerivesC (PM_4_34
      (PM_4_01 (imp (PM_3_01 p q) r) (imp p (imp q r)))
      (PM_4_01 (imp p (imp q r)) (imp q (imp p r)))
      (PM_4_01 (imp q (imp p r)) (imp (PM_3_01 q p) r))) :=
  Lift.D_PM_3_03 _ _
    (Lift.D_PM_3_03 _ _ (Lift.D_eqv (Search2.free_3_3 p q r) (Lift.D_PM_3_31 p q r)) (Lift.D_eqv (Lift.D_PM_2_04 p q r) (Lift.D_PM_2_04 q p r)))
    (Lift.D_eqv (Lift.D_PM_3_31 q p r) (Search2.free_3_3 q p r))

end Principia.NoTaut.Lift2

#print axioms Principia.NoTaut.Lift2.D_PM_3_37
#print axioms Principia.NoTaut.Lift2.D_PM_4_1
#print axioms Principia.NoTaut.Lift2.D_PM_4_21
#print axioms Principia.NoTaut.Lift2.D_PM_4_3
#print axioms Principia.NoTaut.Lift2.D_PM_4_87
