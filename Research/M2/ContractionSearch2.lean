import Research.M2.ContractionLift

/-
CL-094 · A second search, started from the 69 schemata already shown free
of ∗1·2. Each `free_…` theorem states a Section A proposition as in
`Solution.lean` and proves it in `DerivesC`. AI-drafted, pending review.
-/
namespace Principia.NoTaut.Search2
open Principia Principia.Formula Principia.NoTaut

theorem L0 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj x0 (.disj x1 x2))) (.disj x0 (.disj x2 x1))) := Lift.D_PM_2_3 x0 x1 x2

theorem L1 (x0 x1 : Formula) : DerivesC (.disj (.neg (.disj (.neg (.neg x0)) x1)) (.disj x0 x1)) := Lift.D_PM_2_54 x0 x1

theorem L2 (x0 x1 : Formula) : DerivesC (.disj (.neg (.disj (.neg (.neg x0)) x1)) (.disj x1 x0)) :=
  DerivesC.mp (L0 (.neg (.disj (.neg (.neg x0)) x1)) x0 x1) (L1 x0 x1)

theorem L3 (x0 x1 : Formula) : DerivesC (.disj (.neg (.disj (.neg x0) x1)) (.disj (.neg (.neg x1)) (.neg x0))) := Search.free_2_16 x0 x1

theorem L4 (x0 x1 : Formula) : DerivesC (.disj (.neg (.disj x0 x1)) (.disj x1 x0)) := DerivesC.perm x0 x1

theorem L5 (x0 x1 : Formula) : DerivesC (.disj (.neg (.neg (.disj x0 x1))) (.neg (.disj x1 x0))) :=
  DerivesC.mp (L3 (.disj x1 x0) (.disj x0 x1)) (L4 x1 x0)

theorem L6 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj x0 (.disj x1 x2))) (.disj (.disj x0 x1) x2)) := Lift.D_PM_2_31 x0 x1 x2

theorem L7 (x0 x1 : Formula) : DerivesC (.disj (.neg x0) (.disj (.neg x1) (.neg (.disj (.neg x1) (.neg x0))))) := Search.free_3_21 x1 x0

theorem L8 (x0 x1 : Formula) : DerivesC (.disj (.disj (.neg x0) (.neg x1)) (.neg (.disj (.neg x1) (.neg x0)))) :=
  DerivesC.mp (L6 (.neg x0) (.neg x1) (.neg (.disj (.neg x1) (.neg x0)))) (L7 x0 x1)

theorem L9 (x0 x1 : Formula) : DerivesC (.disj (.neg (.disj (.neg x0) (.neg x1))) (.disj (.neg x1) (.neg x0))) :=
  DerivesC.mp (L4 (.disj (.neg x1) (.neg x0)) (.neg (.disj (.neg x0) (.neg x1)))) (L8 x1 x0)

theorem L10 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj (.neg x0) x1)) (.disj (.neg (.disj x2 x0)) (.disj x2 x1))) := DerivesC.sum x2 x0 x1

theorem L11 (x0 x1 : Formula) : DerivesC (.disj (.neg (.disj x0 x1)) (.disj (.neg (.neg x0)) x1)) := Lift.D_PM_2_53 x0 x1

theorem L12 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj x0 (.disj x1 x2))) (.disj x0 (.disj (.neg (.neg x1)) x2))) :=
  DerivesC.mp (L10 (.disj x1 x2) (.disj (.neg (.neg x1)) x2) x0) (L11 x1 x2)

theorem L13 (x0 x1 : Formula) : DerivesC (.disj (.neg (.disj (.neg (.neg x0)) x1)) (.disj (.neg (.neg x1)) x0)) :=
  DerivesC.mp (L12 (.neg (.disj (.neg (.neg x0)) x1)) x1 x0) (L2 x0 x1)

theorem L14 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj x0 (.disj x1 x2))) (.disj x1 (.disj x0 x2))) := DerivesC.assoc x0 x1 x2

theorem L15 (x0 : Formula) : DerivesC (.disj (.neg (.neg (.neg x0))) x0) := Lift.D_PM_2_14 x0

theorem L16 (x0 x1 : Formula) : DerivesC (.disj x0 (.disj (.neg (.neg (.neg (.disj x0 x1)))) x1)) :=
  DerivesC.mp (L14 (.neg (.neg (.neg (.disj x0 x1)))) x0 x1) (L15 (.disj x0 x1))

theorem L17 (x0 x1 : Formula) : DerivesC (.disj (.neg (.neg (.neg (.disj x0 x1)))) (.disj x0 x1)) :=
  DerivesC.mp (L14 x0 (.neg (.neg (.neg (.disj x0 x1)))) x1) (L16 x0 x1)

theorem L18 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj (.neg x0) (.disj (.neg x1) x2))) (.disj (.neg (.neg (.disj (.neg x0) (.neg x1)))) x2)) := Lift.D_PM_3_31 x0 x1 x2

theorem L19 (x0 x1 : Formula) : DerivesC (.disj (.neg x0) (.disj x1 x0)) := DerivesC.add x1 x0

theorem L20 (x0 : Formula) : DerivesC (.disj (.neg x0) x0) := Search.free_2_08 x0

theorem L21 (x0 x1 : Formula) : DerivesC (.disj x0 (.disj (.neg x1) x1)) :=
  DerivesC.mp (L19 (.disj (.neg x1) x1) x0) (L20 x1)

theorem L22 (x0 x1 : Formula) : DerivesC (.disj (.neg (.neg (.disj (.neg x0) (.neg x1)))) x1) :=
  DerivesC.mp (L18 x0 x1 x1) (L21 (.neg x0) x1)

theorem L23 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj (.neg x0) x1)) (.disj (.neg (.disj x0 x2)) (.disj x1 x2))) := Lift.D_PM_2_38 x2 x0 x1

theorem L24 (x0 x1 : Formula) : DerivesC (.disj (.neg (.neg (.disj x0 x1))) (.neg x1)) := Lift.D_PM_2_46 x0 x1

theorem L25 (x0 x1 : Formula) : DerivesC (.disj (.neg x0) (.neg (.neg (.disj x1 x0)))) :=
  DerivesC.mp (L4 (.neg (.neg (.disj x1 x0))) (.neg x0)) (L24 x1 x0)

theorem L26 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj x0 x1)) (.disj (.neg (.neg (.disj x2 x0))) x1)) :=
  DerivesC.mp (L23 x0 (.neg (.neg (.disj x2 x0))) x1) (L25 x0 x2)

theorem L27 (x0 x1 : Formula) : DerivesC (.disj (.neg x0) (.disj (.neg (.disj (.neg x0) x1)) x1)) := Search.free_2_26 x0 x1

theorem L28 (x0 : Formula) : DerivesC (.disj x0 (.neg x0)) := Search.free_2_11 x0

theorem L29 (x0 x1 : Formula) : DerivesC (.disj (.neg (.disj (.neg (.disj x0 (.neg x0))) x1)) x1) :=
  DerivesC.mp (L27 (.disj x0 (.neg x0)) x1) (L28 x0)

theorem L30 (x0 x1 : Formula) : DerivesC (.disj (.neg x0) (.disj (.neg x1) (.neg (.disj (.neg x0) (.neg x1))))) := Search.free_3_2 x0 x1

theorem L31 (x0 x1 : Formula) : DerivesC (.disj (.neg x0) (.neg (.disj (.neg (.disj (.neg (.neg (.neg x1))) x1)) (.neg x0)))) :=
  DerivesC.mp (L30 (.disj (.neg (.neg (.neg x1))) x1) x0) (L15 x1)

theorem L32 (x0 x1 : Formula) : DerivesC (.neg (.disj (.neg (.disj (.neg (.neg (.neg x0))) x0)) (.neg (.disj x1 (.neg x1))))) :=
  DerivesC.mp (L29 x1 (.neg (.disj (.neg (.disj (.neg (.neg (.neg x0))) x0)) (.neg (.disj x1 (.neg x1)))))) (L31 (.disj x1 (.neg x1)) x0)

theorem L33 (x0 x1 : Formula) : DerivesC (.disj (.neg (.disj (.neg (.disj (.neg x0) x0)) x1)) x1) :=
  DerivesC.mp (L27 (.disj (.neg x0) x0) x1) (L20 x0)

theorem L34 (x0 x1 : Formula) : DerivesC (.disj (.neg x0) (.neg (.disj (.neg (.disj (.neg x1) x1)) (.neg x0)))) :=
  DerivesC.mp (L30 (.disj (.neg x1) x1) x0) (L20 x1)

theorem L35 (x0 x1 : Formula) : DerivesC (.neg (.disj (.neg (.disj (.neg x0) x0)) (.neg (.disj (.neg x1) x1)))) :=
  DerivesC.mp (L33 x1 (.neg (.disj (.neg (.disj (.neg x0) x0)) (.neg (.disj (.neg x1) x1))))) (L34 (.disj (.neg x1) x1) x0)

theorem L36 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj x0 x1)) (.disj (.neg (.disj (.neg x1) x2)) (.disj x0 x2))) := Lift.D_PM_2_8 x0 x1 x2

theorem L37 (x0 x1 : Formula) : DerivesC (.disj x0 (.disj (.neg (.disj x0 x1)) x1)) := Search.free_2_25 x0 x1

theorem L38 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj (.neg (.disj (.neg (.disj x0 x1)) x1)) x2)) (.disj x0 x2)) :=
  DerivesC.mp (L36 x0 (.disj (.neg (.disj x0 x1)) x1) x2) (L37 x0 x1)

theorem L39 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj (.neg x0) x1)) (.disj (.neg (.disj x0 x2)) (.disj x2 x1))) := Lift.D_PM_2_37 x2 x0 x1

theorem L40 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj x0 x1)) (.disj (.neg (.disj (.neg x0) x2)) (.disj x1 x2))) :=
  DerivesC.mp (L14 (.neg (.disj (.neg x0) x2)) (.neg (.disj x0 x1)) (.disj x1 x2)) (L39 x0 x2 x1)

theorem L41 (x0 x1 x2 : Formula) : DerivesC (.disj x0 (.disj (.neg (.disj (.neg (.neg (.disj x0 x1))) x2)) (.disj x1 x2))) :=
  DerivesC.mp (L38 x0 x1 (.disj (.neg (.disj (.neg (.neg (.disj x0 x1))) x2)) (.disj x1 x2))) (L40 (.neg (.disj x0 x1)) x1 x2)

theorem L42 (x0 x1 x2 : Formula) : DerivesC (.disj (.neg (.disj (.neg (.neg (.disj x0 x1))) x2)) (.disj x0 (.disj x1 x2))) :=
  DerivesC.mp (L14 x0 (.neg (.disj (.neg (.neg (.disj x0 x1))) x2)) (.disj x1 x2)) (L41 x0 x1 x2)

theorem free_2_03 (p q : Formula) : DerivesC ((imp (imp p (neg q)) (imp q (neg p)))) :=
  L9 p q

theorem free_2_15 (p q : Formula) : DerivesC ((imp (imp (neg p) q) (imp (neg q) p))) :=
  L13 p q

theorem free_2_17 (p q : Formula) : DerivesC ((imp (imp (neg q) (neg p)) (imp p q))) :=
  L2 q (.neg p)

theorem free_3_13 (p q : Formula) : DerivesC ((imp (neg (PM_3_01 p q)) (disj (neg p) (neg q)))) :=
  L17 (.neg p) (.neg q)

theorem free_3_22 (p q : Formula) : DerivesC ((imp (PM_3_01 p q) (PM_3_01 q p))) :=
  L5 (.neg p) (.neg q)

theorem free_3_27 (p q : Formula) : DerivesC ((imp (PM_3_01 p q) q)) :=
  L22 p q

theorem free_3_3 (p q r : Formula) : DerivesC ((imp (imp (PM_3_01 p q) r) (imp p (imp q r)))) :=
  L42 (.neg p) (.neg q) r

theorem free_3_42 (p q r : Formula) : DerivesC ((imp (imp q r) (imp (PM_3_01 p q) r))) :=
  L26 (.neg q) r (.neg p)

theorem free_4_51 (p q : Formula) : DerivesC ((PM_4_01 (neg (PM_3_01 p q)) (disj (neg p) (neg q)))) :=
  L32 (.disj (.neg p) (.neg q)) (.neg (.disj (.neg p) (.neg q)))

theorem free_4_63 (p q : Formula) : DerivesC ((PM_4_01 (neg (imp p (neg q))) (PM_3_01 p q))) :=
  L35 (.neg (.disj (.neg p) (.neg q))) (.neg (.disj (.neg p) (.neg q)))

theorem free_4_67 (p q : Formula) : DerivesC ((PM_4_01 (neg (imp (neg p) (neg q))) (PM_3_01 (neg p) q))) :=
  L35 (.neg (.disj (.neg (.neg p)) (.neg q))) (.neg (.disj (.neg (.neg p)) (.neg q)))

end Principia.NoTaut.Search2

#print axioms Principia.NoTaut.Search2.free_2_03
#print axioms Principia.NoTaut.Search2.free_2_15
#print axioms Principia.NoTaut.Search2.free_2_17
#print axioms Principia.NoTaut.Search2.free_3_13
#print axioms Principia.NoTaut.Search2.free_3_22
#print axioms Principia.NoTaut.Search2.free_3_27
#print axioms Principia.NoTaut.Search2.free_3_3
#print axioms Principia.NoTaut.Search2.free_3_42
#print axioms Principia.NoTaut.Search2.free_4_51
#print axioms Principia.NoTaut.Search2.free_4_63
#print axioms Principia.NoTaut.Search2.free_4_67
