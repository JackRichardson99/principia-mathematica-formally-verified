import Research.M2.ContractionClassification

/-
CL-094 · Section A proofs that become free of ∗1·2 once the search results
are available. Each is the proof in `Solution.lean`, copied with `Derives`
read as `DerivesC` and with every cited proposition replaced by its
∗1·2-free version: a `Search.free_…` theorem or another copy here. Lean
checks every copy. AI-drafted, pending review by Codex.
-/
namespace Principia.NoTaut.Lift
open Principia Principia.Formula Principia.NoTaut

theorem D_PM_2_05 (p q r : Formula) :
    DerivesC (imp (imp q r) (imp (imp p q) (imp p r))) := by
  exact DerivesC.sum (neg p) q r

theorem D_PM_2_07 (p : Formula) : DerivesC (imp p (disj p p)) := by
  exact DerivesC.add p p

theorem D_PM_2_04 (p q r : Formula) :
    DerivesC (imp (imp p (imp q r)) (imp q (imp p r))) :=
  DerivesC.assoc (neg p) (neg q) r

theorem D_PM_2_06 (p q r : Formula) :
    DerivesC (imp (imp p q) (imp (imp q r) (imp p r))) :=
  by
    have l1 := D_PM_2_04 (imp q r) (imp p q) (imp p r)
    have l2 := D_PM_2_05 p q r
    exact DerivesC.mp l1 l2

theorem D_PM_2_02 (p q : Formula) : DerivesC (imp q (imp p q)) :=
  DerivesC.add (neg p) q

theorem D_PM_2_13 (p : Formula) : DerivesC (disj p (neg (neg (neg p)))) :=
  DerivesC.mp (DerivesC.mp (DerivesC.sum p (neg p) (neg (neg (neg p)))) (Search.free_2_12 (neg p))) (Search.free_2_11 p)

theorem D_PM_2_14 (p : Formula) : DerivesC (imp (neg (neg p)) p) :=
  DerivesC.mp (DerivesC.perm p (neg (neg (neg p)))) (D_PM_2_13 p)

theorem D_PM_2_2 (p q : Formula) : DerivesC (imp p (disj p q)) :=
  DerivesC.mp (DerivesC.mp (D_PM_2_05 p (disj q p) (disj p q)) (DerivesC.perm q p)) (DerivesC.add q p)

theorem D_PM_2_21 (p q : Formula) : DerivesC (imp (neg p) (imp p q)) :=
  D_PM_2_2 (neg p) q

theorem D_PM_2_24 (p q : Formula) : DerivesC (imp p (imp (neg p) q)) :=
  DerivesC.mp (D_PM_2_04 (neg p) p q) (D_PM_2_21 p q)

theorem D_PM_2_3 (p q r : Formula) : DerivesC (imp (disj p (disj q r)) (disj p (disj r q))) :=
  DerivesC.mp (DerivesC.sum p (disj q r) (disj r q)) (DerivesC.perm q r)

theorem D_PM_2_31 (p q r : Formula) :
    DerivesC (imp (disj p (disj q r)) (disj (disj p q) r)) := by
  have h := DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) (DerivesC.assoc p r q)) (D_PM_2_3 p q r)
  exact DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) (DerivesC.perm r (disj p q))) h

theorem D_PM_2_32 (p q r : Formula) :
    DerivesC (imp (disj (disj p q) r) (disj p (disj q r))) := by
  have h := DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) (DerivesC.assoc r p q)) (DerivesC.perm (disj p q) r)
  exact DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) (D_PM_2_3 p r q)) h

theorem D_PM_2_36 (p q r : Formula) :
    DerivesC (imp (imp q r) (imp (disj p q) (disj r p))) := by
  have h := DerivesC.mp (D_PM_2_05 (disj p q) _ _) (DerivesC.perm p r)
  exact DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) h) (DerivesC.sum p q r)

theorem D_PM_2_37 (p q r : Formula) :
    DerivesC (imp (imp q r) (imp (disj q p) (disj p r))) := by
  have h := DerivesC.mp (D_PM_2_06 _ _ (disj p r)) (DerivesC.perm q p)
  exact DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) h) (DerivesC.sum p q r)

theorem D_PM_2_38 (p q r : Formula) :
    DerivesC (imp (imp q r) (imp (disj q p) (disj r p))) := by
  have h := DerivesC.mp (D_PM_2_06 _ _ (disj r p)) (DerivesC.perm q p)
  exact DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) h) (D_PM_2_36 p q r)

theorem D_PM_2_45 (p q : Formula) :
    DerivesC (imp (neg (disj p q)) (neg p)) :=
  DerivesC.mp (Search.free_2_16 _ _) (D_PM_2_2 p q)

theorem D_PM_2_46 (p q : Formula) :
    DerivesC (imp (neg (disj p q)) (neg q)) :=
  DerivesC.mp (Search.free_2_16 _ _) (DerivesC.add p q)

theorem D_PM_2_53 (p q : Formula) : DerivesC (imp (disj p q) (imp (neg p) q)) :=
  DerivesC.mp (D_PM_2_38 q _ _) (Search.free_2_12 p)

theorem D_PM_2_54 (p q : Formula) : DerivesC (imp (imp (neg p) q) (disj p q)) :=
  DerivesC.mp (D_PM_2_38 q _ _) (D_PM_2_14 p)

theorem D_PM_2_55 (p q : Formula) : DerivesC (imp (neg p) (imp (disj p q) q)) :=
  DerivesC.mp (D_PM_2_04 _ _ _) (D_PM_2_53 p q)

theorem D_PM_2_56 (p q : Formula) : DerivesC (imp (neg q) (imp (disj p q) p)) :=
  DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) (DerivesC.mp (D_PM_2_06 _ _ p) (DerivesC.perm p q))) (D_PM_2_55 q p)

theorem D_PM_2_67 (p q : Formula) :
    DerivesC (imp (imp (disj p q) q) (imp p q)) := by
  -- (1) ∗2·54, Syll: ((p ∨ q) ⊃ q) ⊃ ((¬p ⊃ q) ⊃ q)
  have l1 := DerivesC.mp (D_PM_2_06 (imp (neg p) q) (disj p q) q) (D_PM_2_54 p q)
  -- (2) ∗2·24, Syll: ((¬p ⊃ q) ⊃ q) ⊃ (p ⊃ q)
  have l2 := DerivesC.mp (D_PM_2_06 p (imp (neg p) q) q) (D_PM_2_24 p q)
  -- (3) (1), (2), Syll
  exact DerivesC.mp (DerivesC.mp (D_PM_2_05 (imp (disj p q) q) _ _) l2) l1

theorem D_PM_2_68 (p q : Formula) :
    DerivesC (imp (imp (imp p q) q) (disj p q)) :=
  DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) (D_PM_2_54 p q)) (D_PM_2_67 (neg p) q)

theorem D_PM_2_8 (q r s : Formula) :
    DerivesC (imp (disj q r) (imp (disj (neg r) s) (disj q s))) := by
  have h := DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) (D_PM_2_53 r q)) (DerivesC.perm q r)
  exact DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) (D_PM_2_38 s (neg r) q)) h

theorem D_PM_3_03 (p q : Formula)
    (hp : DerivesC p) (hq : DerivesC q) : DerivesC (PM_3_01 p q) := by
  let a := disj (neg p) (neg q)
  -- (1) ∗2·11, instantiated at the elementary formula a.
  have line1 : DerivesC (disj a (neg a)) := Search.free_2_11 a
  -- (2) ∗2·32 regroups the disjunction; ∗1·01 reads it as implications.
  have line2 : DerivesC (imp p (imp q (neg a))) :=
    DerivesC.mp (D_PM_2_32 (neg p) (neg q) (neg a)) line1
  -- (3) ∗3·01 by definitional equality, not the result being proved.
  have line3 : DerivesC (imp p (imp q (PM_3_01 p q))) := line2
  have line4 : DerivesC (imp q (PM_3_01 p q)) := DerivesC.mp line3 hp
  exact DerivesC.mp line4 hq

theorem D_PM_3_24 (p : Formula) : DerivesC (neg (PM_3_01 p (neg p))) :=
  DerivesC.mp (Search.free_2_12 (disj (neg p) (neg (neg p)))) (Search.free_2_11 (neg p))

theorem D_PM_3_26 (p q : Formula) : DerivesC (imp (PM_3_01 p q) p) := by
  -- (1) ∗2·02 with q, p: p ⊃ (q ⊃ p), that is ¬p ∨ (¬q ∨ p)
  have l1 := D_PM_2_02 q p
  -- (2) ∗2·31: (¬p ∨ ¬q) ∨ p
  have l2 := DerivesC.mp (D_PM_2_31 (neg p) (neg q) p) l1
  -- (3) ∗2·53: ¬(¬p ∨ ¬q) ⊃ p
  exact DerivesC.mp (D_PM_2_53 (disj (neg p) (neg q)) p) l2

theorem D_PM_3_31 (p q r : Formula) :
    DerivesC (imp (imp p (imp q r)) (imp (PM_3_01 p q) r)) := by
  let h := imp p (imp q r)
  -- (1) ∗2·08: h ⊃ ¬p ∨ (¬q ∨ r)
  have l1 := Search.free_2_08 h
  -- (2) ∗2·31: h ⊃ (¬p ∨ ¬q) ∨ r
  have l2 := DerivesC.mp (DerivesC.mp (D_PM_2_05 h _ _) (D_PM_2_31 (neg p) (neg q) r)) l1
  -- (3) ∗2·53: h ⊃ (¬(¬p ∨ ¬q) ⊃ r)
  exact DerivesC.mp (DerivesC.mp (D_PM_2_05 h _ _) (D_PM_2_53 (disj (neg p) (neg q)) r)) l2

theorem D_PM_3_33 (p q r : Formula) :
    DerivesC (imp (PM_3_01 (imp p q) (imp q r)) (imp p r)) :=
  DerivesC.mp (D_PM_3_31 (imp p q) (imp q r) (imp p r)) (D_PM_2_06 p q r)

theorem D_PM_3_34 (p q r : Formula) :
    DerivesC (imp (PM_3_01 (imp q r) (imp p q)) (imp p r)) :=
  DerivesC.mp (D_PM_3_31 (imp q r) (imp p q) (imp p r)) (D_PM_2_05 p q r)

theorem D_PM_3_35 (p q : Formula) :
    DerivesC (imp (PM_3_01 p (imp p q)) q) :=
  DerivesC.mp (D_PM_3_31 p (imp p q) q) (Search.free_2_27 p q)

theorem D_PM_3_41 (p q r : Formula) :
    DerivesC (imp (imp p r) (imp (PM_3_01 p q) r)) :=
  DerivesC.mp (D_PM_2_06 (PM_3_01 p q) p r) (D_PM_3_26 p q)

theorem D_PM_3_45 (p q r : Formula) :
    DerivesC (imp (imp p q) (imp (PM_3_01 p r) (PM_3_01 q r))) := by
  -- (1) (p ⊃ q) ⊃ (¬q ⊃ ¬p)
  have l1 := Search.free_2_16 p q
  -- (2) (¬q ⊃ ¬p) ⊃ (¬q ∨ ¬r ⊃ ¬p ∨ ¬r)
  have l2 := D_PM_2_38 (neg r) (neg q) (neg p)
  -- (3) (¬q ∨ ¬r ⊃ ¬p ∨ ¬r) ⊃ (¬(¬p ∨ ¬r) ⊃ ¬(¬q ∨ ¬r))
  have l3 := Search.free_2_16 (disj (neg q) (neg r)) (disj (neg p) (neg r))
  have l4 := DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) l2) l1
  exact DerivesC.mp (DerivesC.mp (D_PM_2_05 _ _ _) l3) l4

theorem D_syll {a b c : Formula} (h₁ : DerivesC (imp a b)) (h₂ : DerivesC (imp b c)) :
    DerivesC (imp a c) :=
  DerivesC.mp (DerivesC.mp (D_PM_2_05 a b c) h₂) h₁

theorem D_eqv {a b : Formula} (h₁ : DerivesC (imp a b)) (h₂ : DerivesC (imp b a)) :
    DerivesC (PM_4_01 a b) :=
  D_PM_3_03 _ _ h₁ h₂

theorem D_PM_4_13 (p : Formula) : DerivesC (PM_4_01 p (neg (neg p))) :=
  D_eqv (Search.free_2_12 p) (D_PM_2_14 p)

theorem D_PM_4_2 (p : Formula) : DerivesC (PM_4_01 p p) :=
  D_eqv (Search.free_2_08 p) (Search.free_2_08 p)

theorem D_PM_4_31 (p q : Formula) : DerivesC (PM_4_01 (disj p q) (disj q p)) :=
  D_eqv (DerivesC.perm p q) (DerivesC.perm q p)

theorem D_PM_4_33 (p q r : Formula) :
    DerivesC (PM_4_01 (disj (disj p q) r) (disj p (disj q r))) :=
  D_eqv (D_PM_2_32 p q r) (D_PM_2_31 p q r)

theorem D_PM_4_5 (p q : Formula) :
    DerivesC (PM_4_01 (PM_3_01 p q) (neg (disj (neg p) (neg q)))) :=
  D_PM_4_2 (neg (disj (neg p) (neg q)))

theorem D_PM_4_6 (p q : Formula) :
    DerivesC (PM_4_01 (imp p q) (disj (neg p) q)) :=
  D_PM_4_2 (imp p q)

theorem D_PM_4_62 (p q : Formula) :
    DerivesC (PM_4_01 (imp p (neg q)) (disj (neg p) (neg q))) :=
  D_PM_4_6 p (neg q)

theorem D_PM_4_64 (p q : Formula) :
    DerivesC (PM_4_01 (imp (neg p) q) (disj p q)) :=
  D_eqv (D_PM_2_54 p q) (D_PM_2_53 p q)

theorem D_PM_4_66 (p q : Formula) :
    DerivesC (PM_4_01 (imp (neg p) (neg q)) (disj p (neg q))) :=
  D_PM_4_64 p (neg q)

theorem D_PM_5_31 (p q r : Formula) :
    DerivesC (imp (PM_3_01 r (imp p q)) (imp p (PM_3_01 q r))) :=
  DerivesC.mp (D_PM_3_31 _ _ _) (D_syll (Search.free_3_21 q r) (D_PM_2_05 p q (PM_3_01 q r)))

end Principia.NoTaut.Lift

#print axioms Principia.NoTaut.Lift.D_PM_2_05
#print axioms Principia.NoTaut.Lift.D_PM_2_07
#print axioms Principia.NoTaut.Lift.D_PM_2_04
#print axioms Principia.NoTaut.Lift.D_PM_2_06
#print axioms Principia.NoTaut.Lift.D_PM_2_02
#print axioms Principia.NoTaut.Lift.D_PM_2_13
#print axioms Principia.NoTaut.Lift.D_PM_2_14
#print axioms Principia.NoTaut.Lift.D_PM_2_2
#print axioms Principia.NoTaut.Lift.D_PM_2_21
#print axioms Principia.NoTaut.Lift.D_PM_2_24
#print axioms Principia.NoTaut.Lift.D_PM_2_3
#print axioms Principia.NoTaut.Lift.D_PM_2_31
#print axioms Principia.NoTaut.Lift.D_PM_2_32
#print axioms Principia.NoTaut.Lift.D_PM_2_36
#print axioms Principia.NoTaut.Lift.D_PM_2_37
#print axioms Principia.NoTaut.Lift.D_PM_2_38
#print axioms Principia.NoTaut.Lift.D_PM_2_45
#print axioms Principia.NoTaut.Lift.D_PM_2_46
#print axioms Principia.NoTaut.Lift.D_PM_2_53
#print axioms Principia.NoTaut.Lift.D_PM_2_54
#print axioms Principia.NoTaut.Lift.D_PM_2_55
#print axioms Principia.NoTaut.Lift.D_PM_2_56
#print axioms Principia.NoTaut.Lift.D_PM_2_67
#print axioms Principia.NoTaut.Lift.D_PM_2_68
#print axioms Principia.NoTaut.Lift.D_PM_2_8
#print axioms Principia.NoTaut.Lift.D_PM_3_03
#print axioms Principia.NoTaut.Lift.D_PM_3_24
#print axioms Principia.NoTaut.Lift.D_PM_3_26
#print axioms Principia.NoTaut.Lift.D_PM_3_31
#print axioms Principia.NoTaut.Lift.D_PM_3_33
#print axioms Principia.NoTaut.Lift.D_PM_3_34
#print axioms Principia.NoTaut.Lift.D_PM_3_35
#print axioms Principia.NoTaut.Lift.D_PM_3_41
#print axioms Principia.NoTaut.Lift.D_PM_3_45
#print axioms Principia.NoTaut.Lift.D_syll
#print axioms Principia.NoTaut.Lift.D_eqv
#print axioms Principia.NoTaut.Lift.D_PM_4_13
#print axioms Principia.NoTaut.Lift.D_PM_4_2
#print axioms Principia.NoTaut.Lift.D_PM_4_31
#print axioms Principia.NoTaut.Lift.D_PM_4_33
#print axioms Principia.NoTaut.Lift.D_PM_4_5
#print axioms Principia.NoTaut.Lift.D_PM_4_6
#print axioms Principia.NoTaut.Lift.D_PM_4_62
#print axioms Principia.NoTaut.Lift.D_PM_4_64
#print axioms Principia.NoTaut.Lift.D_PM_4_66
#print axioms Principia.NoTaut.Lift.D_PM_5_31
