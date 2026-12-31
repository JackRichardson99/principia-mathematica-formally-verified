import Research.M2.Separation911
import Research.M2.ContractionClassification

/-
CL-119 · Existential contraction: two failed routes, checked. Experimental,
AI-drafted, pending review by Codex. Nothing here shows that XTrace fails to
derive CR; the question stays open.

1. A cut through excluded middle, as in `DR_extended`, cannot supply CR by
   ∗1·2-free propositional reasoning. Excluded middle for P is derivable in
   XTrace, and every ∗1·2-free schema transports to quantified formulas
   (`S911.transportC`). But (∼p ∨ p) ⊃ ((p ∨ p) ⊃ p) is not derivable without
   ∗1·2: the matrix M3 refutes it at p = 2 (`em_cut_needs_taut`). Any XTrace
   derivation of CR must therefore use the quantifier rules on P itself.
2. The obvious lifting of M3 to quantified formulas (elementary formulas
   classical, every quantified formula the third value) is not a model of
   XTrace: it gives every ∗9·11 instance with a true antecedent the
   non-designated value (`const_lift_refutes_911`).
-/
namespace M2.SectionB.CA911
open Principia Principia.Formula Principia.NoTaut

/-- (∼p ∨ p) ⊃ ((p ∨ p) ⊃ p) needs ∗1·2. -/
theorem em_cut_needs_taut :
    ¬ DerivesC (imp (disj (neg (var 0)) (var 0)) (imp (disj (var 0) (var 0)) (var 0))) := fun h =>
  absurd (M3.sound h (M3.env 2 0 0 0)) (by decide)

/-- Excluded middle itself is free of ∗1·2, so the obstacle is the second half. -/
theorem em_free : DerivesC (disj (neg (var 0)) (var 0)) := Search.free_2_1 (var 0)

open M2 M2.SectionB in
/-- The constant lifting: elementary formulas take their classical value
    (0 true, 1 false) under a valuation of atoms, and every formula with a
    quantifier takes the third value 2. -/
def constLift (val : T → Bool) : F → Fin 3
  | .atom t => if val t then 0 else 1
  | .neg p => M3.nM (constLift val p)
  | .disj p r => M3.dM (constLift val p) (constLift val r)
  | .bind _ _ _ => 2

open M2 M2.SectionB in
/-- Under the constant lifting, an implication from a true elementary formula
    to any quantified formula is not designated. So every ∗9·11 instance whose
    two instances are true is refuted, and the lifting is not a model. -/
theorem const_lift_refutes_911 (val : T → Bool) (l : F) (q : Q) (k : Ty) (u : F)
    (h : constLift val l = 0) :
    constLift val (impliesF l (.bind q k u)) = 2 := by
  simp [constLift, h, M3.nM, M3.dM]

end M2.SectionB.CA911

#print axioms M2.SectionB.CA911.em_cut_needs_taut
#print axioms M2.SectionB.CA911.em_free
#print axioms M2.SectionB.CA911.const_lift_refutes_911
