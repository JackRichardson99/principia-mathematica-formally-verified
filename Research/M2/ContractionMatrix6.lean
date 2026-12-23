import Research.M2.ContractionFree

/-
CL-104 · Four of the 38 undetermined Section A schemata need ∗1·2.
Experimental, AI-drafted, pending review by Codex.

Each six-valued matrix below validates ∗1·3–∗1·6, preserves ∗1·11 and refutes
one schema, so that schema is not derivable in `DerivesC` (Section A without
∗1·2). The matrices were found by `scripts/contraction/matrix_sat.py 6`,
after an affine multiplicative linear logic proof search predicted that
exactly these four of the 38 are not derivable. The search and the solver are
untrusted: Lean checks every case below.
-/
namespace Principia.NoTaut.M6
open Principia Principia.Formula

/-! ### Matrix N1 (6 values, designated [0]) refutes ∗4·86 -/
namespace N1
def nM : Fin 6 → Fin 6
  | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 4 | 4 => 3 | 5 => 1
def dM : Fin 6 → Fin 6 → Fin 6
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 3 | 1, 4 => 4 | 1, 5 => 0 | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 3 | 2, 4 => 4 | 2, 5 => 5 | 3, 0 => 0 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 3 | 3, 4 => 0 | 3, 5 => 0 | 4, 0 => 0 | 4, 1 => 4 | 4, 2 => 4 | 4, 3 => 0 | 4, 4 => 4 | 4, 5 => 0 | 5, 0 => 0 | 5, 1 => 0 | 5, 2 => 5 | 5, 3 => 0 | 5, 4 => 0 | 5, 5 => 0
def des : Fin 6 → Bool
  | 0 => true | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false
def mv (v : Nat → Fin 6) : Formula → Fin 6
  | .var i => v i
  | .neg p => nM (mv v p)
  | .disj p q => dM (mv v p) (mv v q)
def env (a b c d : Fin 6) : Nat → Fin 6
  | 0 => a | 1 => b | 2 => c | _ => d

theorem sound {p : Formula} (h : DerivesC p) (v : Nat → Fin 6) : des (mv v p) = true := by
  induction h with
  | add p q => dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; revert a b; decide
  | perm p q => dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; revert a b; decide
  | assoc p q r =>
    dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; generalize mv v r = c
    revert a b c; decide
  | sum p q r =>
    dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; generalize mv v r = c
    revert a b c; decide
  | @mp p q _ _ ih1 ih2 =>
    dsimp only [imp, mv] at ih1; revert ih1 ih2
    generalize mv v p = a; generalize mv v q = b; revert a b; decide

theorem needs_taut_4_86 : ¬ DerivesC ((fun p q r => (imp (PM_4_01 p q) (PM_4_01 (PM_4_01 p r) (PM_4_01 q r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 1 5 3 0)) (by decide)

/-- The same schema is derivable with ∗1·2, so ∗1·2 is needed for it. -/
theorem derivable_4_86 : Derives ((fun p q r => (imp (PM_4_01 p q) (PM_4_01 (PM_4_01 p r) (PM_4_01 q r)))) (var 0) (var 1) (var 2)) :=
  Principia.PM_4_86 (var 0) (var 1) (var 2)

end N1

/-! ### Matrix N2 (6 values, designated [0]) refutes ∗5·15 -/
namespace N2
def nM : Fin 6 → Fin 6
  | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 0 | 5 => 5
def dM : Fin 6 → Fin 6 → Fin 6
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => 0 | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 2 | 2, 5 => 0 | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 0 | 3, 4 => 3 | 3, 5 => 2 | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 4 | 4, 5 => 5 | 5, 0 => 0 | 5, 1 => 2 | 5, 2 => 0 | 5, 3 => 2 | 5, 4 => 5 | 5, 5 => 0
def des : Fin 6 → Bool
  | 0 => true | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false
def mv (v : Nat → Fin 6) : Formula → Fin 6
  | .var i => v i
  | .neg p => nM (mv v p)
  | .disj p q => dM (mv v p) (mv v q)
def env (a b c d : Fin 6) : Nat → Fin 6
  | 0 => a | 1 => b | 2 => c | _ => d

theorem sound {p : Formula} (h : DerivesC p) (v : Nat → Fin 6) : des (mv v p) = true := by
  induction h with
  | add p q => dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; revert a b; decide
  | perm p q => dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; revert a b; decide
  | assoc p q r =>
    dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; generalize mv v r = c
    revert a b c; decide
  | sum p q r =>
    dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; generalize mv v r = c
    revert a b c; decide
  | @mp p q _ _ ih1 ih2 =>
    dsimp only [imp, mv] at ih1; revert ih1 ih2
    generalize mv v p = a; generalize mv v q = b; revert a b; decide

theorem needs_taut_5_15 : ¬ DerivesC ((fun p q => (disj (PM_4_01 p q) (PM_4_01 p (neg q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 5 3 0 0)) (by decide)

/-- The same schema is derivable with ∗1·2, so ∗1·2 is needed for it. -/
theorem derivable_5_15 : Derives ((fun p q => (disj (PM_4_01 p q) (PM_4_01 p (neg q)))) (var 0) (var 1)) :=
  Principia.PM_5_15 (var 0) (var 1)

end N2

/-! ### Matrix N3 (6 values, designated [0]) refutes ∗5·35 -/
namespace N3
def nM : Fin 6 → Fin 6
  | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3
def dM : Fin 6 → Fin 6 → Fin 6
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 3 | 1, 4 => 0 | 1, 5 => 5 | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 3 | 2, 4 => 4 | 2, 5 => 5 | 3, 0 => 0 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 3 | 3, 4 => 0 | 3, 5 => 0 | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 4 | 4, 3 => 0 | 4, 4 => 0 | 4, 5 => 0 | 5, 0 => 0 | 5, 1 => 5 | 5, 2 => 5 | 5, 3 => 0 | 5, 4 => 0 | 5, 5 => 5
def des : Fin 6 → Bool
  | 0 => true | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false
def mv (v : Nat → Fin 6) : Formula → Fin 6
  | .var i => v i
  | .neg p => nM (mv v p)
  | .disj p q => dM (mv v p) (mv v q)
def env (a b c d : Fin 6) : Nat → Fin 6
  | 0 => a | 1 => b | 2 => c | _ => d

theorem sound {p : Formula} (h : DerivesC p) (v : Nat → Fin 6) : des (mv v p) = true := by
  induction h with
  | add p q => dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; revert a b; decide
  | perm p q => dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; revert a b; decide
  | assoc p q r =>
    dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; generalize mv v r = c
    revert a b c; decide
  | sum p q r =>
    dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; generalize mv v r = c
    revert a b c; decide
  | @mp p q _ _ ih1 ih2 =>
    dsimp only [imp, mv] at ih1; revert ih1 ih2
    generalize mv v p = a; generalize mv v q = b; revert a b; decide

theorem needs_taut_5_35 : ¬ DerivesC ((fun p q r => (imp (PM_3_01 (imp p q) (imp p r)) (imp p (PM_4_01 q r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 1 5 3 0)) (by decide)

/-- The same schema is derivable with ∗1·2, so ∗1·2 is needed for it. -/
theorem derivable_5_35 : Derives ((fun p q r => (imp (PM_3_01 (imp p q) (imp p r)) (imp p (PM_4_01 q r)))) (var 0) (var 1) (var 2)) :=
  Principia.PM_5_35 (var 0) (var 1) (var 2)

end N3

/-! ### Matrix N4 (6 values, designated [0]) refutes ∗5·501 -/
namespace N4
def nM : Fin 6 → Fin 6
  | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 5 | 4 => 0 | 5 => 3
def dM : Fin 6 → Fin 6 → Fin 6
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 0 | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 2 | 2, 4 => 2 | 2, 5 => 0 | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 3 | 3, 4 => 3 | 3, 5 => 0 | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 4 | 4, 5 => 5 | 5, 0 => 0 | 5, 1 => 0 | 5, 2 => 0 | 5, 3 => 0 | 5, 4 => 5 | 5, 5 => 0
def des : Fin 6 → Bool
  | 0 => true | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false
def mv (v : Nat → Fin 6) : Formula → Fin 6
  | .var i => v i
  | .neg p => nM (mv v p)
  | .disj p q => dM (mv v p) (mv v q)
def env (a b c d : Fin 6) : Nat → Fin 6
  | 0 => a | 1 => b | 2 => c | _ => d

theorem sound {p : Formula} (h : DerivesC p) (v : Nat → Fin 6) : des (mv v p) = true := by
  induction h with
  | add p q => dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; revert a b; decide
  | perm p q => dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; revert a b; decide
  | assoc p q r =>
    dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; generalize mv v r = c
    revert a b c; decide
  | sum p q r =>
    dsimp only [imp, mv]; generalize mv v p = a; generalize mv v q = b; generalize mv v r = c
    revert a b c; decide
  | @mp p q _ _ ih1 ih2 =>
    dsimp only [imp, mv] at ih1; revert ih1 ih2
    generalize mv v p = a; generalize mv v q = b; revert a b; decide

theorem needs_taut_5_501 : ¬ DerivesC ((fun p q => (imp p (PM_4_01 q (PM_4_01 p q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 3 2 0 0)) (by decide)

/-- The same schema is derivable with ∗1·2, so ∗1·2 is needed for it. -/
theorem derivable_5_501 : Derives ((fun p q => (imp p (PM_4_01 q (PM_4_01 p q)))) (var 0) (var 1)) :=
  Principia.PM_5_501 (var 0) (var 1)

end N4

end Principia.NoTaut.M6

#print axioms Principia.NoTaut.M6.N1.sound
#print axioms Principia.NoTaut.M6.N1.needs_taut_4_86
#print axioms Principia.NoTaut.M6.N1.derivable_4_86
#print axioms Principia.NoTaut.M6.N2.sound
#print axioms Principia.NoTaut.M6.N2.needs_taut_5_15
#print axioms Principia.NoTaut.M6.N2.derivable_5_15
#print axioms Principia.NoTaut.M6.N3.sound
#print axioms Principia.NoTaut.M6.N3.needs_taut_5_35
#print axioms Principia.NoTaut.M6.N3.derivable_5_35
#print axioms Principia.NoTaut.M6.N4.sound
#print axioms Principia.NoTaut.M6.N4.needs_taut_5_501
#print axioms Principia.NoTaut.M6.N4.derivable_5_501
