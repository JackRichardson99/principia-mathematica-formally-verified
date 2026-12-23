import Solution

/-
CL-087 · Section A without ∗1·2 (Taut, "contraction"). Original calculus,
read only: `Solution.lean` is imported and not changed. AI-drafted, pending
review by Codex.

`DerivesC` is `Derives` with the `taut` constructor removed. Finite matrices that validate ∗1·3–∗1·6 and preserve ∗1·11 show, for each
Section A proposition they refute, that it is not derivable without ∗1·2.
The three-valued matrix M3 also refutes ∗1·2 itself (its independence is
Bernays's 1926 result; this matrix was found by exhaustive search here). A
proposition no matrix refutes is not thereby shown derivable without ∗1·2;
for those the only evidence is the 14 re-derivations at the end.
-/
namespace Principia.NoTaut
open Principia Principia.Formula

inductive DerivesC : Formula → Prop where
  | add (p q) : DerivesC (imp q (disj p q))
  | perm (p q) : DerivesC (imp (disj p q) (disj q p))
  | assoc (p q r) : DerivesC (imp (disj p (disj q r)) (disj q (disj p r)))
  | sum (p q r) : DerivesC (imp (imp q r) (imp (disj p q) (disj p r)))
  | mp {p q} : DerivesC (imp p q) → DerivesC p → DerivesC q

theorem DerivesC.toDerives {p : Formula} (h : DerivesC p) : Derives p := by
  induction h with
  | add p q => exact .add p q
  | perm p q => exact .perm p q
  | assoc p q r => exact .assoc p q r
  | sum p q r => exact .sum p q r
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2


/-! ### Matrix M3 (3 values, designated [0]) -/
namespace M3
def nM : Fin 3 → Fin 3
  | 0 => 1 | 1 => 0 | 2 => 2
def dM : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2 | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 0
def des : Fin 3 → Bool
  | 0 => true | 1 => false | 2 => false
def mv (v : Nat → Fin 3) : Formula → Fin 3
  | .var i => v i
  | .neg p => nM (mv v p)
  | .disj p q => dM (mv v p) (mv v q)
def env (a b c d : Fin 3) : Nat → Fin 3
  | 0 => a | 1 => b | 2 => c | _ => d

theorem sound {p : Formula} (h : DerivesC p) (v : Nat → Fin 3) : des (mv v p) = true := by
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

/-- ∗1·2 itself is not derivable from ∗1·3–∗1·6 and ∗1·11. -/
theorem taut_independent : ¬ DerivesC (imp (disj (var 0) (var 0)) (var 0)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_2_01 : ¬ DerivesC ((fun p => (imp (imp p (neg p)) (neg p))) (var 0)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_2_18 : ¬ DerivesC ((fun p => (imp (imp (neg p) p) p)) (var 0)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_2_4 : ¬ DerivesC ((fun p q => (imp (disj p (disj p q)) (disj p q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 1 0 0)) (by decide)

theorem needs_taut_2_41 : ¬ DerivesC ((fun p q => (imp (disj q (disj p q)) (disj p q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 1 2 0 0)) (by decide)

theorem needs_taut_2_42 : ¬ DerivesC ((fun p q => (imp (disj (neg p) (imp p q)) (imp p q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 1 0 0)) (by decide)

theorem needs_taut_2_43 : ¬ DerivesC ((fun p q => (imp (imp p (imp p q)) (imp p q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 1 0 0)) (by decide)

theorem needs_taut_2_6 : ¬ DerivesC ((fun p q => (imp (imp (neg p) q) (imp (imp p q) q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_2_61 : ¬ DerivesC ((fun p q => (imp (imp p q) (imp (imp (neg p) q) q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_2_62 : ¬ DerivesC ((fun p q => (imp (disj p q) (imp (imp p q) q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_2_621 : ¬ DerivesC ((fun p q => (imp (imp p q) (imp (disj p q) q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_2_63 : ¬ DerivesC ((fun p q => (imp (disj p q) (imp (disj (neg p) q) q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_2_64 : ¬ DerivesC ((fun p q => (imp (disj p q) (imp (disj p (neg q)) p))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_2_65 : ¬ DerivesC ((fun p q => (imp (imp p q) (imp (imp p (neg q)) (neg p)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_2_73 : ¬ DerivesC ((fun p q r => (imp (imp p q) (imp (disj (disj p q) r) (disj q r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 2 1 0)) (by decide)

theorem needs_taut_2_74 : ¬ DerivesC ((fun p q r => (imp (imp q p) (imp (disj (disj p q) r) (disj p r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 2 1 0)) (by decide)

theorem needs_taut_2_75 : ¬ DerivesC ((fun p q r => (imp (disj p q) (imp (disj p (imp q r)) (disj p r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 2 1 0)) (by decide)

theorem needs_taut_2_76 : ¬ DerivesC ((fun p q r => (imp (disj p (imp q r)) (imp (disj p q) (disj p r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 2 1 0)) (by decide)

theorem needs_taut_2_77 : ¬ DerivesC ((fun p q r => (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 2 1 0)) (by decide)

theorem needs_taut_2_81 : ¬ DerivesC ((fun p q r s => (imp (imp q (imp r s))
      (imp (disj p q) (imp (disj p r) (disj p s))))) (var 0) (var 1) (var 2) (var 3)) := fun h =>
  absurd (sound h (env 2 2 2 1)) (by decide)

theorem needs_taut_2_82 : ¬ DerivesC ((fun p q r s => (imp (disj (disj p q) r)
      (imp (disj (disj p (neg r)) s) (disj (disj p q) s)))) (var 0) (var 1) (var 2) (var 3)) := fun h =>
  absurd (sound h (env 2 1 2 1)) (by decide)

theorem needs_taut_2_83 : ¬ DerivesC ((fun p q r s => (imp (imp p (imp q r)) (imp (imp p (imp r s)) (imp p (imp q s))))) (var 0) (var 1) (var 2) (var 3)) := fun h =>
  absurd (sound h (env 2 0 2 1)) (by decide)

theorem needs_taut_3_43 : ¬ DerivesC ((fun p q r => (imp (PM_3_01 (imp p q) (imp p r)) (imp p (PM_3_01 q r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 2 2 0)) (by decide)

theorem needs_taut_3_44 : ¬ DerivesC ((fun p q r => (imp (PM_3_01 (imp q p) (imp r p)) (imp (disj q r) p))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 2 2 0)) (by decide)

theorem needs_taut_4_24 : ¬ DerivesC ((fun p => (PM_4_01 p (PM_3_01 p p))) (var 0)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_4_25 : ¬ DerivesC ((fun p => (PM_4_01 p (disj p p))) (var 0)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_4_4 : ¬ DerivesC ((fun p q r => (PM_4_01 (PM_3_01 p (disj q r)) (disj (PM_3_01 p q) (PM_3_01 p r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_4_41 : ¬ DerivesC ((fun p q r => (PM_4_01 (disj p (PM_3_01 q r)) (PM_3_01 (disj p q) (disj p r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 1 1 0)) (by decide)

theorem needs_taut_4_42 : ¬ DerivesC ((fun p q => (PM_4_01 p (disj (PM_3_01 p q) (PM_3_01 p (neg q))))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_4_43 : ¬ DerivesC ((fun p q => (PM_4_01 p (PM_3_01 (disj p q) (disj p (neg q))))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_4_44 : ¬ DerivesC ((fun p q => (PM_4_01 p (disj p (PM_3_01 p q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_4_45 : ¬ DerivesC ((fun p q => (PM_4_01 p (PM_3_01 p (disj p q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 1 0 0)) (by decide)

theorem needs_taut_4_7 : ¬ DerivesC ((fun p q => (PM_4_01 (imp p q) (imp p (PM_3_01 p q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_4_71 : ¬ DerivesC ((fun p q => (PM_4_01 (imp p q) (PM_4_01 p (PM_3_01 p q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_4_72 : ¬ DerivesC ((fun p q => (PM_4_01 (imp p q) (PM_4_01 q (disj p q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_4_76 : ¬ DerivesC ((fun p q r => (PM_4_01 (PM_3_01 (imp p q) (imp p r)) (imp p (PM_3_01 q r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 1 1 0)) (by decide)

theorem needs_taut_4_77 : ¬ DerivesC ((fun p q r => (PM_4_01 (PM_3_01 (imp q p) (imp r p)) (imp (disj q r) p))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_4_78 : ¬ DerivesC ((fun p q r => (PM_4_01 (disj (imp p q) (imp p r)) (imp p (disj q r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 1 1 0)) (by decide)

theorem needs_taut_4_79 : ¬ DerivesC ((fun p q r => (PM_4_01 (disj (imp q p) (imp r p)) (imp (PM_3_01 q r) p))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_4_8 : ¬ DerivesC ((fun p => (PM_4_01 (imp p (neg p)) (neg p))) (var 0)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_4_81 : ¬ DerivesC ((fun p => (PM_4_01 (imp (neg p) p) p)) (var 0)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_4_82 : ¬ DerivesC ((fun p q => (PM_4_01 (PM_3_01 (imp p q) (imp p (neg q))) (neg p))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_4_83 : ¬ DerivesC ((fun p q => (PM_4_01 (PM_3_01 (imp p q) (imp (neg p) q)) q)) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_5_16 : ¬ DerivesC ((fun p q => (neg (PM_3_01 (PM_4_01 p q) (PM_4_01 p (neg q))))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_5_18 : ¬ DerivesC ((fun p q => (PM_4_01 (PM_4_01 p q) (neg (PM_4_01 p (neg q))))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_5_19 : ¬ DerivesC ((fun p => (neg (PM_4_01 p (neg p)))) (var 0)) := fun h =>
  absurd (sound h (env 2 0 0 0)) (by decide)

theorem needs_taut_5_23 : ¬ DerivesC ((fun p q => (PM_4_01 (PM_4_01 p q)
      (disj (PM_3_01 p q) (PM_3_01 (neg p) (neg q))))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_5_24 : ¬ DerivesC ((fun p q => (PM_4_01 (neg (disj (PM_3_01 p q) (PM_3_01 (neg p) (neg q))))
      (disj (PM_3_01 p (neg q)) (PM_3_01 q (neg p))))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_5_25 : ¬ DerivesC ((fun p q => (PM_4_01 (disj p q) (imp (imp p q) q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_5_3 : ¬ DerivesC ((fun p q r => (PM_4_01 (imp (PM_3_01 p q) r) (imp (PM_3_01 p q) (PM_3_01 p r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 0 2 0)) (by decide)

theorem needs_taut_5_32 : ¬ DerivesC ((fun p q r => (PM_4_01 (imp p (PM_4_01 q r)) (PM_4_01 (PM_3_01 p q) (PM_3_01 p r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 0 2 0)) (by decide)

theorem needs_taut_5_33 : ¬ DerivesC ((fun p q r => (PM_4_01 (PM_3_01 p (imp q r)) (PM_3_01 p (imp (PM_3_01 p q) r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 0 2 0)) (by decide)

theorem needs_taut_5_36 : ¬ DerivesC ((fun p q => (PM_4_01 (PM_3_01 p (PM_4_01 p q)) (PM_3_01 q (PM_4_01 p q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 0 2 0 0)) (by decide)

theorem needs_taut_5_4 : ¬ DerivesC ((fun p q => (PM_4_01 (imp p (imp p q)) (imp p q))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 1 0 0)) (by decide)

theorem needs_taut_5_41 : ¬ DerivesC ((fun p q r => (PM_4_01 (imp (imp p q) (imp p r)) (imp p (imp q r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 2 1 0)) (by decide)

theorem needs_taut_5_42 : ¬ DerivesC ((fun p q r => (PM_4_01 (imp p (imp q r)) (imp p (imp q (PM_3_01 p r))))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 0 2 0)) (by decide)

theorem needs_taut_5_44 : ¬ DerivesC ((fun p q r => (imp (imp p q) (PM_4_01 (imp p r) (imp p (PM_3_01 q r))))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 2 2 0)) (by decide)

theorem needs_taut_5_53 : ¬ DerivesC ((fun p q r s => (PM_4_01 (imp (disj (disj p q) r) s) (PM_4_34 (imp p s) (imp q s) (imp r s)))) (var 0) (var 1) (var 2) (var 3)) := fun h =>
  absurd (sound h (env 0 0 0 2)) (by decide)

theorem needs_taut_5_61 : ¬ DerivesC ((fun p q => (PM_4_01 (PM_3_01 (disj p q) (neg q)) (PM_3_01 p (neg q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_5_62 : ¬ DerivesC ((fun p q => (PM_4_01 (disj (PM_3_01 p q) (neg q)) (disj p (neg q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_5_63 : ¬ DerivesC ((fun p q => (PM_4_01 (disj p q) (disj p (PM_3_01 (neg p) q)))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 2 0 0)) (by decide)

theorem needs_taut_5_7 : ¬ DerivesC ((fun p q r => (PM_4_01 (PM_4_01 (disj p r) (disj q r)) (disj r (PM_4_01 p q)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 1 2 2 0)) (by decide)

theorem needs_taut_5_71 : ¬ DerivesC ((fun p q r => (imp (imp q (neg r)) (PM_4_01 (PM_3_01 (disj p q) r) (PM_3_01 p r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 2 2 0)) (by decide)

theorem needs_taut_5_74 : ¬ DerivesC ((fun p q r => (PM_4_01 (imp p (PM_4_01 q r)) (PM_4_01 (imp p q) (imp p r)))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 2 1 2 0)) (by decide)

end M3

/-! ### Matrix M4a (4 values, designated [0]) -/
namespace M4a
def nM : Fin 4 → Fin 4
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
def dM : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 3 | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 0 | 3, 0 => 0 | 3, 1 => 3 | 3, 2 => 0 | 3, 3 => 3
def des : Fin 4 → Bool
  | 0 => true | 1 => false | 2 => false | 3 => false
def mv (v : Nat → Fin 4) : Formula → Fin 4
  | .var i => v i
  | .neg p => nM (mv v p)
  | .disj p q => dM (mv v p) (mv v q)
def env (a b c d : Fin 4) : Nat → Fin 4
  | 0 => a | 1 => b | 2 => c | _ => d

theorem sound {p : Formula} (h : DerivesC p) (v : Nat → Fin 4) : des (mv v p) = true := by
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

theorem needs_taut_2_69 : ¬ DerivesC ((fun p q => (imp (imp (imp p q) q) (imp (imp q p) p))) (var 0) (var 1)) := fun h =>
  absurd (sound h (env 2 3 0 0)) (by decide)

end M4a

/-! ### Matrix M4b (4 values, designated [0]) -/
namespace M4b
def nM : Fin 4 → Fin 4
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
def dM : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 0 | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 3 | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 3 | 3, 3 => 0
def des : Fin 4 → Bool
  | 0 => true | 1 => false | 2 => false | 3 => false
def mv (v : Nat → Fin 4) : Formula → Fin 4
  | .var i => v i
  | .neg p => nM (mv v p)
  | .disj p q => dM (mv v p) (mv v q)
def env (a b c d : Fin 4) : Nat → Fin 4
  | 0 => a | 1 => b | 2 => c | _ => d

theorem sound {p : Formula} (h : DerivesC p) (v : Nat → Fin 4) : des (mv v p) = true := by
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

theorem needs_taut_5_75 : ¬ DerivesC ((fun p q r => (imp (PM_3_01 (imp r (neg q)) (PM_4_01 p (disj q r))) (PM_4_01 (PM_3_01 p (neg q)) r))) (var 0) (var 1) (var 2)) := fun h =>
  absurd (sound h (env 1 1 1 0)) (by decide)

end M4b

/-! ## The 14 Section A proofs that do not use ∗1·2, rechecked in `DerivesC`.
Each is copied from `Solution.lean`, with `Derives` read as `DerivesC`. -/

theorem C_PM_2_05 (p q r : Formula) :
    DerivesC (imp (imp q r) (imp (imp p q) (imp p r))) := by
  exact DerivesC.sum (neg p) q r

theorem C_PM_2_07 (p : Formula) : DerivesC (imp p (disj p p)) := by
  exact DerivesC.add p p

theorem C_PM_2_04 (p q r : Formula) :
    DerivesC (imp (imp p (imp q r)) (imp q (imp p r))) :=
  DerivesC.assoc (neg p) (neg q) r

theorem C_PM_2_06 (p q r : Formula) :
    DerivesC (imp (imp p q) (imp (imp q r) (imp p r))) :=
  by
    have l1 := C_PM_2_04 (imp q r) (imp p q) (imp p r)
    have l2 := C_PM_2_05 p q r
    exact DerivesC.mp l1 l2

theorem C_PM_2_02 (p q : Formula) : DerivesC (imp q (imp p q)) :=
  DerivesC.add (neg p) q

theorem C_PM_2_2 (p q : Formula) : DerivesC (imp p (disj p q)) :=
  DerivesC.mp (DerivesC.mp (C_PM_2_05 p (disj q p) (disj p q)) (DerivesC.perm q p)) (DerivesC.add q p)

theorem C_PM_2_21 (p q : Formula) : DerivesC (imp (neg p) (imp p q)) :=
  C_PM_2_2 (neg p) q

theorem C_PM_2_24 (p q : Formula) : DerivesC (imp p (imp (neg p) q)) :=
  DerivesC.mp (C_PM_2_04 (neg p) p q) (C_PM_2_21 p q)

theorem C_PM_2_3 (p q r : Formula) : DerivesC (imp (disj p (disj q r)) (disj p (disj r q))) :=
  DerivesC.mp (DerivesC.sum p (disj q r) (disj r q)) (DerivesC.perm q r)

theorem C_PM_2_31 (p q r : Formula) :
    DerivesC (imp (disj p (disj q r)) (disj (disj p q) r)) := by
  have h := DerivesC.mp (DerivesC.mp (C_PM_2_05 _ _ _) (DerivesC.assoc p r q)) (C_PM_2_3 p q r)
  exact DerivesC.mp (DerivesC.mp (C_PM_2_05 _ _ _) (DerivesC.perm r (disj p q))) h

theorem C_PM_2_32 (p q r : Formula) :
    DerivesC (imp (disj (disj p q) r) (disj p (disj q r))) := by
  have h := DerivesC.mp (DerivesC.mp (C_PM_2_05 _ _ _) (DerivesC.assoc r p q)) (DerivesC.perm (disj p q) r)
  exact DerivesC.mp (DerivesC.mp (C_PM_2_05 _ _ _) (C_PM_2_3 p r q)) h

theorem C_PM_2_36 (p q r : Formula) :
    DerivesC (imp (imp q r) (imp (disj p q) (disj r p))) := by
  have h := DerivesC.mp (C_PM_2_05 (disj p q) _ _) (DerivesC.perm p r)
  exact DerivesC.mp (DerivesC.mp (C_PM_2_05 _ _ _) h) (DerivesC.sum p q r)

theorem C_PM_2_37 (p q r : Formula) :
    DerivesC (imp (imp q r) (imp (disj q p) (disj p r))) := by
  have h := DerivesC.mp (C_PM_2_06 _ _ (disj p r)) (DerivesC.perm q p)
  exact DerivesC.mp (DerivesC.mp (C_PM_2_05 _ _ _) h) (DerivesC.sum p q r)

theorem C_PM_2_38 (p q r : Formula) :
    DerivesC (imp (imp q r) (imp (disj q p) (disj r p))) := by
  have h := DerivesC.mp (C_PM_2_06 _ _ (disj r p)) (DerivesC.perm q p)
  exact DerivesC.mp (DerivesC.mp (C_PM_2_05 _ _ _) h) (C_PM_2_36 p q r)

end Principia.NoTaut

#print axioms Principia.NoTaut.DerivesC.toDerives
#print axioms Principia.NoTaut.M3.sound
#print axioms Principia.NoTaut.M4a.sound
#print axioms Principia.NoTaut.M4b.sound
#print axioms Principia.NoTaut.M3.taut_independent
#print axioms Principia.NoTaut.M3.needs_taut_2_01
#print axioms Principia.NoTaut.M3.needs_taut_2_18
#print axioms Principia.NoTaut.M3.needs_taut_2_4
#print axioms Principia.NoTaut.M3.needs_taut_2_41
#print axioms Principia.NoTaut.M3.needs_taut_2_42
#print axioms Principia.NoTaut.M3.needs_taut_2_43
#print axioms Principia.NoTaut.M3.needs_taut_2_6
#print axioms Principia.NoTaut.M3.needs_taut_2_61
#print axioms Principia.NoTaut.M3.needs_taut_2_62
#print axioms Principia.NoTaut.M3.needs_taut_2_621
#print axioms Principia.NoTaut.M3.needs_taut_2_63
#print axioms Principia.NoTaut.M3.needs_taut_2_64
#print axioms Principia.NoTaut.M3.needs_taut_2_65
#print axioms Principia.NoTaut.M3.needs_taut_2_73
#print axioms Principia.NoTaut.M3.needs_taut_2_74
#print axioms Principia.NoTaut.M3.needs_taut_2_75
#print axioms Principia.NoTaut.M3.needs_taut_2_76
#print axioms Principia.NoTaut.M3.needs_taut_2_77
#print axioms Principia.NoTaut.M3.needs_taut_2_81
#print axioms Principia.NoTaut.M3.needs_taut_2_82
#print axioms Principia.NoTaut.M3.needs_taut_2_83
#print axioms Principia.NoTaut.M3.needs_taut_3_43
#print axioms Principia.NoTaut.M3.needs_taut_3_44
#print axioms Principia.NoTaut.M3.needs_taut_4_24
#print axioms Principia.NoTaut.M3.needs_taut_4_25
#print axioms Principia.NoTaut.M3.needs_taut_4_4
#print axioms Principia.NoTaut.M3.needs_taut_4_41
#print axioms Principia.NoTaut.M3.needs_taut_4_42
#print axioms Principia.NoTaut.M3.needs_taut_4_43
#print axioms Principia.NoTaut.M3.needs_taut_4_44
#print axioms Principia.NoTaut.M3.needs_taut_4_45
#print axioms Principia.NoTaut.M3.needs_taut_4_7
#print axioms Principia.NoTaut.M3.needs_taut_4_71
#print axioms Principia.NoTaut.M3.needs_taut_4_72
#print axioms Principia.NoTaut.M3.needs_taut_4_76
#print axioms Principia.NoTaut.M3.needs_taut_4_77
#print axioms Principia.NoTaut.M3.needs_taut_4_78
#print axioms Principia.NoTaut.M3.needs_taut_4_79
#print axioms Principia.NoTaut.M3.needs_taut_4_8
#print axioms Principia.NoTaut.M3.needs_taut_4_81
#print axioms Principia.NoTaut.M3.needs_taut_4_82
#print axioms Principia.NoTaut.M3.needs_taut_4_83
#print axioms Principia.NoTaut.M3.needs_taut_5_16
#print axioms Principia.NoTaut.M3.needs_taut_5_18
#print axioms Principia.NoTaut.M3.needs_taut_5_19
#print axioms Principia.NoTaut.M3.needs_taut_5_23
#print axioms Principia.NoTaut.M3.needs_taut_5_24
#print axioms Principia.NoTaut.M3.needs_taut_5_25
#print axioms Principia.NoTaut.M3.needs_taut_5_3
#print axioms Principia.NoTaut.M3.needs_taut_5_32
#print axioms Principia.NoTaut.M3.needs_taut_5_33
#print axioms Principia.NoTaut.M3.needs_taut_5_36
#print axioms Principia.NoTaut.M3.needs_taut_5_4
#print axioms Principia.NoTaut.M3.needs_taut_5_41
#print axioms Principia.NoTaut.M3.needs_taut_5_42
#print axioms Principia.NoTaut.M3.needs_taut_5_44
#print axioms Principia.NoTaut.M3.needs_taut_5_53
#print axioms Principia.NoTaut.M3.needs_taut_5_61
#print axioms Principia.NoTaut.M3.needs_taut_5_62
#print axioms Principia.NoTaut.M3.needs_taut_5_63
#print axioms Principia.NoTaut.M3.needs_taut_5_7
#print axioms Principia.NoTaut.M3.needs_taut_5_71
#print axioms Principia.NoTaut.M3.needs_taut_5_74
#print axioms Principia.NoTaut.M4a.needs_taut_2_69
#print axioms Principia.NoTaut.M4b.needs_taut_5_75
#print axioms Principia.NoTaut.C_PM_2_02
#print axioms Principia.NoTaut.C_PM_2_04
#print axioms Principia.NoTaut.C_PM_2_05
#print axioms Principia.NoTaut.C_PM_2_06
#print axioms Principia.NoTaut.C_PM_2_07
#print axioms Principia.NoTaut.C_PM_2_2
#print axioms Principia.NoTaut.C_PM_2_21
#print axioms Principia.NoTaut.C_PM_2_24
#print axioms Principia.NoTaut.C_PM_2_3
#print axioms Principia.NoTaut.C_PM_2_31
#print axioms Principia.NoTaut.C_PM_2_32
#print axioms Principia.NoTaut.C_PM_2_36
#print axioms Principia.NoTaut.C_PM_2_37
#print axioms Principia.NoTaut.C_PM_2_38
