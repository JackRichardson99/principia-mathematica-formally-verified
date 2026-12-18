import Calculus

/-!
# ∗1·5 (Assoc) is derivable from the other primitive propositions

Bernays (1926) showed that the associative principle ∗1·5 of *Principia Mathematica*,
`p ∨ (q ∨ r) ⊃ q ∨ (p ∨ r)`, follows from ∗1·2 Taut, ∗1·3 Add, ∗1·4 Perm and ∗1·6 Sum,
with detachment (∗1·11) and substitution.

Source: P. Bernays, "Axiomatische Untersuchung des Aussagen-Kalküls der
'Principia Mathematica'", *Mathematische Zeitschrift* 25 (1926), 305–320, §2,
"1. Derivation of Assoc from Taut, Add, Perm, Sum", in the English translation by
Richard Zach in *Universal Logic: An Anthology* (2012), pp. 43–58. The comments in
`DerivesR.assoc` carry Bernays's line numbers (1)–(19); his lines (17)–(19) restate
formulas (1) and (2) and combine them, which is the final `syll` step here.

`DerivesR` is `Principia.Derives` from `Calculus.lean` with the `assoc` constructor removed.
Because it has no constructor for ∗1·5, any proof of `DerivesR φ` is a derivation that never
cites Assoc. `derivesR_iff` then shows that dropping ∗1·5 loses no theorems.
-/

namespace Principia

open Formula

/-- The elementary fragment of `Calculus.lean` without ∗1·5: four primitive schemata and mp. -/
inductive DerivesR : Formula → Prop where
  | taut (p) : DerivesR (imp (disj p p) p) -- ∗1·2, p. 100
  | add (p q) : DerivesR (imp q (disj p q)) -- ∗1·3, p. 100
  | perm (p q) : DerivesR (imp (disj p q) (disj q p)) -- ∗1·4, p. 100
  | sum (p q r) : DerivesR (imp (imp q r) (imp (disj p q) (disj p r))) -- ∗1·6, p. 101
  | mp {p q} : DerivesR (imp p q) → DerivesR p → DerivesR q -- ∗1·11, pp. 99–100

namespace DerivesR

/-- Syllogism as a rule: Sum with `¬a` in the first place (the instance PM calls ∗2·05),
then detachment twice. Bernays uses this step without a line of its own. -/
theorem syll {a b c : Formula} (h₁ : DerivesR (imp a b)) (h₂ : DerivesR (imp b c)) :
    DerivesR (imp a c) :=
  DerivesR.mp (DerivesR.mp (DerivesR.sum (neg a) b c) h₂) h₁

/-- ∗1·5 from Taut, Add, Perm and Sum, line by line as in Bernays (1926), §2.
Here `X` in the comments stands for `q ∨ (p ∨ r)`. -/
theorem assoc (p q r : Formula) :
    DerivesR (imp (disj p (disj q r)) (disj q (disj p r))) := by
  -- (1) Add: r ⊃ p ∨ r
  have l1 : DerivesR (imp r (disj p r)) := DerivesR.add p r
  -- (2) Sum: (r ⊃ p ∨ r) ⊃ (q ∨ r ⊃ X)
  have l2 : DerivesR (imp (imp r (disj p r)) (imp (disj q r) (disj q (disj p r)))) :=
    DerivesR.sum q r (disj p r)
  -- (3) q ∨ r ⊃ X
  have l3 : DerivesR (imp (disj q r) (disj q (disj p r))) := DerivesR.mp l2 l1
  -- (4) Sum: (q ∨ r ⊃ X) ⊃ (p ∨ (q ∨ r) ⊃ p ∨ X)
  have l4 : DerivesR (imp (imp (disj q r) (disj q (disj p r)))
      (imp (disj p (disj q r)) (disj p (disj q (disj p r))))) :=
    DerivesR.sum p (disj q r) (disj q (disj p r))
  -- (5) p ∨ (q ∨ r) ⊃ p ∨ X
  have l5 : DerivesR (imp (disj p (disj q r)) (disj p (disj q (disj p r)))) :=
    DerivesR.mp l4 l3
  -- (6) Perm: p ∨ X ⊃ X ∨ p
  have l6 : DerivesR (imp (disj p (disj q (disj p r))) (disj (disj q (disj p r)) p)) :=
    DerivesR.perm p (disj q (disj p r))
  -- (7) p ∨ (q ∨ r) ⊃ X ∨ p, Bernays's formula (1)
  have l7 : DerivesR (imp (disj p (disj q r)) (disj (disj q (disj p r)) p)) := syll l5 l6
  -- (8) Add: p ⊃ r ∨ p
  have l8 : DerivesR (imp p (disj r p)) := DerivesR.add r p
  -- (9) Perm: r ∨ p ⊃ p ∨ r
  have l9 : DerivesR (imp (disj r p) (disj p r)) := DerivesR.perm r p
  -- (10) p ⊃ p ∨ r
  have l10 : DerivesR (imp p (disj p r)) := syll l8 l9
  -- (11) Add: p ∨ r ⊃ X
  have l11 : DerivesR (imp (disj p r) (disj q (disj p r))) := DerivesR.add q (disj p r)
  -- (12) p ⊃ X
  have l12 : DerivesR (imp p (disj q (disj p r))) := syll l10 l11
  -- (13) Sum: (p ⊃ X) ⊃ (X ∨ p ⊃ X ∨ X)
  have l13 : DerivesR (imp (imp p (disj q (disj p r)))
      (imp (disj (disj q (disj p r)) p) (disj (disj q (disj p r)) (disj q (disj p r))))) :=
    DerivesR.sum (disj q (disj p r)) p (disj q (disj p r))
  -- (14) X ∨ p ⊃ X ∨ X
  have l14 : DerivesR (imp (disj (disj q (disj p r)) p)
      (disj (disj q (disj p r)) (disj q (disj p r)))) := DerivesR.mp l13 l12
  -- (15) Taut: X ∨ X ⊃ X
  have l15 : DerivesR (imp (disj (disj q (disj p r)) (disj q (disj p r))) (disj q (disj p r))) :=
    DerivesR.taut (disj q (disj p r))
  -- (16) X ∨ p ⊃ X, Bernays's formula (2)
  have l16 : DerivesR (imp (disj (disj q (disj p r)) p) (disj q (disj p r))) := syll l14 l15
  -- (17)–(19) from (1) and (2): p ∨ (q ∨ r) ⊃ q ∨ (p ∨ r)
  exact syll l7 l16

end DerivesR

/-- Every derivation without ∗1·5 is a derivation in the full system. -/
theorem DerivesR.toDerives {a : Formula} (d : DerivesR a) : Derives a := by
  induction d with
  | taut p => exact Derives.taut p
  | add p q => exact Derives.add p q
  | perm p q => exact Derives.perm p q
  | sum p q r => exact Derives.sum p q r
  | mp _ _ ih₁ ih₂ => exact Derives.mp ih₁ ih₂

/-- Every derivation in the full system can be rebuilt without ∗1·5:
each use of Assoc is replaced by Bernays's derivation. -/
theorem Derives.toDerivesR {a : Formula} (d : Derives a) : DerivesR a := by
  induction d with
  | taut p => exact DerivesR.taut p
  | add p q => exact DerivesR.add p q
  | perm p q => exact DerivesR.perm p q
  | assoc p q r => exact DerivesR.assoc p q r
  | sum p q r => exact DerivesR.sum p q r
  | mp _ _ ih₁ ih₂ => exact DerivesR.mp ih₁ ih₂

/-- ∗1·5 is redundant: the four remaining primitives prove exactly the same formulas. -/
theorem derivesR_iff (a : Formula) : DerivesR a ↔ Derives a :=
  ⟨DerivesR.toDerives, Derives.toDerivesR⟩

end Principia

#print axioms Principia.DerivesR.syll
#print axioms Principia.DerivesR.assoc
#print axioms Principia.DerivesR.toDerives
#print axioms Principia.Derives.toDerivesR
#print axioms Principia.derivesR_iff
