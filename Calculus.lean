module

@[expose] public section
namespace Principia

/-- Elementary expressions with numbered schematic variables, Vol. I pp. 95–101. -/
inductive Formula where
  | var : Nat → Formula
  | neg : Formula → Formula
  | disj : Formula → Formula → Formula

open Formula

/-- ∗1·01, p. 98. Implication is an abbreviation. -/
def imp (p q : Formula) : Formula := disj (neg p) q

/-- Simultaneous replacement, p. 102. Do not substitute into replacements. -/
def substF (σ : Nat → Formula) : Formula → Formula
  | var i => σ i
  | neg p => neg (substF σ p)
  | disj p q => disj (substF σ p) (substF σ q)

/-- Elementary fragment with the five primitive proposition schemata. Each expression is a schema over
one common environment. In mp, both occurrences of p must coincide. -/
inductive Derives : Formula → Prop where
  | taut (p) : Derives (imp (disj p p) p) -- ∗1·2, p. 100
  | add (p q) : Derives (imp q (disj p q)) -- ∗1·3, p. 100
  | perm (p q) : Derives (imp (disj p q) (disj q p)) -- ∗1·4, p. 100
  | assoc (p q r) : Derives (imp (disj p (disj q r)) (disj q (disj p r))) -- ∗1·5, p. 101
  | sum (p q r) : Derives (imp (imp q r) (imp (disj p q) (disj p r))) -- ∗1·6, p. 101
  | mp {p q} : Derives (imp p q) → Derives p → Derives q -- ∗1·11, pp. 99–100

/-- A semantic interpretation for comparison only. -/
def holds (v : Nat → Prop) : Formula → Prop
  | var i => v i
  | neg p => ¬ holds v p
  | disj p q => holds v p ∨ holds v q

end Principia
