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

/-- M1a control for the modern reading of detachment (Vol. I, ∗1·11).
The premise is material implication expanded as disjunction.
This reference proof is independent of Solution and has no placeholders. -/
theorem Principia.detach (p q : Prop) (h : (¬ p) ∨ q) (hp : p) : q :=
  Or.elim h (fun hn => False.elim (hn hp)) (fun hq => hq)

open Principia
open Principia.Formula

/-- ∗2·05, p. 104. -/
theorem Principia.PM_2_05 (p q r : Formula) :
    Derives (imp (imp q r) (imp (imp p q) (imp p r))) :=
  Derives.sum (neg p) q r

/-- ∗2·07, p. 105. -/
theorem Principia.PM_2_07 (p : Formula) : Derives (imp p (disj p p)) :=
  Derives.add p p

/-- ∗2·08, p. 105. A direct reference term for the target. -/
theorem Principia.PM_2_08 (p : Formula) : Derives (imp p p) :=
  Derives.mp (Derives.mp (Derives.sum (neg p) (disj p p) p)
    (Derives.taut p)) (Derives.add p p)


/-- ∗2·04 (Comm), p. 104. Assoc exchanges the first two alternatives. -/
theorem Principia.PM_2_04 (p q r : Formula) :
    Derives (imp (imp p (imp q r)) (imp q (imp p r))) :=
  Derives.assoc (neg p) (neg q) r

/-- ∗2·06, p. 104. The demonstration concludes with p implying r. -/
theorem Principia.PM_2_06 (p q r : Formula) :
    Derives (imp (imp p q) (imp (imp q r) (imp p r))) :=
  Derives.mp (PM_2_04 (imp q r) (imp p q) (imp p r)) (PM_2_05 p q r)

/-- E-001. Reconstructed pre-correction summary, p. 103, line 25.
The proof by Add is editorial and carries no additional ledger credit. -/
theorem Principia.E001_printed (p q r : Formula) :
    Derives (imp (imp p q) (imp (imp q r) (imp p q))) :=
  Derives.add (neg (imp q r)) (imp p q)

/-- ∗2·03, Vol. I p. 104. Perm with ¬p and ¬q, read via ∗1·01. -/
theorem Principia.PM_2_03 (p q : Formula) :
    Derives (imp (imp p (neg q)) (imp q (neg p))) :=
  Derives.perm (neg p) (neg q)

/-- Vol. I, ∗2·01, p. 104. Taut with the repeated formula ¬p. -/
theorem Principia.PM_2_01 (p : Formula) : Derives (imp (imp p (neg p)) (neg p)) :=
  Derives.taut (neg p)

/-- Vol. I, ∗2·02, p. 104. Add with ¬p as the new disjunct. -/
theorem Principia.PM_2_02 (p q : Formula) : Derives (imp q (imp p q)) :=
  Derives.add (neg p) q

/-- Vol. I, ∗2·1, p. 105. Unfold implication in identity ∗2·08. -/
theorem Principia.PM_2_1 (p : Formula) : Derives (disj (neg p) p) :=
  PM_2_08 p

/-- Vol. I, ∗2·11, p. 105. Apply Perm to ∗2·1 by schematic detachment. -/
theorem Principia.PM_2_11 (p : Formula) : Derives (disj p (neg p)) :=
  Derives.mp (Derives.perm (neg p) p) (PM_2_1 p)

/-- Vol. I, ∗2·12, p. 105. Instantiate ∗2·11 at ¬p and read the result via ∗1·01. -/
theorem Principia.PM_2_12 (p : Formula) : Derives (imp p (neg (neg p))) :=
  PM_2_11 (neg p)
