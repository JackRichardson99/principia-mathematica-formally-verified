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

/-- Only the fragment used by ∗2·08. Each expression is a schema over
one common environment. In mp, both occurrences of p must coincide. -/
inductive Derives : Formula → Prop where
  | taut (p) : Derives (imp (disj p p) p) -- ∗1·2, p. 100
  | add (p q) : Derives (imp q (disj p q)) -- ∗1·3, p. 100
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

