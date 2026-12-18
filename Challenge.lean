module
public import Calculus

public section

/-- M1a control for the modern reading of detachment (Vol. I, ∗1·11).
The premise is material implication expanded as disjunction.
This reference proof is independent of Solution and has no placeholders. -/
theorem Principia.detach (p q : Prop) (h : (¬ p) ∨ q) (hp : p) : q :=
  Or.elim h (fun hn => False.elim (hn hp)) (fun hq => hq)

namespace Principia
open Formula

/-- ∗2·05, p. 104. -/
theorem PM_2_05 (p q r : Formula) :
    Derives (imp (imp q r) (imp (imp p q) (imp p r))) :=
  Derives.sum (neg p) q r

/-- ∗2·07, p. 105. -/
theorem PM_2_07 (p : Formula) : Derives (imp p (disj p p)) :=
  Derives.add p p

/-- ∗2·08, p. 105. A direct reference term for the target. -/
theorem PM_2_08 (p : Formula) : Derives (imp p p) :=
  Derives.mp (Derives.mp (Derives.sum (neg p) (disj p p) p)
    (Derives.taut p)) (Derives.add p p)

end Principia
