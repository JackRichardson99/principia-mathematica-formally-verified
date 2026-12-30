/-
Substitution and grouping controls carried over from `verification/section-a-controls`
(30d2209), review item M3. The declarations live in this test file, not in Solution.lean,
so they add no theorem to the comparator interface and need no role in verify.sh.
`scripts/check_section_a_controls.sh` checks them against Challenge and Solution
separately and requires every one to report no axioms.

Modern controls with no historical credit. AI-drafted, pending review.
-/
open Principia Principia.Formula

namespace PrincipiaControls

/-- Replacing every variable by itself changes nothing. -/
theorem substIdentity (a : Formula) : substF var a = a := by
  induction a with
  | var _ => rfl
  | neg _ ih => exact congrArg neg ih
  | disj _ _ hl hr => exact (congrArg (fun x => disj x _) hl).trans (congrArg (disj _) hr)

/-- Two replacements compose pointwise: the second acts on the images of the first. -/
theorem substComposition (σ τ : Nat → Formula) (a : Formula) :
    substF τ (substF σ a) = substF (fun i => substF τ (σ i)) a := by
  induction a with
  | var _ => rfl
  | neg _ ih => exact congrArg neg ih
  | disj _ _ hl hr => exact (congrArg (fun x => disj x _) hl).trans (congrArg (disj _) hr)

/-- Simultaneous replacement swaps two variables. Positive case. -/
theorem substSwap :
    substF (fun i => if i = 0 then var 1 else var 0) (disj (var 0) (var 1)) =
      disj (var 1) (var 0) := rfl

/-- Negative case. Replacing one variable at a time substitutes into the first
    replacement again, so the swap collapses. `substF` does not do this. -/
theorem sequentialSwapDiffers :
    substF (fun i => if i = 1 then var 0 else var i)
        (substF (fun i => if i = 0 then var 1 else var i) (disj (var 0) (var 1))) =
      disj (var 0) (var 0) ∧
    disj (var 0) (var 0) ≠ disj (var 1) (var 0) := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

/-- ∗2·33 groups left. Positive case: the body is the left-grouped tree. -/
theorem grouping33 (p q r : Formula) : PM_2_33 p q r = disj (disj p q) r := rfl

/-- Negative case: the two groupings are different syntax trees. -/
theorem groupingDistinct :
    PM_2_33 (var 0) (var 1) (var 2) ≠ disj (var 0) (disj (var 1) (var 2)) := by
  intro h
  cases h

end PrincipiaControls

#print axioms PrincipiaControls.substIdentity
#print axioms PrincipiaControls.substComposition
#print axioms PrincipiaControls.substSwap
#print axioms PrincipiaControls.sequentialSwapDiffers
#print axioms PrincipiaControls.grouping33
#print axioms PrincipiaControls.groupingDistinct
