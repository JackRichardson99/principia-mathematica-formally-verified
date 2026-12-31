import Solution
/-
Regression test moved from Solution.lean (introduced by #50, commit be47e22)
so that #81's right-grouped ∗2·33 fixture can elaborate Solution.lean before
its definition check rejects the change (CL-006; resolution recommended by
Codex on 22 December 2026). The example is unchanged.

verify.sh runs this file twice: against the normal Solution, where it must
pass, and against the fixture's right-grouped Solution, where it must fail with
exactly one type mismatch, at the final `exact printed`.
-/
open Principia Principia.Formula

-- The two scope conventions in ∗5·53 are definitional. A right-nested
-- tree needs an associativity proof and cannot pass this literal check.
example (p q r s : Formula) :
    Derives (PM_4_01 (imp (PM_2_33 p q r) s)
      (PM_3_01 (PM_3_01 (imp p s) (imp q s)) (imp r s))) := by
  have printed := PM_5_53 p q r s
  fail_if_success
    have wrong : Derives (PM_4_01 (imp (disj p (disj q r)) s)
      (PM_4_34 (imp p s) (imp q s) (imp r s))) := printed
  fail_if_success
    have wrong : Derives (PM_4_01 (imp (PM_2_33 p q r) s)
      (PM_3_01 (imp p s) (PM_3_01 (imp q s) (imp r s)))) := printed
  exact printed
