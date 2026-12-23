/-
Prelude for `scripts/check_negative_tests.sh` (CL-005, review item M1).

`fail_if_success t` passes whenever `t` fails, for any reason. A misspelled name
inside a negative test therefore passes the build silently. The checker copies
Solution.lean, replaces every `fail_if_success` by `fail_for_mismatch` and prepends
this file, so each negative test must fail with a type mismatch. Not part of the
Lean modules. AI-drafted, pending review.
-/
import Lean
open Lean Elab Tactic

/-- Negative test that must fail with a type mismatch, not with an unknown name or
    any other error. Replaces `fail_if_success` in a checked copy only. -/
elab "fail_for_mismatch " t:tacticSeq : tactic => do
  let s ← saveState
  let outcome ← try
      Term.withoutErrToSorry <| withoutRecover <| evalTactic t
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  s.restore
  match outcome with
  | none => throwError "negative test succeeded"
  | some msg =>
    unless (msg.splitOn "ype mismatch").length > 1 do
      throwError "negative test failed for another reason: {msg}"
