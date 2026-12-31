# Superseded implementations (CL-112)

## Retired: #132, closed 23 Dec 2026 on Jack and Codex's decision

- **What it did.** It proved ∗9·31 relative to one extended ∗9·03 case, by adding
  the constructor `AtStep.univExist` to the baseline `AtStep` (`SectionB.lean`,
  commit `7e60e83`, branch head `02b0d1e`). Its notes are
  `STAR-9-31-SCOPE-ANALYSIS.md` and `EXTENDED-DEFINITION-SOUNDNESS.md`, and its
  module is `Star931Extended.lean`.
- **Why it changes the original calculus.** `AtStep` is the step relation of
  `Trace`, the historical baseline. A new constructor there adds an inference
  form to `Trace` itself. The later design keeps such cases in the separate
  `XAtStep` of `XTrace`.
- **Modules affected (CL-109 dry run).** These modules no longer compile because
  of incomplete case analyses:
  - `Obstruction921.lean` (#135) at line 85;
  - `IntegratedSoundness.lean` (#144) at lines 273 and 283;
  - `TypedSemantics.lean` (#151) at line 245.
  The baseline soundness and obstruction results would also need re-proving
  with the new case.
- **How its purpose is now met.**
  - #136 adds `XAtStep.ext03`–`ext06`, which take ∗9·03–∗9·06 to any operand in `XTrace`.
  - #140 derives contraction at existentials, with the elementary primitive.
  - #148 gives contraction at every admissible existential (`con_existG`, `con_allG`).
- **Evidence kept.** The branch, its commits, the pull request discussion and the
  closing comment (issue comment 7976640411). Nothing was deleted.

## Other candidates (not closed; listed for review)

| Item | Superseded by | Why not closed |
|---|---|---|
| #145's `Recover137.TraceS` and `Recover137.soundS` | #144's `SupS.TraceS` and `SupS.soundS` | Decision 2 ports it (CL-113); the original stays for comparison |
| `handover/complete/PR-INTEGRATION-ORDER.md` (CL-100) | CL-109 plan and CL-111 register | A document, not a pull request |
| `RouteA` typed space (#149) | `Typed` interpretation (#151) | `Typed` reuses `RouteA.Dom`, so the two are layered, not duplicates |
| `pm92_derived` (∗10·1 by the printed route, elementary instance) | `pm101_general` (#156) | Different calculus (`Trace` versus `XTrace`) and a historical route; both are kept |

No other pull request is genuinely superseded. Closing any further pull
request would need approval.
