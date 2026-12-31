# Integration baseline (CL-111)

A record of the repository state, taken 23 Dec 2026 at about 02:40 UTC.
`INTEGRATION-REGISTER.csv` gives one row for each of the 145 open pull
requests. Each row records the head and base with their commit SHAs, the
parent pull request in its stack, the stack root and group, the CI result on
the head, the CL-109 dry-run result, the status and notes.

## Fixed points

| Item | Value |
|---|---|
| main | `18a14c93ed0c2667229beca59f119d443aba0fb3` |
| Open pull requests | 145 (#157 added since CL-109) |
| CI on heads | 142 green; #111 red by design; #43 no CI (external fork); #10 green on one run |
| Research chain | 75 pull requests, #15 to #157, linear |
| Section A review stack 1 | #57 to #69 (8 pull requests) |
| Section A review stack 2 | #83 to #106 and #125 (13 pull requests) |
| Dry run (CL-109) | `integration/cl-109-dry-run` at `8fd211c`, CI run 51217658974, success |

## Decisions recorded (Jack and Codex, 23 Dec)

1. #132 is closed as superseded, with its branch and history kept (CL-112).
2. #145 is ported onto #144's supported soundness (CL-113).
3. The Section A stacks are reconciled proposition by proposition on a
   dedicated branch, with #123's resolution reproduced (CL-114).
4. #135–#147 and the generalized chain stay off main. Proposed structure:
   `main`, `research/quantified-logic`, `research/generalized-logic`.
   No merge into main is authorized.

## Stale recommendations reconciled

| Earlier statement | Where | Status now |
|---|---|---|
| The #81/#50 ∗2·33 conflict is outstanding and waits on a decision | CL-109 plan, sections 4 and 8; earlier handover CL-006 notes | **Stale.** #123 resolves it and is green. Corrected in place, dated. |
| "#132: recommend do not merge as it stands" | CL-109 plan | Superseded by decision 1 (close) |
| "#145 needs a registry decision" | CL-109 plan | Superseded by decision 2 (port) |
| "Whether segment B should reach main at all" | CL-109 plan | Settled by decision 4: kept off main pending review |
| PR-INTEGRATION-ORDER.md (CL-100) | `handover/complete/` | Superseded by CL-109 and by this baseline |

## Review status

No pull request has completed the independent audit by Codex. Codex has
reviewed:
- the historical transcriptions and the descriptions of #148 and #149, for the
  architecture decision;
- the CL-109 integration report, for the four integration decisions.
Those reviews are decisions about direction. They are not audits of the code.
