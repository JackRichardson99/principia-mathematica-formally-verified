# Draft PRs and a proposed integration order

Nothing is merged. This order is a proposal for Jack and Codex.

## Stacks (base → head)

- `research/cl-025-existential-import` → #131 (cl-040) → #134 (cl-041)
- #131 → #135 (cl-053) → #136 (cl-062) → #138 (cl-070) → #139 (cl-072)
- #138 → #140 (cl-073) → #141 (cl-074) → #142 (cl-075) → #143 (cl-081)
  → #144 (cl-083) → #146 (cl-086) → #147 (cl-088) → #148 (cl-090)
  → #149 (cl-095) → #150 (cl-094)
- #135 → #137 (cl-065) → #145 (cl-085)
- #108 (docs/baseline-reconciliation): handover only

## Heads at the time of writing

| PR | Head |
|---|---|
| #138 | d883a13 |
| #139 | 67a027f |
| #140 | 882f792 |
| #141 | 91beff7 |
| #142 | c1bcf2d |
| #143 | 2c3447a |
| #144 | 03bf8df |
| #145 | 7380a37 |
| #146 | 6c6f1d0 |
| #147 | 942f5dd |
| #148 | 8f08a4b |
| #149 | 911aa58 |
| #150 | 58c3335 |

The earlier heads are in `handover/programme-iv/PR-INVENTORY.md`.

## Proposed order

1. **The corrections and the defect record first.** #143, then #144 and #147,
   so that no vacuous soundness claim is integrated without its correction and
   guard.
2. **The original-calculus results.** #131, #134, #135 and #137, each with its
   correction, together with #145.
3. **The extended calculus, as experimental.** #136, #138, #139 and #140 to
   #142.
4. **Results that need no extension.** #146's `ContractionFree.lean` and #150
   (Section A without ∗1·2).
5. **The generalized ∗9·11 calculus, only after a decision on CL-097.** #148
   and #149.

PR #43 (external contributor) is untouched.


## Superseded in part by CL-109 (23 Dec)

The tested plan is `handover/integration/CL-109-INTEGRATION-PLAN.md` on #157.
It is based on a disposable dry-run branch on which full CI passes. It adds
the following points. #132 breaks the baseline and is recommended not to be
merged as it stands. The workflow must be regenerated, not text-merged.
#145 needs a registry decision.
