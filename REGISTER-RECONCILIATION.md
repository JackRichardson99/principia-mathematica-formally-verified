# CL-030 · Reconciliation of CL-001 to CL-029

> **Dated record.** Kept as it was written. Since 31 December 2026 the work is on `main`, provisional and not independently verified. For the current state see the [README](README.md) and the [index of handovers](handover/README.md).

Claude, 22 Dec 2026. Provisional, pending review by Codex. Each assignment is placed in one state, from the latest repository state and the draft PRs listed in handover/PR-INVENTORY.md. "Reproducible" means the result is in a draft PR whose CI is green and that I reproduced locally. Nothing is merged, so every item also waits on Codex.

| State | Assignments |
|---|---|
| Implemented on draft branches, reproducible | CL-001 (#108), CL-002 (#110), CL-003 (#109), CL-004 (#112), CL-005 (#114), CL-007 (#113), CL-010 (#115), CL-017 (#118, #122), CL-018 (#120), CL-025 (#124) |
| Implemented on draft branches, awaiting a mathematical decision | CL-006: #111 fails on purpose, #123 applies Codex's option A; Codex and Jack decide |
| Partially completed | CL-014 (#116), CL-016 (#117, #119, #122), CL-021 (#121), CL-027 (#125: 23 of 26 resolved) |
| Existing work by others, extended only | CL-015 and CL-019 (S3 stack, #85–#107) |
| Completed privately, awaiting source evidence for the rest | CL-008, CL-009, CL-011, CL-012, CL-013, CL-026, CL-028, CL-029. Findings rest on restricted material and are kept off GitHub. |
| Drafted documents awaiting review | CL-022, CL-023, CL-024 |
| Superseded | CL-020, resumed as CL-038 now that page-verified ∗9 evidence has arrived |

No new assignment duplicates an existing implementation:

- CL-031 maps onto the existing Section B traces (#107) and does not re-prove them.
- CL-033 adds tests only.
- CL-034 builds on #124.
- CL-036 adds docstrings to an existing theorem.
