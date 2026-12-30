# Claude research programme

> **Dated record.** Kept as it was written. Since 31 December 2026 the work is on `main`, provisional and not independently verified. For the current state see the [README](README.md) and the [index of handovers](handover/README.md).

The assignment register for Claude's work on *Principia Mathematica, Formally Verified*, as set by Jack Richardson on 22 December 2026 from Codex's research-coordination register. The machine-readable status is in [CLAUDE-TASK-REGISTER.csv](CLAUDE-TASK-REGISTER.csv); the cumulative record of work is [CLAUDE-HANDOVER.md](CLAUDE-HANDOVER.md). Every result is provisional pending Codex's independent audit.

## Standing rules

Dedicated branches and draft pull requests only. No merge into `main`, force-push or branch deletion. No `sorry`, `admit`, unjustified axioms, weakened statements or trivialized proofs. Keep distinct: a theorem verified by Lean, a faithful transcription, a reconstruction of the printed demonstration, a modern alternative proof, and a historical interpretation. Record suspected errors instead of correcting the text silently. Use original scans for notation; OCR is a discovery aid. Run the verification suite after substantive changes and record commands, commits and results. Do not declare milestones complete or publish; prepare proposed updates. Leave PR #43 (external contributor) untouched and do not approve its workflow runs. If blocked, document the obstruction and continue with the next independent assignment.

## Phase I · Verification infrastructure

| ID | Assignment | Status on 22 Dec | Where |
| --- | --- | --- | --- |
| CL-001 | Repository reconciliation | Drafted | #108 |
| CL-002 | Definition integrity (H1) | Drafted | #81, #84 (existing); #110 |
| CL-003 | Foundational calculus integrity (H2) | Drafted | #82 (existing); #109 |
| CL-004 | Editorial corrections (∗2·15, ∗3·3, ∗4·71, conjunction, disjunction congruence) | Drafted | #83 (existing); #112 |
| CL-005 | Negative regression testing | In progress | — |
| CL-006 | Comparator and ledger coverage; #81/#50/#84/#111 conflicts | Partial; decision reserved | #84, #111; [memo](memos/CL-006-grouping33-fixture-conflict.md) |
| CL-007 | Substitution and semantic controls | Drafted | #113 |

## Phase II · Historical reconstruction

CL-008 proof-fidelity audit (E-001, ∗2·75–83, ∗2·85–86, ∗3·03, ∗3·22, ∗3·26, ∗4·87, ∗5·53–55, ∗5·71, ∗5·74–75); CL-009 first- and second-edition apparatus; CL-010 historical and formal dependency graphs; CL-011 Muse inventory discrepancies (27 entries incl. 19 ∗95; ∗25·101, ∗32·25, ∗201·26, ∗373·1412); CL-012 printed citations vs PM-MATS Proves vs EHproves vs formal dependencies; CL-013 Muse research assessment.

Access on 22 Dec: en.wikisource.org is refused by this session's network and the stored Project Gutenberg copy available here stops before Section A, so CL-008 and CL-009 cannot use page images here. No Muse archive has been provided to this session (CL-011, CL-013). CL-010 can proceed from the ledger's `deps_pm` column and the Lean proof terms.

## Phase III · Quantified logic

CL-014 M2 architecture (consolidate the 51-PR M2 stack #15–#107; representations; Section A compatibility); CL-015 binding and capture avoidance, including the review's M5 example; CL-016 quantified substitution metatheory with all side conditions; CL-017 semantic soundness of the exact supported fragment.

## Phase IV · Section B

CL-018 preparation from ∗9 with an implementation ledger; CL-019 pilot on the earliest feasible proposition; CL-020 continued formalization in printed order without a quota; CL-021 ramified type theory preparation, keeping ramified and simple types distinct.

## Phase V · Academic development

CL-022 philosophical and methodological memorandum; CL-023 proposed manuscript developments and proposed updates to the six Principia areas, unpublished.

## Phase VI · Final handover

CL-024: CLAUDE-HANDOVER.md, CLAUDE-TASK-REGISTER.csv, VERIFICATION-RESULTS.md, OPEN-QUESTIONS.md, INTEGRATION-ORDER.md, PROPOSED-PROJECT-UPDATES.md, CHANGED-DECLARATIONS.csv, HISTORICAL-DISCREPANCIES.csv, AXIOM-AUDIT.md, REPRODUCTION-INSTRUCTIONS.md, FAILED-APPROACHES.md, SHA256SUMS.

## Execution order

1. Register the 24 assignments (done) and reconcile Phase I against the draft PRs (table above).
2. Finish CL-005 and CL-006 without deciding the ∗2·33 conflict.
3. Accessible Phase II work: CL-010 and the formal side of CL-012.
4. CL-014 to CL-020, building on the existing M2 stack rather than duplicating it.
5. Phases V and VI as proposals only.
