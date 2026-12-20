# Research governance and Project configuration

Companion to [editorial standard](../../METHOD.md). Use a single repository across all three volumes and a GitHub Project named **Principia Mathematica — Formal Verification Research Programme**, linked to the repository. GitHub issues are tasks; the [proposition ledger](../../ledger/ledger-m1.csv) is the authoritative fine-grained inventory. A board must not replace it.

## Workflow

Backlog → Ready → In progress → Under review → Done. **Blocked** is available from any active stage; record the exact blocker and dependency. Done means that the issue's acceptance criteria are satisfied, not necessarily that a new theorem was proved. A separate verification field records mathematical status.

| Field | Type / allowed values |
| --- | --- |
| Status | Backlog, Ready, In progress, Blocked, Under review, Done |
| Milestone | M1a as task under M1; M1–M9 as phase identifiers |
| PM proposition | Text; original identifier/range, e.g. `∗3·03` |
| Volume / edition | Text; e.g. I (1910), second-edition witness |
| Dependencies | Text; issue links and PM references; use blocked-by links when available |
| Lean declaration | Text; fully qualified name(s) |
| Verification | Not applicable, Unformalized, Attempted, Stated, Comparator passed, Landed |
| Historical fidelity | Unreviewed, Direct, Expanded, Alternative, Disputed; independent review recorded separately |
| Source review | Unchecked, Transcribed, Visually checked, Independently reviewed |
| Modern deviations | Text; link to discrepancy record rather than omit differences |
| Priority | P0 immediate; P1 next; P2 planned |
| Estimated hours | Number; point estimate only if supported, ranges in issue body |
| Actual hours | Number; leave blank if not measured |
| Proof strategy | Text; link to attempted derivations and next step |

Recommended views: priority-sorted table for active research, board by Status, milestone-grouped roadmap, and a table filtered to Blocked or historical review outstanding. Avoid date deadlines until the research team agrees. Newly created project boards default to private unless explicitly made public.

## Work session protocol

1. Select an issue; pin the intended base revision.
2. Record goal, source witness, prerequisites, intended route and estimated effort.
3. Work in a branch; preserve forward progress and write down each failed route at the point of failure.
4. Run `bash verify.sh` and the metadata check; record exact commit and run URL. If local prerequisites are absent, report that and use CI evidence rather than asserting verification.
5. Audit actual proof dependencies, the printed demonstration, all introduced intermediate steps and assumptions. Maintain historical source review separately from machine status.
6. Update the CSV, comparator, `formalization.yaml`, chapter report and issue together where appropriate. Record actual time only when measured. Ask an independent reviewer to check the historical claims.
7. Open a pull request; do not merge a failing verification run. Disclose AI assistance and human review.

## Release and reproducibility

Use versioned releases after a milestone or meaningful audited batch. Proposed tag convention: `v0.x.y` before a stable first-volume edition; do not invent retroactive release dates or versions. Include exact commit, toolchain, run URL, named theorem and definition targets, counts by kind/volume, accepted axioms, fidelity qualifications and open obligations. Include source links and attribution; do not include copyrighted scan copies without permission. See [citation metadata](../../CITATION.cff) and [NOTICE](../../NOTICE). `python3 scripts/release_notes.py RUN_URL --version v0.x.y` drafts the evidence section from `comparator.json`, the ledger and `lean-toolchain` at the current commit; it publishes nothing, and the fidelity qualifications and open obligations are filled in by hand from the chapter reports.

Only maintainers should publish a release after review of its scope. A passing comparator is evidence of the Lean statement and proof in the pinned model, not of historical fidelity or of a complete formalization of PM. A proof depending on a named postulate establishes sufficiency under that assumption, not its necessity.

**Authority boundary:** the existing license and NOTICE remain unchanged. Do not transfer repository ownership, change visibility, create a paid organization, or alter branch/security protections without the project lead's separate review.
