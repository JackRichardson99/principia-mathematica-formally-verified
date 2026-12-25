# Complete handover, CL-001 to CL-100 (Claude)

Status: provisional, pending review by Codex. Nothing is merged. Nothing is
published. No milestone is declared complete. Experimental results are kept
apart from authoritative ones: every result in the extended calculi (`XTrace`,
`RTrace`, `GTrace`) is experimental, and the original calculus (`Trace`,
Section A's `Derives`) is unchanged.

Updated 23 Dec 2026. The earlier handovers stay as written:
`CLAUDE-HANDOVER.md` and handover/programme-ii/, -iii/, -iv/ and -v/.

## Read in this order

1. `CALCULUS-COMPARISON.md`: the calculi and how they relate.
2. `SOUNDNESS-CORRECTIONS.md`: the defect, what it affected and how it was
   corrected.
3. `OPEN-RESEARCH-PROBLEMS.md`: what is still open.
4. `PR-INTEGRATION-ORDER.md`: the draft PRs, their stacks and a proposed
   merge order.
5. The registers:
   - `COMPLETE-TASK-REGISTER.csv` (CL-001 to CL-100);
   - `VERIFIED-DECLARATIONS.csv` and `AXIOM-DEPENDENCIES.csv` (434
     declarations checked line by line in CI);
   - `HISTORICAL-ENTRY-REGISTER.csv` (Section A and ∗9);
   - `CONTRACTION-CLASSIFICATION.csv`.
6. `NONVACUITY-CERTIFICATES.md`, `REPRODUCTION-INSTRUCTIONS.md` and
   `PROPOSED-PROJECT-UPDATES.md` (proposals only, not posted).

## Programmes

- **I to III (CL-001 to CL-069).**
  - Baseline reconciliation, the Section A calculus, and ∗9 traced in the
    original calculus.
  - The ∗9·21 obstruction (#135).
  - Two branches: the unchanged calculus (#137) and the extended scope
    convention (#136).
- **IV (CL-070 to CL-089).**
  - General ∗9·21 in the extended calculus (#138).
  - The restricted extension (#139).
  - Contraction, ∗1·3–∗1·6 and Section A transport, each relative to ∗9·11
    (#140 to #142).
  - The soundness defect (#143).
  - Supported soundness and recovery (#144, #145).
  - ∗9·11 ⇔ existential contraction (#146).
  - Regression guards (#147).
- **V (CL-090 to CL-100).**
  - The generalized ∗9·11 calculus, with unconditional contraction and
    transport (#148).
  - Route A feasibility and the strength of the new primitive (#149).
  - The contraction classification (#150).
  - Private historical and academic notes (CL-097, CL-098).
  - The ∗9 readiness matrix (CL-099).
  - This handover (CL-100).

## Superseded claims and their replacements

| Superseded claim | Where | Replacement |
|---|---|---|
| `Trace` is sound under #131's provision | #131, MATHEMATICAL-RESULTS.md item 5 | The provision holds only with no models (#143). `Trace` is unsound (#144, #149). `TraceS` is sound (#144) |
| Section A conservativity, semantic | #134 | Vacuous (#143). Not recovered |
| The #135 instances are not derivable | #135 | Not derivable in `TraceS` (#144). Open in `Trace` |
| The extended calculus is sound when steps are equivalences | #136 | Vacuous (#143). `XTraceS` is sound (#144) |
| The #137 instances are blocked | #137 | Every allowed instance has a countermodel. Not derivable in `TraceS` (#145). Open in `Trace` |
| `pm921_general_valid` | #138 | Vacuous. Replaced by the direct proof `pm921_valid` (#143) |
| B is sound because C is | #139 | Vacuous. Open for B |
| Contraction and transport hold only relative to ∗9·11 | #140, #142 | Still true for `XTrace`. Unconditional in `GTrace` (#148) |
| 14 / 65 / 109 contraction classification | #146 | 85 / 65 / 38 (#150) |

Each superseded statement stays in place, with a dated correction beneath it
(applied 22 Dec 2026).

## Private materials (not in the repository)

The following are in the project folder only:

- CL-067 and CL-097, the historical notes;
- the CL-079/089 memorandum and the CL-098 academic draft;
- the ∗9 ledger;
- Spook's and Muse's materials.

## Addendum: CL-101 to CL-110 (23 Dec)

This handover now runs through CL-110. The summary is in `CLAUDE-HANDOVER.md`
under "CL-101 to CL-110". The task rows are in `COMPLETE-TASK-REGISTER.csv`.
120 new declarations, with their exact axiom lines, are in
`VERIFIED-DECLARATIONS.csv` and `AXIOM-DEPENDENCIES.csv`. The final Section A
classification is in `CONTRACTION-CLASSIFICATION.csv`.

| PR | Task | Head |
|---|---|---|
| #151 | CL-101, CL-102 | d4e4683 |
| #152 | CL-103 | 8fc7734 |
| #153 | CL-105 | 942dfd7 |
| #154 | CL-104 | 2ef9fe4 |
| #155 | CL-106 | a9aa898 |
| #156 | CL-107 | 544f906 |
| #157 | CL-109 | 123d6a7 |
| dry run | CL-109 | integration/cl-109-dry-run 8fd211c (CI run 51217658974, success) |

Earlier findings, corrections and superseded claims are kept above, unchanged.
