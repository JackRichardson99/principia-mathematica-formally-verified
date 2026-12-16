# Principia Mathematica, Formally Verified

A page-by-page Lean 4 formalization of Russell & Whitehead's
*Principia Mathematica*, proposition by proposition, with every result
mapped to its exact location in the original — volume, part, section,
proposition number, and page — and every error, gap, or rejected
assumption located precisely where it occurs.

Project page: https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed

## Base text

The first-edition body with 1910 pagination, formalized as the historical
object. The second edition's new material (Introduction, Appendix A/*8,
Appendix B/*89, Appendix C) will be treated as its own later milestone,
with second-edition corrections noted in the errata ledger.

## Method

- **Source mapping.** Each proposition (*1.1, *2.08, *54.43, …) gets a
  ledger entry: original statement, page reference, Lean statement,
  proof status, and notes. Nothing is formalized without its page anchor.
- **Proof fidelity.** Theorems are proved from the primitive propositions
  and earlier ledger entries following *Principia*'s own citations, not
  by automated tautology checking.
- **Errata ledger.** A standing record of errors and discrepancies,
  checked against the 1910 page images. Discrepancies are noted
  explicitly, never silently repaired.
- **Verification standard.** Every landed file compiles sorry-free with
  standard axioms only (propext, Classical.choice, Quot.sound).

## Milestones

| Milestone | Scope | Status |
|---|---|---|
| M1 | Ledger infrastructure + *1–*5 (theory of deduction), fully page-mapped | Ledger complete: 206 items, 1910 pages pinned, dependencies filled; Lean not yet landed |
| M2 | *9–*25 (propositional functions, classes, relations basics) | Not started |
| M3 | *26–*43 + first errata report | Not started |
| M4 | *54–*73 (cardinal numbers) | Not started |
| M5+ | Volumes II–III in order | Not started |

## Sources

- *Principia Mathematica* Vol. I (1910), Wikisource transcription and
  Project Gutenberg #78050; statements checked against page images.
- PM-MATS (University of Iowa / Western Kentucky University): citation
  network of all 9,944 starred numbers, used for proof dependencies.

AI assistance is used and disclosed per contribution: this repository is
maintained by Jack Richardson with my assistant (Muse Spark 1.3).
