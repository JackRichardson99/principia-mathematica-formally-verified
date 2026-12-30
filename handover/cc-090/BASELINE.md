# Frozen baseline (CC-066)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.

**Checkpoint commit:** `a863a248b3f30591a659b6ae5e9585d9cf9ccf90`, head of draft PR #184
(branch `claude/wonderful-noether-6qdxbd`). Tree `06a7783601f5a9a0a6a623a913d30f4e35fa77d3`.
Nothing further is pushed to that branch. The work below is on
`claude/historical-calculus-cc066`, started from that commit, in a separate draft
pull request stacked on #184.

## CI on the checkpoint

| Check | Event | Check run | Result |
|---|---|---|---|
| Comparator | pull request | 158980433070 | success |
| Quantifier and ramified calculi | pull request | 158980432480 | success |
| Comparator | push | 158980397151 | success |
| Quantifier and ramified calculi | push | 158980397632 | success |

## Theorem inventory

1378 declarations in 41 modules, in four records: `handover/cc-012`, `cc-027`,
`cc-044` and `cc-065`, each a `VERIFIED-DECLARATIONS.csv` with the axioms of every
declaration. The last has SHA-256
`fb88047f5b5507db5257fad02aaf7621a80911422daa10be87f761f04f54da18`; its
`SHA256SUMS` file `6f216e9034d55eaf5470f582675bddf6479ee34e91d73dab496e77f7ef38d065`.
Section A is counted apart: 189 of 189 targets.

## Assumptions

* Lean's own axioms only: `propext`, `Quot.sound`, `Classical.choice`.
* No `sorry`, `admit` or `axiom` declaration.
* Comprehension and reducibility are not Lean axioms. They stand in the predicate
  `Ax` of each derivation.

## Limitations carried over

1. No independent review of any CC assignment is recorded in the repository. Codex
   has inspected the page images of p. viii and pp. 173–174 (reported by the user).
2. Strict matrix predicativity, predicative bound variables and restricted
   comprehension had been studied one at a time, not together.
3. Whether the strict and the order reading agree when reducibility is limited to
   one and two arguments was open.
4. The independence results used one style of model (domains inside the full
   simple type structure) and one soundness theorem.
5. Whether unrestricted comprehension is conservative over its
   predicative-bound fragment was open.
6. ∗14 was not begun. The four M2 questions were open.
