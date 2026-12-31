# Frozen baseline (CC-091)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.

**Checkpoint commit:** `75500e356bf97ac7b6a0410e99bea79a2a6aa459`, head of draft PR #185
(branch `claude/historical-calculus-cc066`). Tree `e58cb73a8bfee1203f05fed07f4d5faed499f541`.
PR #185 is stacked on #184, whose head stays
`a863a248b3f30591a659b6ae5e9585d9cf9ccf90`. Nothing further is pushed to either branch.
The work below is on `claude/historical-classes-cc091`, started from that commit, in
a separate draft pull request stacked on #185.

## CI on the checkpoint

| Check | Event | Check run | Result |
|---|---|---|---|
| Comparator | pull request | 159062133859 | success |
| Quantifier and ramified calculi | pull request | 159062134297 | success |
| Comparator | push | 159062109759 | success |
| Quantifier and ramified calculi | push | 159062109224 | success |

## Theorem inventory

1807 declarations in 58 modules, in five records: `handover/cc-012`, `cc-027`,
`cc-044`, `cc-065` and `cc-090`, each a `VERIFIED-DECLARATIONS.csv` with the axioms of
every declaration. The last has 429 declarations and SHA-256
`b6729fb20ff88bbe77d92a2c88be741f20b55ba69a00ea307c554f1d57d1e413`; its `SHA256SUMS`
file `accd48917d6e69a953648fdd7b6a29cb3bc9d0e996ef34916fb761246fc6a0b7`. Section A is
counted apart: 189 of 189 targets.

## Assumptions

* Lean's own axioms only: `propext`, `Quot.sound`, `Classical.choice`. The report for
  each declaration is in the records above; `scripts/check_cc012.py` compares them
  with a fresh run.
* No `sorry`, `admit` or `axiom` declaration.
* Comprehension and reducibility are not Lean axioms. They stand in the predicate
  `Ax` of each derivation.

## Limitations carried over

1. No independent review of the Lean proofs is recorded. Codex has reviewed the CC-090
   handover, inspected the definitions of the historical calculus, and confirmed step
   (4) of ∗14·17 on the page image of p. 188 (reported by the user).
2. Hereditary predicativity was our addition, not printed. By decision of the user it
   is now an experimental option.
3. Whether order comprehension with apparent variables of all types is conservative
   over its predicative-bound part was open (CC-077).
4. Of the 47 propositions of ∗14 the printed demonstration had been followed, in
   whole or part, for 13.
5. The necessity of ∗13·101 or ∗12·1 for ∗14·123, ·124, ·26 (whole) and ·3 was open.
6. The readings of ∗14·111, ·131 and ·32 rested on a transcription.
7. ∗20 and ∗21 were not begun. The four M2 questions were open.
