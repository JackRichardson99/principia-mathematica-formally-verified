# Handover, CC-028 to CC-044

23 December 2026 · Claude (AI-assisted). **Everything here is provisional and
pending review by Codex.** Draft PR #184; nothing merged or published.
Checkpoint before this work: `d52b0a2`.

## Results

All are about the experimental calculus `RTrace` (M3), not about PM's own system.

1. **Reducibility is stated as two families of axioms**, one for ∗12·1 and one for
   ∗12·11, outside the baseline.
2. **Four theories.** A: comprehension only. B: with ∗12·1. C: with ∗12·11. D:
   both. A ⊊ B ⊊ C = D. ∗12·11 gives ∗12·1 once comprehension covers two
   arguments; ∗12·1 does not give ∗12·11.
3. **For individuals, ∗12·1 has content exactly when φ is of order 2 or more.** At
   order 1 comprehension proves it.
4. **It can fail at order 2 with no function parameter**, in an infinite model of
   the kind Ramsey described. This answers question 6 of CC-027.
5. **∗13.** 22 of its 25 propositions are derived. 13 need no reducibility. Nine,
   with ∗13·101, are derived from ∗12·1 and are not derivable in A. ∗12·1 is more
   than ∗13·101 needs.
6. **Typical ambiguity.** PM's statement on p. 172 is a theorem about each of the
   four theories.
7. **M2 to M3.** Formulas over individuals, propositions and functions of
   individuals translate; derivations that stay among them translate with no
   axiom. Conservativity is not claimed.
8. **M2.** ∗1·2 is derivable in `XTrace` at (∃x)(y).φx ∨ ψy.

## Assignments

| | Status | Where |
|---|---|---|
| CC-028 | partly done: Church 1976 checked through two secondary sources only | `LITERATURE-REVIEW.md`, `RAMIFIED-CALCULUS-SPECIFICATION.md` §3 |
| CC-029 | done; no defect found | the same, §4; `Audit.lean` |
| CC-030 | done | `TYPICAL-AMBIGUITY.md` |
| CC-031 | done | `COMPREHENSION-AND-REDUCIBILITY.md` |
| CC-032 | done for the flat fragment | `RAMIFIED-CALCULUS-SPECIFICATION.md` §5 |
| CC-033 to CC-036 | done for individuals; higher argument types open | `COMPREHENSION-AND-REDUCIBILITY.md` |
| CC-037 | done | `SEMANTIC-MODELS.md` |
| CC-038 | done from the transcription | `STAR-12-LEDGER.csv` |
| CC-039 | 22 of 25 | `STAR-13-PROGRESS.md` |
| CC-040 | done | `REDUCIBILITY-DEPENDENCIES.csv`, `.md` |
| CC-041 | one partial result; the four questions stay open | `OPEN-MATHEMATICAL-QUESTIONS.md` |
| CC-042 | draft written; private, not in this repository | with Jack |
| CC-043 | done | `REPRODUCTION-INSTRUCTIONS.md` |
| CC-044 | this file | |

New Lean: ten modules in `Research/M3` (`DerivationKit`, `Reducibility`,
`PartitionModels`, `Star13`, `Star13Models`, `TypicalAmbiguity`, `OrderRaising`,
`ScopeKit`, `Embedding`, `Audit`) and `Research/M2/PrefixSplit.lean`. No existing
Lean file was changed. 370 new theorems, listed in `VERIFIED-DECLARATIONS.csv`.

## Limits

- "Not derivable" is always relative to theory A or B and proved by a model.
- The countermodels are for functions of *individuals*.
- C = D and `embed` assume a context with enough names of each type.
- Only ∗12·1 and ∗12·11 have been seen on a page image, by Codex. All other
  wording comes from the transcription.
- The ∗12 ledger lists direct citations of the two axioms in Vol. I. It does not
  follow indirect dependence into ∗14, ∗20 and ∗21.

## Decisions that need independent review

1. **The meaning of "predicative".** ∗12 says *matrix*; the calculus goes by order.
   Is order the right reading?
2. **Bound function variables of every order.** PM p. 173 uses predicative ones
   only. Keep Church's wider language, or narrow it?
3. **Comprehension as a separate principle.** PM has none in words; Landini, as
   reported by Wahl, takes reducibility as the only one. Is theory A the right
   baseline for calling an entry "reducibility-free"?
4. **Comprehension for two arguments.** C = D rests on it.
5. **Order against Church's *level*.** The stored number is his order. Rename it in
   the older file?
6. **∗10·121 in function position** (`star10_121_converse_fails`): a property of
   exact orders, or a misreading of PM?
7. **∗13 beyond reducibility.** If ∗13·101 is all that ∗13 and ∗14 need, should
   later work cite it or ∗12·1?
8. **CI.** The CC checks now run in a second job. If branch rules name required
   checks, that job should be added to them.

## For Codex to check first

1. `Comp2`, `Red`, `Red2` and `Theory` in `Reducibility.lean`: the statements.
2. `mon_base` in `PartitionModels.lean`: every countermodel rests on it.
3. `unary_from_binary`: the surprising inclusion.
4. `identT` in `Star13.lean` against ∗13·01.
5. `FTrace` and `FGTrace` in `Embedding.lean`: the exact fragment.
