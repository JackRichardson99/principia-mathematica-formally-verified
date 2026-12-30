# Review package, CC-066 to CC-090

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only; nothing merged or
published. Baseline: `BASELINE.md` (PR #184 at `a863a24`, untouched). Branch:
`claude/historical-calculus-cc066`. The calculus studied is one reading of PM, adopted
provisionally on Jack's instruction. No theorem below is a theorem about PM itself.

## 1. Results

1. **The readings "matrix" and "order" are not equivalent** when reducibility is assumed
   for one and two arguments only. They agree up to two arguments and part at three.
2. **∗12·1 is used at compound expressions.** ∗14·17 displays one instance, at "x = b".
   Definitions from ∗33 on rest on others, some quantified, through ∗20·3 and ∗21·3.
3. **∗12·11 gives ∗12·1** if the axioms are for expressions and comprehension is present;
   not if they are for letters.
4. **A0 < A < B < C = D** for expressions. For letters B and C are incomparable.
5. **The restriction to predicative apparent variables** costs the logic nothing. It
   does cost strict comprehension something. In the order reading it costs nothing at
   the types examined.
6. **The classes of ∗13 stand**: six, seven, twelve.
7. **∗14:** a language of descriptions as incomplete symbols, with a correct elimination.
   All 47 propositions are derived. 25 need no axiom, 8 need ∗13·16, 12 ∗13·101, 2
   ∗13·16 with the existence of a predicative function. **None needs ∗12·1 itself**; but
   ∗13·101, which the twelve need, is beyond comprehension too.
8. **Functions of functions need not be extensional**: not derivable in any theory here.
9. **`XTrace` and `GTrace`:** open still. A natural kind of separating model is excluded.

## 2. Corrections to earlier statements

| Earlier | Now |
|---|---|
| CC-065, result 7: with reducibility the strict and the order reading prove the same | proved with reducibility at *every* arity, in a well-formed context with enough names; false with ∗12·1 and ∗12·11 alone. All arities suffice; that they are necessary is not shown |
| CC-044: C = D | depends on the reading of ∗12·11 and on comprehension (table in `THEORY-HIERARCHY.md` §1) |
| CC-053, question 5: functions of functions open | closed, and holds in the historical calculus |
| CC-054: arity k+1 gives arity k | for letters it fails under PM's restriction |
| "Comprehension and reducibility are independent" (CC-065, result 6) | right for letters; the expression form contains comprehension at its own arity |
| M3 follows the Introduction on "predicative" | the historical calculus follows ∗12, as the Preface p. viii directs |
| "The restriction loses generality" (`unrestricted_proves_more`) | the loss lies in the axioms one may state, not in the logic |
| On this branch, commit `6b75ba8`: ∗14·32 with "⊃" | printed "≡"; proved so since `8102f5d` |

## 3. Assignments

| | Status | Where |
|---|---|---|
| CC-066 | done | `BASELINE.md` |
| CC-067, 068, 070, 072 | done | `HISTORICAL-CALCULUS.md` |
| CC-069 | done: not equivalent | `PREDICATIVITY-EQUIVALENCE.md` |
| CC-071 | done from the transcription; implicit uses sampled, page images outstanding | `REDUCIBILITY-EVIDENCE.md`, `REDUCIBILITY-USES.csv` |
| CC-073 to 076 | done | `THEORY-HIERARCHY.md` |
| CC-077 | strict: settled. Order: settled for predicative arguments; **rest open** | the same, §6 |
| CC-078 | done by the same author | `COUNTERMODEL-INVENTORY.md` |
| CC-079, 080 | done | `STAR-13.md`, `STAR-13-HISTORICAL.csv` |
| CC-081 | done from the transcription | `STAR-14-INVENTORY.csv` |
| CC-082 to 084 | done | `STAR-14.md` §§1–3 |
| CC-085 | derivations for all 47; printed route followed for 13 | §§4–5 |
| CC-086 | done, except necessity for ·123, ·124, ·26, ·3 | §4 |
| CC-087 | **all four M2 questions open**; one narrowed | `OPEN-MATHEMATICAL-QUESTIONS.md` |
| CC-088 | two formalizations examined; Church, Landini, Mares, Peressini unread in full | `LITERATURE-COMPARISON.md` |
| CC-089 | done; private, not in this repository | with Jack |
| CC-090 | this directory | |

## 4. Principal theorems

| Claim | Theorem | Commit |
|---|---|---|
| the calculus | `Hist`, `hist_iff` | `779e714` |
| completeness, conservativity of the logic | `complete`, `conservative`, `logic_conservative` | `01c6e21`, `779e714` |
| 1 | `order_up_to_two`; `letters_separate`, `one_separate`, `expressions_separate` | `4732dc3`, `a21b752` |
| 3, 4 | `descend`, `E_C_eq_D`, `expression_chain`, `letter_chain` | `0446c58` |
| 5 | `strict_not_conservative`; `order_conservative`, `readings_differ` | `dc1b0a5`; `7e9cb42` |
| 6 | `six`, `seven`, `twelve`, `twelve_two`, `twelve_back`, `two_back` | `877f01c`, `9d74ecc` |
| 7 | `elim_apply`, `elim_typed`, `elim_true`; `need_symm`, `need_subs`, `need_17` | `0e328bf`, `6b75ba8`, `8102f5d` |
| 8 | `ext_not_derivable_M3` | `a85bfcb` |
| 9 | `contract_all` | `f2ff38e` |

All declarations with axioms: `VERIFIED-DECLARATIONS.csv` (429). Commands:
`REPRODUCTION-INSTRUCTIONS.md`. Assumptions: `AXIOM-AND-SEMANTIC-AUDIT.md`. No existing
Lean file was changed.

## 5. Recommended order of review

1. **Definitions**, `Historical.lean` §1 with `PBound`, `HTrace`
   (`RestrictedVariables.lean`) and `Matrix`: do they say what p. 172–174 says?
2. **∗14·17 on the page image** (`PAGE-IMAGE-LIST.md`). The preference for expressions
   leans on it.
3. **`complete`** (`Structures.lean`). Conservativity and most of ∗14 rest on it.
4. **`expressions_separate`** (`Ternary.lean`): result 1.
5. **`strict_not_conservative`** (`Laundering.lean`), then `order_conservative`.
6. **`DF`, `elim`** (`Descriptions.lean` §1), then the statements of `Star14.lean` against
   pp. 184–195.
7. `STAR-13-HISTORICAL.csv`, `STAR-14-INVENTORY.csv` against the theorems they cite.

## 6. Decisions for Jack and Codex

1. Is the hereditary clause in "predicative" accepted? It is ours
   (`HISTORICAL-CALCULUS.md` §3).
2. Strict or order? At three arguments and more the choice now matters even with PM's
   axioms.
3. Should ∗20 and ∗21 cite ∗12·1 at expressions, as their use from ∗33 on suggests?
4. In ∗14, cite the printed premiss or the weakest one? Both are recorded.
