# Corrections to earlier statements

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.

| Earlier | Now | Lean |
|---|---|---|
| CC-066 to CC-090: predicative functions have predicative arguments, as a feature of the historical calculus | our addition; experimental. Without it the hierarchy and the comparison of readings stand | `n_expression_chain`, `n_readings_part` |
| CC-090, result 5: *wider apparent variables* make strict comprehension non-conservative | the cause is comprehension for expressions that are not matrices, at the higher orders. With matrices only it is conservative | `matrix_conservative_all` |
| CC-090, `THEORY-HIERARCHY.md` §6: functions of coded functions would have to respect the coding | they need not | `order_conservative_all` |
| CC-090, `STAR-14.md` §4: ∗14·3, ·32, ·331, ·332 have the strength of ∗13·101 with ∗13·16 | sufficient, but too strong | `need_3`, `need_scope`, `three_not_symm` |
| CC-085: the printed route of ∗14 followed for 13 propositions | for 47: 38 exactly, 9 in part | `STAR-14-ROUTES.csv` |
| `CONSERVATIVITY-STAR-9-11.md` (CL-096): contraction at (∃x)(∃w)A(x, w) open in `XTrace` | it is derivable | `xtrace_taut` |
| CC-087, question 4: `TTrace`, no progress | conservative over formulas without such functions | `term_conservative` |
| Within this branch, header of `ClassPremisses.lean` in an earlier commit: ∗20·54 gives back reducibility | was not proved, and is withdrawn; ∗20·18 gives back Leib | `need_leib_18` |

Up to 25 December 2026 no file of an earlier handover was changed. Where a page there differs
from this one, this one is later.

## 29 December 2026, after Codex's review (item 7)

These corrections were made in the files themselves. No theorem or proof is changed.

| Place | Said | Now says |
|---|---|---|
| `cc-065`: result 7, decision 1, question 16, `PREDICATIVITY-AND-VARIABLES.md` §3; comments of `MatrixPredicativity.lean` | "with reducibility" | with reducibility at every number of arguments. The text is the same as in PR #184; where it speaks of PR #185, that is this branch |
| `cc-090/OPEN-MATHEMATICAL-QUESTIONS.md`, question 16; `cc-090/THEORY-HIERARCHY.md` §5; `ASSUMPTION-REGISTER.csv`, A32 | the literal reading contains reducibility, or is reducibility | it contains reducibility at every number of arguments, in a well-formed context; the comparison with order comprehension also needs enough names |
| `cc-090/CC-090-HANDOVER.md` §2, first row | the readings agree "only with" reducibility at every arity | that is sufficient; it is not shown to be necessary |

What is proved: reducibility at every number of arguments makes the strict and order readings
agree (`strict_with_reducibility`), and ∗12·1 with ∗12·11 alone does not (`general_separate`,
`expressions_separate`). Nothing here excludes some other axiom, weaker than reducibility at
every number of arguments, that would also make them agree.
