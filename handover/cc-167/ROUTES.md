# ∗23: results and routes (CC-159 to CC-167)

26 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Base: `claude/star22-audit-cc142` (PR #201), which is unchanged.

## 1. Results

- **All 72 propositions of ∗23 are proved, in printed order,** from the premisses that PM's own route has: 71 as printed, and ∗23·81 emended, since the printed form is false.
- **No new primitive** was needed, nor any extension of the elimination.
- **58 follow from strict comprehension without any axiom of reducibility. The other 14 need ∗12·11,** and ∗12·1 is needed for none of the 72 if comprehension is strict (`SPECIFICATION.md` §4).
- **No route is EXACT, because PM print no demonstration in ∗23.** 61 are EXACT-ANALOGUE, 3 RECONSTRUCTED, 8 PARTIAL.

| File | Contents |
|---|---|
| `INVENTORY.md`, `STAR-23-INVENTORY.csv` | pages, statements, conventions, uncertainties (CC-159) |
| `SPECIFICATION.md` | definitions, types, scope, elimination, premisses, negative tests (CC-160, 161, 162, 166, 167) |
| `DEPENDENCIES.csv` | premisses for each proposition (CC-166) |
| `ROUTE-CLASSES.csv` | fidelity (CC-165) |
| `SUBSTITUTIONS.csv` | for each citation in ∗22, what takes its place in ∗23, and by what authority |
| `TACIT-STEPS.csv`, `T4-STEPS.csv` | the uncited steps of the models, read for two variables |
| `VERIFIED-DECLARATIONS.csv` | the 149 theorems with their axioms |

In `Research/M3`: `Star23.lean` (98 theorems), `Star23Premisses.lean` (21), `Star23Symbols.lean` (17), `Star23Negative.lean` (13).

## 2. How a route is followed

`Star22` and `Star22Rest` prove ∗22 for any list of arguments. `p23_1`, `p23_2` and so on are those proofs at two arguments. So the Lean proof of ∗23·N has the steps of ∗22·N and no others.
Where ∗22·N has printed lines, a theorem such as `p23_45_lines` has them for two variables. This is what "precisely analogous" (p. 226) asks for.

The citations are replaced thus (`SUBSTITUTIONS.csv`): ∗22·N by ∗23·N, ∗20·N by ∗21·N, ∗12·1 by ∗12·11, and ∗10 by the counterpart in ∗11. In ∗23·6 and ·94 the ∗10·1, ·11, ·21 are about the variable relation and stay.

## 3. Local classes (CC-165)

Standard: CC-126, version 2.2. The basis is "as in" for every route.

| Class | Routes | |
|---|---|---|
| EXACT-ANALOGUE | 61 | the model is EXACT (57) or EXACT-ANALOGUE (4) |
| RECONSTRUCTED | 3 | ∗23·81, whose statement is emended; ∗23·84 ·85, whose models are emended |
| PARTIAL | 8 | ∗23·32 ·43 ·48 ·49 ·54 ·55 ·6 ·94, as in ∗22: the same reference is wanting |

- **∗23·81** is weaker than its model, which is EXACT, because of the statement and not of the proof.
- **∗23·84 ·85** are printed rightly. They are RECONSTRUCTED only because their models are, whose misprint ∨ was emended to ∪. One could say EXACT-ANALOGUE. I took the lower class.
- **∗23·45** has ⊃ for ≡. The route is that of ∗22·45, with one step of ∗4 at the end.
- **Five routes use a proposition of ∗10 that has no counterpart in ∗11**: ∗10·251 in ∗23·351, ∗10·411 in ·551 and ·73, ∗10·413 in ·45 and ·59. PM print none, but say that the proofs are precisely analogous.
  They themselves cite ∗10·43 and ∗10·32 for two variables, at ∗21·3 and ∗21·21, and both those routes are EXACT-ANALOGUE. I followed that. The column "no_printed_counterpart" marks them. If it is not allowed, these five become PARTIAL, and 56 are left.
- **Uncited steps.** 25 quantifier steps, all from list T3-1.0, are carried over from the models; so are the references that PM say they leave out in ∗22 (T4, T4.1). None is new in ∗23. No quantifiers are exchanged.

## 4. Inherited classes

| Of the 61 EXACT-ANALOGUE | inherit PARTIAL | do not |
|---|---|---|
| by the printed reference, to ∗22·N, and the citations there | **34** | 27 |
| with the references PM say they leave out in ∗22 | **55** | 6 |

The 6 are ∗23·1 ·4 ·42 ·44 ·441 ·46, which rest on ∗10 and ∗11 only. For nearly all others the source is ∗20·13 and ∗20·14, or for relations ∗21·13 and ∗21·14, which stay PARTIAL by Jack's decision of 26 December. So "EXACT-ANALOGUE" should not be said of ∗23 without "most inherit PARTIAL".

Counted another way, through the citations put for two variables (columns "…substituted"), the figures for PARTIAL are the same, 34 and 55.

## 5. Tried, and given up

- **To prove ∗23·81 as printed.** It is false (`star23_81_refuted`).
- **To do without ∗12·1 altogether,** on ∗12·11 alone. It does not give ∗23·41 (`binary_not_enough`); with strict comprehension it does.
- **To do without ∗12·11.** 14 propositions refuse (`star23_not_free`).

## 6. Checks

149 theorems. Axioms: 16 none, 10 `propext` and `Quot.sound`, 123 also `Classical.choice`. No `sorry`, `admit` or new axiom, and no proof of an earlier pull request is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too, and `ramified_regression.py` has two more controls. No check was removed or relaxed.

## 7. For review

1. A second reader for ∗23·81, p. 228, on another copy.
2. The five routes with a proposition of ∗10 that has no counterpart in ∗11 (§3).
3. ∗23·84 ·85: RECONSTRUCTED, or EXACT-ANALOGUE (§3)?
4. Which inherited figure to quote (§4)? The question is open for ∗22 too.
5. The two readings of `SPECIFICATION.md` §2 that are ours: predicative arguments, and the smallest scope in xRy.
