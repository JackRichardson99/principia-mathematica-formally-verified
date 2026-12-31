# ∗23: results and routes (CC-159 to CC-167)

26 December 2026 · Claude (AI-assisted) · provisional.
**Nothing here has been independently verified.** **Amended twice:** on 28 December 2026 five routes of §3 became PARTIAL (§8), and on 29 December they went back to EXACT-ANALOGUE (§9). On the same day ∗23·81 and ∗23·74 changed (§10), and Codex reviewed the records (§§11, 12). **The present figures are in §10:** 61 EXACT-ANALOGUE, 2 RECONSTRUCTED, 9 PARTIAL. Those of §§1 to 9 are kept as they were given. Base: `claude/star22-audit-cc142` (PR #201), which is unchanged.

**Status, 30 December 2026.** Codex reviewed parts of these records on 29 December, twice: it read records and Lean text, and did not open the printed pages or run Lean. What this page says of branches, drafts and pull requests holds for the day it was written. Whether it has been merged is seen in the repository's history, and being merged settles no class and adopts no provisional decision.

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

## 8. Decisions of 28 December 2026 (CC-178, CC-179)

**The part on missing counterparts in ∗11, with its figures, is superseded by §9.** It is left as it was written. The rest stands.

Jack relayed Codex's directions. They answer questions 2 and 3 of §7, and in part question 4.

**Missing counterparts in ∗11.** "Record p. 212 as express authorization for transfer by analogy. Do not automatically authorize missing ∗11 counterparts." Each of the five routes was looked at for itself:

| Route | Wanted for (x, y) | Nearest in ∗11 | Does PM cite it for two variables here? | Class before | Class now |
|---|---|---|---|---|---|
| ∗23·351 | ∗10·251 | ∗11·25 is ∗10·252 | no | EXACT-ANALOGUE | PARTIAL |
| ∗23·45 | ∗10·413 | ∗11·4, for the product | no | EXACT-ANALOGUE | PARTIAL |
| ∗23·551 | ∗10·411 | ∗11·4, for the product | no | EXACT-ANALOGUE | PARTIAL |
| ∗23·59 | ∗10·413 | ∗11·4, for the product | no | EXACT-ANALOGUE | PARTIAL |
| ∗23·73 | ∗10·411 | ∗11·4, for the product | no | EXACT-ANALOGUE | PARTIAL |

- ∗21·21, ·22 and ·3 are different: there PM print ∗10·32, ∗10·301 and ∗10·43 themselves. What we drew from them for these five is given up.
- **For ∗23 the sentence is on p. 226 and not p. 212:** the proofs "are precisely analogous to those of analogous propositions in ∗22". It names no substitution, so we take the one of p. 212.
- **A passage that may authorize them.** "All the propositions of ∗10 have analogues which hold for two or more variables. The more important of these are proved in what follows" (p. 161), and most of those that follow are proved by using the proposition of ∗10 twice (pp. 161–162). It says that the
  three analogues hold. It does not say that they may be used where they have not been stated. We do not rely on it. If Jack or Codex accept it, the five go back to EXACT-ANALOGUE.
- **Derivability is not in question.** The three hold for two variables, and the Lean proofs of the five routes are unchanged.

| Local class | Before | Now |
|---|---|---|
| EXACT-ANALOGUE | 61 | **56** |
| RECONSTRUCTED | 3 | 3 |
| PARTIAL | 8 | **13** |

| Of the EXACT-ANALOGUE | inherit PARTIAL | do not |
|---|---|---|
| by the printed reference, to ∗22·N, and the citations there | 34 of 61, now **31 of 56** | 27, now 25 |
| with the references PM say they leave out in ∗22 | 55 of 61, now **50 of 56** | 6 |

The change is in no route's favour: no inherited class gets better or worse, and the smaller figures only come from the five that left. ∗23·6, ·633 and ·74 cite one of the five when the citations are put for two variables. They inherited PARTIAL already, and the columns "inherits_substituted" now name the new source.
In `ROUTE-CLASSES.csv`, "class_before" has the old class.

**∗23·84 ·85** stay RECONSTRUCTED "pending resolution of the corresponding ∗22 typography". On the same day the work on the printed pages (CC-186, CC-187), which will have its own record, reported this about p. 224:

- ∨ is printed in both ∗22·84 and ∗22·85, and is plainly different from the ∪ of ∗22·86 two lines below. The second edition still has ∨, and no list of errata mentions it. So it is not a fault of one copy.
- PM use ∗22·84 with ∪ themselves, at ∗24·493 (p. 238). With ∗22·86 and ·87 that supports the reading ∪, but the authors never made the correction.

So the emendation of ∗22·84 ·85 is supported and still editorial, and RECONSTRUCTED is what the standard gives for the models. Whether ∗23·84 ·85, which are printed rightly, should follow them is left to Jack and Codex. The class is not changed here.

**∗23·81.** The same report: the authors' "Additional errata to Volume I", in Volume II (1912), have for p. 228 'for "∸R ⋐ ∸S" read "∸S ⋐ ∸R"'. That is our emendation, and so it is the authors' own. This answers question 1 of §7 as to the print. The class stays RECONSTRUCTED, since the statement as first printed is emended.

**The notice of p. 221** names ∗22·33 ·34 ·35 and ∗20·43 and no number of ∗21 or ∗23. In ∗23 a reference is left out where the model leaves it out, on the strength of p. 226.

## 9. Decision of 29 December 2026: T5, and the five routes again

The question left open in §8 was put to Jack: "Accept page 161 as authority for two-variable forms PM never state?" The answer was "Yes, page 161 is enough"; we had recommended the opposite. Jack then relayed Codex's approval: "The combined authority of pp. 161 and 226 permits restoration of the five affected ∗23 routes to EXACT-ANALOGUE", on five conditions.
They are T5, version 2.3 of the standard (`STANDARD.md` §4.6, on `claude/standard-decisions-cc172`). Each route was checked against them, and `UNNUMBERED-ANALOGUES.csv` has the finding for each.

| Route | 1. Identifiable | Unnumbered analogue, in Lean | 5. Anything more drawn from it? | #211 | 28 December | Now |
|---|---|---|---|---|---|---|
| ∗23·351 | ∗10·251, in a line of ∗22·351 | `xy_10_251` | no | EXACT-ANALOGUE | PARTIAL | **EXACT-ANALOGUE** |
| ∗23·45 | ∗10·413, in the last line of ∗22·45 | `xy_10_413` | ∗11·33, by T3-07 | EXACT-ANALOGUE | PARTIAL | **EXACT-ANALOGUE** |
| ∗23·551 | ∗10·411, the reference of ∗22·551 | `xy_10_411` | no | EXACT-ANALOGUE | PARTIAL | **EXACT-ANALOGUE** |
| ∗23·59 | ∗10·413, in the last line of ∗22·59 | `xy_10_413` | ∗11·33, by T3-07 | EXACT-ANALOGUE | PARTIAL | **EXACT-ANALOGUE** |
| ∗23·73 | ∗10·411, the reference of ∗22·73 | `xy_10_411` | no | EXACT-ANALOGUE | PARTIAL | **EXACT-ANALOGUE** |

- **2 and 3, structure, binding, scope, freshness, types.** Each is stated with "(x)" over "(y)" written out, and has (x, y) for x and no other change. The originals were read on pp. 149 and 154. The form for one variable and the form for two are instances of one Lean theorem. No order of quantifiers is changed.
- **4, derivable.** `analogues_pure` proves the three in the calculus with no axiom of comprehension, reducibility or ∗13·101. Nothing is added to the calculus.
- **5 turned something up.** ∗10·413 ends in "≡ₓ", and ∗22·45 ·59 and ∗23·45 ·59 need "≡" between the closed expressions. That is ∗10·271, or ∗11·33, which our lemma `n10_413` made silently. It is allowed by T3-07, on the same conditions as at ∗22·43. It is now a row in `TACIT-STEPS.csv` for each of the four, and `use_10_413` makes it by itself. No class turns on it.
- **Counts:** 61 EXACT-ANALOGUE, 3 RECONSTRUCTED, 8 PARTIAL. Of the 61, 34 inherit PARTIAL by the printed citations, and 55 with the references that PM say they leave out in ∗22. Uncited quantifier steps: 27, for the 25 of §3.
- **The ground is not the one of #211.** Then we argued from ∗21·3 and ∗21·21, where PM cite ∗10·43 and ∗10·32 for two variables themselves. That argument stays given up.
- **What it does not do.** ∗23·48 and ∗23·49 want an uncited ∗10·413, as their models do, and stay PARTIAL. T5 gives a form of what the model cites, and excuses no reference that the model leaves out.
- ∗23·6, ·633 and ·74 cite one of the five; the columns "…_substituted" are as in #211 again. In the five rows "class_before" has both earlier classes, and "no_printed_counterpart" still marks them.

**New Lean:** `Research/M3/Analogues23.lean`, ten theorems.

## 10. Choices of 29 December 2026, provisional

Jack asked the project's coordinator, another Claude, to settle the open decisions. These are its choices and not Jack's or Codex's own words. Codex concurs in them, and Jack has not adopted them in Jack's own words: they stay provisional (§12). Each can be undone: "class_before" has the class that it replaces. The last item is a finding of ours.

- **∗23·81: RECONSTRUCTED → EXACT-ANALOGUE, author-corrected.** The page has "∸R ⋐ ∸S", which is false. The "Additional errata to Volume I" in Volume II (1912) say: 'p. 228, in ∗23·81, for "∸R ⋐ ∸S" read "∸S ⋐ ∸R"'. A correction by the authors does not of itself lower the class (`STANDARD.md` §4.7).
  On its other grounds the route is as ∗22·81, which is EXACT on references alone. The printed form and its refutation stay on record.
- **∗23·84 and ∗23·85 stay RECONSTRUCTED.** Their models rest on our own emendation of ∨ to ∪, which no list of the authors' errata has.
- **∗23·45 is printed with ⊃ only** (p. 227), and no list of errata mentions it. ∗25·47 needs the converse. Its class stands, since the route proves what is printed.
- **∗23·74: EXACT-ANALOGUE → PARTIAL.** Found while recording ∗23·45. ∗22·74 uses ∗22·45 twice as an equivalence, and so does the proof of ∗23·74 by analogy, but ∗23·45 gives only ⊃. The converse is derivable (`p23_45_lines`) and neither printed nor cited. ∗25·47 has the same gap and it is counted there, so it has to be counted here. We had overlooked it in #211.
  If ∗23·45 is one day read with ≡, ∗23·74 goes back.

| Local class | #211, and §9 | Now |
|---|---|---|
| EXACT-ANALOGUE | 61 | **61** (with ∗23·81, without ∗23·74) |
| RECONSTRUCTED | 3 | **2** |
| PARTIAL | 8 | **9** |

Of the 61, **33** inherit PARTIAL by the printed citations and 28 do not; with the references that PM say they leave out in ∗22 it is **55** and 6. No other route cites ∗23·74 or ∗23·81.

## 11. After Codex's review of the CC-190 package

29 December 2026. Codex read the records and selected Lean proofs; it wrote that it did not open the printed pages or run Lean. We reproduced each finding before changing anything. **No class and no count of §10 changes.**

- **Codex concurs** (for what that decides, see §12) in the five routes of §9 on each of the five conditions, and in the choices of §10, with ∗23·74.
- **T5 (3), the instantiation.** That a schema is well typed does not show that what a route puts into it meets the conditions. `UNNUMBERED-ANALOGUES.csv` now says for each route what is put for each function, in the column "condition_3_at_this_use". All five meet the condition. The standard says so in §4.6.
- **T3-01 at ∗23·45 ·551 ·59.** The side that does not change is ∗4·2 with ∗11·11, `sm_refl` in the models. It was not in `TACIT-STEPS.csv`; it is now, there and for ∗22·45 ·551 ·59. Uncited quantifier steps: 30, for the 27 of §9.

## 12. Who decided what, and which reading the columns give

29 December 2026, after Codex's second look. **No class or count changes.**

| Question | Decided by | Codex | Adopted by Jack in Jack's own words |
|---|---|---|---|
| T5, and with it the five routes of §9 | Jack, who relayed Codex's approval | approved | **yes** |
| ∗23·84 and ∗23·85 stay RECONSTRUCTED | Jack, relaying Codex, on 28 December, "pending resolution" of the print of ∗22; that they stay so now that the ∨ is confirmed, the coordinator on the 29th | its direction; concurs in the second | the first **yes**, the second no |
| ∗23·81 author-corrected, EXACT-ANALOGUE | the coordinator, under the authority that Jack delegated on 29 December | concurs | no |
| ∗23·45 keeps its class, though printed with ⊃ only | the same | concurs | no |
| ∗23·74 PARTIAL | us: a finding made under the rules already in force | concurs | no |

"No" means that Jack has not been asked, or has not said so. What stands with "no" is provisional.

**The columns of inheritance in `ROUTE-CLASSES.csv`.** "inherits_with_omitted" follows the printed reference to the model in ∗22, and what the model cites and leaves out. "inherits_substituted_with_omitted" follows instead what takes their place in ∗23. A reading that joins the two, as the dependency graph does, has more sources: for ∗23 the class comes out the same, but ∗21·13 and ∗21·14 are added to the first column's list in 22 routes.
