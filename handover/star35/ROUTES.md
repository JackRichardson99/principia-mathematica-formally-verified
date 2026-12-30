# ∗35, relations with limited domains and converse domains: results and routes

30 December 2026 · Claude (AI-assisted) · provisional. **Nothing here has been independently verified.**

**Status, 30 December 2026.** Codex reviewed commit c3a4752 on the records and the Lean text, and did not open the page images or run Lean. What that changed is in §9. What this page says of branches, drafts and pull requests holds for the day it was written. Whether it has been merged is seen in the repository's history, and being merged settles no class and adopts no provisional decision.

Written as PR #241 on `claude/project-thread-hbp7ca` (PR #239, commit f9d19cc), which has ∗34; it is unchanged.
The project's coordinator started ∗35 on 30 December under the authority that Jack delegated, on the six conditions of Codex's review of ∗34 (§7). Jack has not approved ∗35 in Jack's own words.

## 1. Results

- **∗35 is complete: 8 definitions and 97 propositions, all proved.** 96 are proved as printed. ∗35·89 is proved as PM corrected it in 1912.
- **Provisional local classes: 20 EXACT, 13 EXACT-ANALOGUE, 58 PARTIAL, 6 UNRESOLVED, none RECONSTRUCTED.** PM print lines at 38 propositions and references only at 24, send the reader to another proof at 29, and print nothing at 6.
- **16 of those classes, 9 EXACT and 7 EXACT-ANALOGUE, rest on the notice of p. 272,** for the first time. Codex accepted each of them, and the coordinator adopted that provisionally; Jack has not, in Jack's own words (§3). Without the notice there would be 11 EXACT, 6 EXACT-ANALOGUE and 74 PARTIAL.
- **Of the 20 EXACT, 12 inherit UNRESOLVED.** PM print nothing at ∗35·101 ·102 ·103, which say what R↾β, α↿R↾β and α↑β are, and cite them everywhere. Quote the classes only with that (§4).
- **All 97 follow from ∗12·1 and ∗12·11, and all from comprehension by order under conditions. For 58 there is no condition on orders** (§5).
- **No new primitive** was needed.

| Question | File |
|---|---|
| Is this what the page says? | `STATEMENT-FIDELITY.csv` (also the inventory) |
| Does the proof go as PM say it goes? | `LOCAL-FIDELITY.csv` |
| Does it rest on routes that do not? | `INHERITED-FIDELITY.csv` |
| Does it follow, and from what? | `DERIVABILITY.csv` |

| Other files | |
|---|---|
| `SPECIFICATION.md` | pages, definitions, scopes, types, premisses, readings that are ours |
| `CONCORDANCE.csv` | the lines of each proof beside the printed references, with what is added |
| `TACIT-STEPS.csv` | uncited quantifier steps that the standard allows, and steps of the Lean proof only |
| `T4-STEPS.csv` | references left out under a notice of PM, p. 221 or p. 272, each with its evidence |
| `P272-ENDINGS.csv` | every ending of the kind that p. 272 speaks of: 19 for which it is used, and 21 refused |
| `EXCHANGES.csv` | exchanges of quantifiers: one cited, and one cited in the model |
| `UNAUDITED-DEPENDENCIES.csv` | for each route, the numbers of ∗1 to ∗13 behind it, which have no class |
| `ROUTE-CLASSES.csv` | the second to fourth records in one table, for the dependency graph |
| `VERIFIED-DECLARATIONS.csv` | the 198 theorems with their axioms |

In `Research/M3`: `Star35Kit.lean` (the four relations), `Star35.lean` (the propositions) and `Star35Premisses.lean` (what they rest on).

## 2. How a route is followed

As for ∗34. Each proof begins from ∗35's own printed evidence. Analogies are only those that PM direct, and each names its model in `LOCAL-FIDELITY.csv`.
Where PM print only "Similar proof", with no number (∗35·452 ·453 ·454 ·461 ·462 ·481 ·672 ·86 ·882), the model is the nearest demonstration before it. That is ∗35·451, ·46, ·48, ·671, ·85 or ·881, and it is our reading of the page.
The Lean proofs work at names x, y, z, as PM do with real variables, and generalize at the end.

## 3. Local classes

Standard: CC-126, version 2.3, with §§4.7 and 4.8 (PR #222, commit b70a543), themselves provisional.

| Class | Routes | |
|---|---|---|
| EXACT | 20 | lines ∗35·11 ·12 ·13 ·22 ·31 ·354 ·43 ·44 ·46 ·471 ·82 ·822 ·831 ·87 ·91; references ·1 ·81 ·812 ·88 ·892 |
| EXACT-ANALOGUE | 13 | ·14 ·16 ·17 ·23 ·32 ·33 ·34 ·431 ·432 ·441 ·442 ·461 ·462 |
| PARTIAL | 58 | lines ·15 ·21 ·26 ·35 ·451 ·48 ·51 ·61 ·63 ·671 ·68 ·7 ·71 ·75 ·76 ·83 ·834 ·85 ·881 ·89 ·891 ·9 ·93; similar proof ·18 ·351 ·352 ·452 ·453 ·454 ·481 ·52 ·53 ·64 ·66 ·672 ·86 ·882 ·931 ·932; references ·41 ·412 ·413 ·42 ·421 ·422 ·62 ·641 ·642 ·643 ·644 ·65 ·832 ·84 ·895 ·92 ·94 ·941 ·942 |
| UNRESOLVED | 6 | nothing printed: ·101 ·102 ·103 ·472 ·473 ·474 |

### The six with nothing printed

∗35·1 has "[∗21·3 . (∗35·01)]", and the three after it have nothing. ∗35·471 is demonstrated, and the three after it have nothing. No note sends the reader back.
What PM had in mind is hardly in doubt. But the rule that Codex set at ∗33·103 is that without a printed demonstration, reference or note there is nothing to compare with. **I have followed it, and list the models as conjectures of ours.** It has a large effect here (§4). Codex was asked whether it was meant for a case like this, and says that it was: how surely we can supply a proof, and whether we may ascribe it to PM, are two questions (review, §5).

### Why the 58 are PARTIAL

A route can stand in more than one row. `LOCAL-FIDELITY.csv` says where each is wanted.

| What is used and not cited | Where |
|---|---|
| ∗21·43, that relations are equal if they hold of the same terms, where p. 272 does not reach | ·21 ·26 ·35 ·351 ·352 ·41 ·412 ·413 ·42 ·421 ·422 ·451 ·452 ·453 ·454 ·48 ·481 ·51 ·52 ·53 ·76 ·84 ·881 ·882 ·89 |
| ∗20·57, a property of classes asserted of DʻR, ᗡʻR or CʻR with no identity cited in the form it wants | ·61 ·62 ·63 ·64 ·641 ·642 ·65 ·66 ·671 ·672 ·68 ·7 ·71 ·75 ·83 ·85 ·86 ·9 ·92 ·93 ·931 ·932 |
| ∗23·481, ∗23·54, ∗23·55: equals put for one another in a product, or on the left or the right of "⋐" | ∗23·481 at ·15 ·18; ∗23·54 at ·75; ∗23·55 at ·92 |
| that P = Q gives P↾β = Q↾β and α↿P = α↿Q; PM have no proposition for it | ·26 |
| ∗20·59, to turn an identity round for ∗20·57 | ·7 ·71 ·93 ·931 ·932 |
| ∗20·22, to join equations of classes | ·62 ·63 ·641 ·642 ·65 ·66 ·75 ·9 ·93 ·931 |
| ∗21·21 ·22, to turn an equation of relations round or to join two | ∗21·22 at ·15 ·18 ·26 ·643 ·644 ·75 ·76 ·832 ·895; ∗21·21 at ·75 ·76 ·891 |
| ∗21·57, a property of relations asserted of Cnvʻ(α↿R) and the like | ·51 ·52 ·53 ·84 |
| ∗30·37 or the like, R = S .⊃. DʻR = DʻS | ·63 ·66 ·68 ·9 ·92 |
| ∗14·32, a change of scope, with ∗33·12 (·121, ·122) for it | ·94 ·941 ·942 |
| ∗23·34, for "⊍" | ·41 ·412 ·413 |
| ∗23·33, for "∩̇" | ·834 |
| ∗22·51, ∗23·5 ·51 ·52 ·57: order and repetition in products and sums | ∗22·51 at ·63 ·66 ·75; ∗23·51 ·52 at ·15 ·18; ∗23·5 at ·18; ∗23·57 at ·832 |
| ∗25·36, to leave out Λ̇ | ·643 ·644 |
| ∗24·23 | ·75 |
| ∗24·51, ∗25·51, from ∼∃! to "= Λ" | ∗24·51 at ·891; ∗25·51 at ·9 |
| ∗25·15 | ·89 |
| ∗22·43 | ·68 |
| ∗23·83 ·551 | ·832 |
| ∗33·16, ∗22·56, for Cʻ | ·9 |
| ∗34·27 ·28 | ·895 |

PM do cite several of these at other places of ∗35: ∗23·34 at ·42, ∗23·33 at ·11 ·12 ·13 ·822, ∗25·15 at ·471, ∗24·51 at ·471 ·88 ·9, ∗25·51 at ·88. So their omission is no rule of theirs.
∗35·42 ·421 ·422 have all but ∗21·43 cited. They have no printed last line, so that p. 272 says nothing of them.

### The notice of p. 272: first uses

"We shall in future omit these steps, and write '⊃⊢. Prop' after we have established xRy .≡. xSy or Hp .⊃: xRy .≡. xSy." In force from ∗34·3, provisionally, under the five limits of standard §4.8 (2). The coordinator has said that it may be applied here.

**It is used at 17 routes, and the class of 16 rests on it.** By the third limit each of these was to be reviewed by Codex one by one, with the original beside the normalized text. **Codex accepted all 16** (review of c3a4752, §3), reading the transcription and not the page images. The coordinator adopted that on 30 December, provisionally, under the authority Jack delegated. It is not an adoption by Jack. The verdicts are in the column "review" of `P272-ENDINGS.csv`.

| | Routes | Class with the notice | Without it |
|---|---|---|---|
| PM print the last line | ·11 ·12 ·13 ·22 ·31 ·354 ·82 ·822 ·831 | EXACT | PARTIAL |
| Similar proof, the last line being that of the model | ·14 ·16 ·17 ·23 ·32 ·33 ·34 | EXACT-ANALOGUE | PARTIAL |
| ∗23·33 is wanting as well | ·834 | PARTIAL | PARTIAL |

| ∗35, 97 propositions | EXACT | EXACT-ANALOGUE | PARTIAL | UNRESOLVED |
|---|---|---|---|---|
| with the notice (recorded) | 20 | 13 | 58 | 6 |
| without it | 11 | 6 | 74 | 6 |

- **What was checked at each:** that the line is the last before "Prop"; that its first and its last side are the sides of the equation, in that order; that x and y (x and z at ·354) are real variables, different and not free elsewhere; that there is no hypothesis; that no side has a description. So nothing has to be shown to exist and there is no scope.
- **All are "normalized".** The last line is a chain of "≡", of which I take the first and the last side. And the check in the graph has no rule for the signs "↿", "↾" and "↑", so that these are written out by ∗35·01 to ·04 with new bound letters: x(α↿R)y as x{ûv̂(u∈α.uRv)}y. The column for the ending as printed has PM's own first line, last line and proposition, with their signs, dots and brackets. The check as it stands at commit 92a10a1 takes all 19 records. I have not changed it.
- **Where the page differs from the normalized form in dots or brackets:** ∗35·22 ends "≡: … :.⊃⊢" and ·831 "≡:. … ::⊃⊢", the dots showing scope only. At ·11 ·822 the first side, and at ·82 both, are in round brackets, where we have braces. ∗35·354 is stated with "R | α↿S" without brackets, which its last line has; ·16 and ·17 likewise have "R ∩̇ α↿S" and "R ∩̇ S↾β". None of this changes what the check of p. 272 finds. **At ·16 and ·17 the brackets are our reading.** At ·17 "(R ∩̇ S)↾β" could be meant too, but would only repeat the side before it.
- **∗35·16 and ·17 are two equations each,** and have two records.
- **A similar proof has no last line of its own.** I take that of the model, turned to the new proposition, since the notice belongs to the way in which the model is written. **The line is supplied by us; PM print none at ·14 ·16 ·17 ·23 ·32 ·33 ·34.** Codex accepts it where PM direct the proof, the model has such an ending, the turned line is recorded, and whatever else the turning needs is accounted for apart.

**21 endings are refused** (`P272-ENDINGS.csv`):

| Why | Routes |
|---|---|
| a description in a side | ·35 ·351 ·352; ·51 ·52 ·53; for classes ·61 ·64 ·671 ·672 |
| a description in a side and in the hypothesis | ·881 ·882 |
| a description in the hypothesis only | ·48 ·481 |
| the sides in the other order, and a description in the hypothesis | ·451 ·452 ·453 ·454 |
| the last line is "(1) . (2)" or "(1) . (2) . (3)" | ·21 ·76 |
| the last line is two implications together | ·89 |

If descriptions were let in, ∗35·35 ·48 ·881 would be EXACT, and ·351 ·352 ·481 ·882 EXACT-ANALOGUE. **∗35·48 is the clearest case:** its two sides have no description and only the hypothesis "ᗡʻP ⊂ α" has one, which has a scope of its own. Codex thinks that the notice could safely be extended to such a hypothesis. That would need a decision, and there is none: ·48 and ·481 stay PARTIAL.

### The notice of p. 257

Kept as narrow as the standard has it: ∗20·57 only, the identity cited at the place, and the class first. **No route of ∗35 uses it.**
At ∗35·7 ·71 PM cite an identity where they need it, ∗35·64, ᗡʻ(R↾β) = β ∩ ᗡʻR, and at ·93 ·931 ·932 they cite ∗35·9. Both have the description first. So ∗20·59 is wanting too, as at ∗33·13.

| Reading | Leave PARTIAL | EXACT, EXACT-ANALOGUE, PARTIAL, UNRESOLVED |
|---|---|---|
| **As the standard stands (recorded)** | none | 20, 13, 58, 6 |
| The notice also covers turning the identity round (∗20·59) | ·7 ·71 to EXACT; ·932 to EXACT-ANALOGUE | 22, 14, 55, 6 |
| And the identity need not be cited, having been shown before | also ·61 ·671 ·83 ·85 to EXACT; ·64 ·672 ·86 to EXACT-ANALOGUE | 26, 17, 48, 6 (·83 on the account of its line (3) below) |

Nothing of this has been adopted. ∗35·7, "used very frequently" (p. 280), is further evidence for the first extension.
∗21·57 is no matter of p. 257.

### Exchanges of quantifiers

One: **∗35·671,** from (∃y,z) to (∃z,y), by ∗11·23, which is cited. ∗35·672 has the like, from its model. No route is PARTIAL for an exchange.

### Readings on which a class depends

- **∗35·471: ∗22·33, ∗24·5 and ∗24·51 at the class ᗡʻP ∩ α,** which has a description in it and is none. So it was accepted for ∗33 and ∗34. If not, it is PARTIAL.
- **∗35·87: "∃̇!(α↑β)" is (∃x,y) . x(α↑β)y** by (∗25·03), so that ∗25·5 is not wanting. The like for "∃!β" at ·89.
- **∗35·83: ∗22·46 at DʻR and ᗡʻR** is counted as ∗20·57, as ∗22·59 was at ∗33·352. One could say that "DʻR ⊂ α" is (x) : x ∈ DʻR .⊃. x ∈ α by (∗22·01), and that ∗10·1 is enough. Then it would be EXACT. Codex would keep it PARTIAL, and it is.
- **∗35·83, line (3):** from "xRy .⊃ₓ,ᵧ. x ∈ α . y ∈ β" to what ∗33·35 and ·351 ask, each half is taken by itself, by ∗3·26 or ∗3·27 under (x,y) (T3-06). That is no parting of a product under the quantifier, which the standard does not allow uncited (§4.1), so that ∗11·391 is not wanting. If one takes the two halves together as ∗11·391, it is a second gap, and no reading of p. 257 frees the route.
- **∗35·881: "DʻR↑β" is (DʻR)↑β** by ∗35·05, the rule about brackets, which PM do not cite there.
- **∗35·892: ∃!α .∨. ∼∃!α** is ∗2·11, propositional, and tacit.

### What had to be emended

| Where | Printed | Read | Whose |
|---|---|---|---|
| ∗35·89, in the statement | = (β↑γ) | = (α↑γ) | PM's, 1912: not classed lower for it (§4.7) |
| ∗35·9, line (1) of the demonstration | Dʻ(α↑α) = α . Dʻ(α↑α) = α | Dʻ(α↑α) = α . ᗡʻ(α↑α) = α | ours |

∗35·85 ·86, which are cited in that line, and line (2) leave no doubt of the second. It is PARTIAL for other reasons.
**No dot over Λ is missing in ∗35.** The remark in the errata of Volume I about such dots does not come in.

## 4. Inherited classes

By what PM cite; in brackets with the references followed that PM announce they leave out, where that differs.

| | UNRESOLVED | PARTIAL | EXACT-ANALOGUE | none |
|---|---|---|---|---|
| EXACT, 20 | 12 | 2 (3) | 6 (5) | |
| EXACT-ANALOGUE, 13 | 3 | 3 (4) | 7 (6) | |
| PARTIAL, 58 | 38 | 20 | | |
| UNRESOLVED, 6 | | | | 6 |

- **EXACT and inherit UNRESOLVED:** ∗35·11 ·12 ·31 ·354 ·812 ·82 ·822 ·831 ·87 ·88 ·892 ·91. PARTIAL: ·13 ·471. EXACT-ANALOGUE: ·1 ·22 ·43 ·44 ·46 ·81.
- With omitted references ∗35·22 and ·23 inherit PARTIAL, for ∗21·43. The readings with ∗23 and ∗25 taken by their counterparts give the same classes as those without.
- **All of the 53 that inherit UNRESOLVED have it from ∗35·101 ·102 ·103,** and from nothing else. ∗33·103 is behind no route of ∗35.
- **If those three had the proof of ∗35·1,** with its class and its reference to ∗21·3, none would inherit UNRESOLVED: of the 20 EXACT here 10 would inherit PARTIAL and 10 EXACT-ANALOGUE (with omitted references 13 and 7), and none EXACT. The first edition gave 10, 9 and 1 (13, 6 and 1), since it changed the classes only and left out ∗21·3, which is behind ∗35·87. Codex found that.
- **An "as in" route is followed to its model only.** ∗35·14 ·17 ·23 ·431 ·432 ·441 ·442 ·461 ·462 use ∗35·101 or ·102, as the analogy asks, and that does not show in these figures.

The figures are worked out with `build_graph.py` of PR #240 (commit 92a10a1) over the audits of ∗14 and ∗20 to ∗35, and its check of them finds no difference.
**∗1 to ∗13 have no classes, and count for nothing.** 91 routes go back to some of them, up to 31 propositions (`UNAUDITED-DEPENDENCIES.csv`, by the reading with omitted references).

## 5. Derivability

| What is enough | Routes |
|---|---|
| ∗12·1 and ∗12·11 | all 97, for letters given by typed functions of any order, over predicative types and in a well-formed context with no end of letters of every type (`star35_red`, `star35_redC`, `star35_redE`) |
| comprehension by order, with no reducibility, the letters that need one having predicative functions | all 97, on these conditions: |
| … none on orders | 46: ·1 to ·21, ·31 to ·34, ·41 to ·442, ·46 to ·462, ·51 to ·53, ·76 to ·834, ·84, ·87, ·88 (`star35_order`) |
| … none on orders, all terms being of one type | 12: ·68 ·892 ·895 and ·9 to ·942 (`star35_orderC`) |
| … the middle variable of a product of no higher order than one of its neighbours | 5: ·22 ·23 ·26 ·354 ·89 (`star35_orderP`) |
| … y of no higher order than x | 5: ·61 ·62 ·641 ·643 ·85 (`star35_orderD`) |
| … x of no higher order than y | 5: ·64 ·642 ·644 ·65 ·86 (`star35_orderI`) |
| … all terms of one order | 23: ·35 ·351 ·352 ·451 to ·454, ·471 to ·474, ·48 ·481 ·63 ·66 ·671 ·672 ·7 ·75 ·83 ·881 ·882 ·891 (`star35_order_same`) |
| … x and y of one order | 1: ·71 (`star35_orderE`) |

- **α↿R, R↾β, α↿R↾β and α↑β exist whatever the orders,** also by comprehension by order: "x ∈ α" as a function of x and y is of no higher order than x (`cyl11_order`). That is one premiss, "Cyl11", and the four relations are got from it.
- **These conditions are sufficient. That they are necessary is not shown.** For the 23, "all of one order" is a convenience.
- **Those theorems bundle many propositions,** so that their conditions on letters are those of the group. What a single route needs is in `DERIVABILITY.csv`.
- **That a letter has a predicative function is a condition too** ("RdC"); `DERIVABILITY.csv` says which letters. A name of a predicative function has it.
- **∗35·76 has instances that are not derivable without ∗12·11,** by any comprehension here, with ∗12·1 if wanted (`star35_not_free`): V↿R↾V = R says that R has a predicative function. The instance is a function of two individuals, of order 2 or more, in a well-formed context with no end of letters, and reducibility is given for one argument at most. For the others it is not settled. It does not show that every premiss on that route is needed for every instance.
- **"Not derivable" means not derivable in general in the experimental calculi of `Research/M3`,** which are reconstructions. It is no theorem about PM's own system.
- ∗35·93 to ·942 are proved for any significant function φ of classes, and R and α range over what has a predicative function.

## 6. Open questions, for Jack

1. **The 16 endings under p. 272.** Codex has accepted them and the coordinator adopted them provisionally. The last word is Jack's.
2. **∗35·48 ·481:** may a description stand in the hypothesis under that notice? Codex thinks it safe. It would make them EXACT and EXACT-ANALOGUE.
3. **P. 257:** the first extension would free three routes here, and both ten (§3). Kept narrow, as the coordinator decided on Codex's advice.
4. **∗35·101 ·102 ·103** stay UNRESOLVED, by Codex's advice too. A rule for such rows of laws, each from the definition before it, would be a new one, would need its own evidence, and would reach back to earlier numbers.
5. **An independent reader for pp. 278–290.** Two Claudes have read them, on images of one copy. The second found no difference in statements, pages or references, and four slips in the records, now corrected. Codex read the transcription.

## 7. Not shown

- Whether strict comprehension gives any of ∗35.
- Whether the conditions on orders can be spared.
- Whether the propositions other than ·76 need ∗12·11.
- What PM say in the text only, on pp. 278–280, about series and one-one relations. "R⥏α" is ∗36.
- Everything carried forward from below: the calculi of `Research/M3` are experimental reconstructions of PM's, ∗14·3 and ∗33·103 are UNRESOLVED (no route of ∗35 goes back to either), and ∗1 to ∗13 are not classed.

## 8. Checks

198 theorems. Axioms: 2 none, 24 `propext` and `Quot.sound`, 172 `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.
The graph's checks of the audit (columns, inherited classes, sources, notices, steps) were run on these tables with ∗35 added to its lists, and pass. Its comparison of citations differs at the nine routes of §2 with "Similar proof" and no number, where the model has to be entered by hand, as for ∗34.

## 9. After Codex's review

Codex reviewed commit c3a4752 on 30 December 2026. No proposition, proof or class changed with it. I checked each point against the page and the proof, and agree with all of them.

| Point | What was done |
|---|---|
| ∗35·15 ·18: equals are put for one another in a product | ∗23·481 entered as wanting |
| ∗35·75: an equation is put into an inclusion | ∗23·54 entered |
| ∗35·92: the like, described but with no number | ∗23·55 entered |
| ∗35·9: from α↑α = Λ̇ to Dʻ(α↑α) = DʻΛ̇ | ∗30·37 or the like entered |
| ∗35·83, line (3) | the two halves have a row each in `TACIT-STEPS.csv`, and §3 says why ∗11·391 is not wanting |
| ∗35·05 was called unused | used at ·881; corrected in `Star35.lean`, `SPECIFICATION.md` and `STATEMENT-FIDELITY.csv` |
| `star35_redC`, `star35_orderC`: the second class had one name before the colon and another at ·895 | one name, α′, throughout; before, ·895 was stated there for a class of its own that Lean supplied |
| The figures if ·101 ·102 ·103 had the proof of ·1 | ∗21·3 is counted now (§4) |
| ·16 ·17: ∗22·33 falls away; ·48 ·481: intermediate lines not proved apart; ·89 ·94 ·941 ·942: uses of ∗24·5 and ∗10·252 in Lean only | said in the records |
| The 16 endings | verdicts entered, as Codex's opinion and the coordinator's provisional decision |

At the wish of the graph thread `ROUTE-CLASSES.csv` has one more column, for what is wanting and has no number (∗35·26 only), and `EXCHANGES.csv` says of each exchange which proposition makes it and on what authority.
The faults that Codex found in the graph's programs are for that thread. One of them let ∗35·48 pass the check of p. 272; the records here refused it.

Later on 30 December the wording about the state of the work was dated. The opening comments of the three Lean files changed with it, and no theorem.
