# ∗30, descriptive functions: results and routes

29 December 2026, third edition · Claude (AI-assisted) · provisional. Codex has reviewed the first edition (commit fc10eb3); what that changed is in §9, and what its second look changed in §10.
**Nothing here has been independently verified.**

**Status, 30 December 2026.** Codex read the records and the Lean text, and did not open the page images or run Lean. What this page says of branches, drafts and pull requests holds for the day it was written. Whether it has been merged is seen in the repository's history, and being merged settles no class and adopts no provisional decision.

Written as PR #229 on `claude/project-thread-sygs6p` (PR #224, commit 87b637d), which has ∗25; it is unchanged.
The project's coordinator started ∗30 on 29 December under the authority that Jack delegated, on Codex's six conditions. Jack has not approved ∗30 in Jack's own words.

## 1. Results

- **∗30 is complete: 2 definitions and 31 propositions, all proved as printed, in printed order.** No misprint was found in a statement.
- **PM print a demonstration or references for every one.** Provisional local classes: **25 EXACT, 6 PARTIAL.** Of the 25, 2 are compared on printed lines (∗30·341 ·5) and 23 on references alone.
- **The 6 PARTIAL are ∗30·22 ·37 ·41 ·501 ·51 ·52.** Each needs a step that the print does not give (§3).
- **Of the 25, 15 inherit PARTIAL**, by the printed citations and equally with the omitted references. Quote "EXACT" for these only with "inherits PARTIAL" (§4).
- **No proposition was found to need ∗12·11.** 18 follow from strict comprehension alone. The other 13 also ask for ∗13·101 at some function, which ∗12·1 always gives (§5).
- **No new primitive** was needed.

The four questions are kept in four records, because a good answer to one says nothing about the others:

| Question | File |
|---|---|
| Is this what the page says? | `STATEMENT-FIDELITY.csv` (also the inventory) |
| Does the proof go as PM say it goes? | `LOCAL-FIDELITY.csv` |
| Does it rest on routes that do not? | `INHERITED-FIDELITY.csv` |
| Does it follow, and from what? | `DERIVABILITY.csv` |

| Other files | |
|---|---|
| `SPECIFICATION.md` | pages, definitions, scopes, types, premisses, readings that are ours |
| `CONCORDANCE.csv` | the steps of each proof beside the printed references |
| `TACIT-STEPS.csv` | the uncited quantifier steps: 15 rows for steps of PM that the standard allows, in eight routes, and 2 rows (∗30·41, line (3)) for steps of our proof only, marked "ours" |
| `UNAUDITED-DEPENDENCIES.csv` | for each route, the numbers of ∗1 to ∗13 behind it, which have no class |
| `T4-STEPS.csv` | empty: no reference is left out under a notice of PM |
| `ROUTE-CLASSES.csv` | the second to fourth records in one table, for the dependency graph, and the citations as printed and those not used. The orders on which a proposition depends, and the Lean names with premisses put in, are in `DERIVABILITY.csv` only |
| `VERIFIED-DECLARATIONS.csv` | the 129 theorems with their axioms |

In `Research/M3`: `Star30.lean` (98 theorems: the propositions, and the steps they need) and `Star30Premisses.lean` (31).

## 2. How a route is followed

Each proof begins from ∗30's own printed demonstration. Nothing is taken over from ∗22 to ∗25 by analogy, and PM direct none here, so neither EXACT-ANALOGUE nor T5 is used.
Most of ∗30 is ∗14 with xRy for φx: 17 of the 31 are one application of a proposition of ∗14.

## 3. Local classes

Standard: CC-126, version 2.3.

| Class | Routes | |
|---|---|---|
| EXACT | 25 | on lines ∗30·341 ·5; on references the other 23 |
| PARTIAL | 6 | ∗30·37 ·41 ·501 (lines), ·22 ·51 ·52 (references) |

**∗30·22 and ∗30·37.** Both cite ∗14·28, E!(ιx)(φx) .≡. (ιx)(φx) = (ιx)(φx), where the description stands twice. There are two readings of it, and they are different formulas. Write I(b) for "φx .≡ₓ. x = b".
- *One elimination.* PM's demonstration on p. 193 has one b for both: (∃b) . I(b) .≡. (∃b) . I(b) . b = b. That is `route_28`, which is EXACT.
- *Two eliminations.* Our ∗30 eliminates each occurrence: (∃b) . I(b) .≡: (∃b) : I(b) : (∃c) . I(c) . b = c. That is `two_28`.

The second is true and proved, but by a further step: the second description is brought in by **∗10·24**, which is not cited. T3-05 allows some uses of ∗10·24. Here it carries a passage from one scope to two, and §4.1 of the standard excludes a change of the scope of a description. We looked for a way to join the two readings by what is cited, and found none:
- ∗30·37 needs two eliminations. Its line (2) takes "Rʻy = Rʻw" as a function of w, and at w = y that has a description for each side.
- To read ∗30·22 with one elimination would make "Rʻy = (ιx)(xRy)" something other than what ∗30·37 and ∗30·341 mean by "=" between two descriptions.

**∗30·41.** Two things are wanting.
- *Line (2)* says that (y) . Rʻy = Sʻy gives x = Rʻy .≡. x = Sʻy, by "∗14·13·142". ∗14·142 gives ⊃. The converse needs Sʻy = Rʻy, and that is **∗14·131**, not cited. Then "[(1).∗30·4]" turns x = Sʻy into xSy. For that ∗30·4 needs E! Sʻy, and line (1) gives only E! Rʻy. It comes by ∗14·21 once ∗14·131 has turned the equation.
- *Line (3)* cites "∗10·11·27·35", and takes R = S into (y). There are three ways to do it, and they should not be confused:
  1. by ∗10·33, which is the direct way, and is not cited;
  2. by the printed **∗10·35**, which is about (∃y): from the denial, with the duality of ∗10·01. Codex worked this out in its review, and it is now proved (`by_10_35`, `line3_by_35`);
  3. as our `p30_41` does it: ∗30·36 at y, by ∗10·1, and generalized under the joint hypothesis, by ∗10·11·21. These are **steps of our proof and not tacit steps of PM**, who cite other rules here.

  So ∗10·35 is **not** to be called a misprint, as the first edition did. The second way shows that the reference can be used. It does not show that PM meant that. Our proof does not use it, and the table says so.
- *PM's middle line*, (x,y) : x = Rʻy .≡. x = Sʻy, is inside one step of ours and is not set out by itself.
- "∗14·13·142" may be meant for "∗14·131·142". That is **our conjecture**: PM's lists of errata do not have it. The printed reference is kept, and the class does not rest on the conjecture.

**∗30·501.** The first line has "bP(Qʻz) : xP(Qʻz) .⊃ₓ. x = b", where "Qʻz" stands twice, each time with the smallest scope. The second line comes "[∗14·205]" from a single Qʻz whose scope is the whole. That the two agree is true, but it is a **change of the scope of a description**, which the standard does not count as tacit, and it is not cited.
Our proof (`scope_501`) goes by **∗14·242** at xPc, which is not cited, and then under (x) and (∃c). If one gave Qʻz the larger scope in the first line already, the gap would only move into the step before it.

**∗30·51** [∗30·501.∗13·195]. ∗30·501 gives (∃b',c) . c = Qʻz . b' = Pʻc . b = b'. For ∗13·195, "b = b'" must come out of (∃c), by **∗10·35** (or ∗11·55), and be turned round, by **∗13·16**. Uncited ∗13·16 and ∗11·55 are substantive by the decision of 26 December.

**∗30·52** [∗30·51.∗14·204]. ∗14·204 has "PʻQʻz = b", and ∗30·51 has "b = PʻQʻz". **∗14·13** is not cited.

Tacit steps are used in eight routes: T3-02 and T3-03 (∗30·35 ·36 ·41, and T3-03 at ·4), T3-04 and T3-08 (∗30·5), T3-09 (∗30·501 ·51 ·52). No two quantifiers are exchanged anywhere. `TACIT-STEPS.csv` gives the expressions before and after each. The steps by which we establish ∗13·101 for a function (`fnEq_subs`, `xPQ_subs`, `fn51_subs`) are not in it, since they belong to a premiss and not to the route.

**Discharged by definition** (standard §5). In several routes a printed citation has nothing left to do, because both sides are one formula. Lean checks it by "rfl": ∗4·2 at ·1 and ·2; ∗30·1 and ∗14·1 at ·11; ∗14·11 at ·2; ∗30·2 at ·5; ∗14·1 at ·501 (`dis30_1`, `dis30_2`, `dis30_5`). The definition ∗30·01 is so recorded where it is cited. As in the tables of ∗14, such a citation stands in "discharged_by_definition" and not in "printed_citations"; "citations_as_printed" has the bracket whole. The inherited classes follow both.

**Notices of omission.** P. 221 lets go only ∗22·33 ·34 ·35 and ∗20·43. No route of ∗30 omits any of them. ∗21·43 is not in that notice; ∗30 uses it at ·35 ·36 ·41 and cites it each time. The notices on pp. 257 and 272 are later than ∗30 and are not applied.

## 4. Inherited classes

| Of the 25 EXACT | Routes | |
|---|---|---|
| inherit PARTIAL | **15** | ∗30·12 ·13 ·14 ·141 ·142 ·16 ·17 ·3 ·31 ·33 ·341 ·35 ·36 ·4 ·42 |
| inherit RECONSTRUCTED | 1 | ∗30·21, from ∗14·203 |
| inherit EXACT | 8 | ∗30·11 ·15 ·18 ·19 ·2 ·32 ·34 ·5 |
| have nothing with a class behind them | 1 | ∗30·1 |

Of the six PARTIAL routes, ∗30·41 ·501 ·51 ·52 inherit PARTIAL as well, and ∗30·22 ·37 inherit EXACT. No later proposition of ∗30 cites ·22 or ·37, so their change of class alters nothing behind the others. The sources are ∗14·202 (most), ∗14·111 (·16 ·17), ∗14·32 (·13), ∗14·241 (·4 ·41 ·42), ∗14·142 (·41 ·42), ∗20·14 ∗21·13 ∗21·14 through ∗21·43 (·35 ·36 ·41 ·42), and within ∗30 ·41 ·501 ·51.

**Four readings, one result.** The table gives the class and the sources by (1) the printed citations, (2) these and what PM announce they omit, (3) the substituted citations for ∗23 and ∗25, and (4) both. For ∗30 all four agree in class and in sources, because no route of ∗30 goes back to ∗23 or ∗25 and none omits a reference.
They were computed with `build_graph.py` of PR #220 (commit 1e34e7f) over the audits of ∗14 and ∗20 to ∗25, and its own check finds no difference from these tables. The graph took ∗30 in with PR #230.

**∗1 to ∗13 have no classes, and count for nothing.** Every one of the 31 routes goes back to some of them. `UNAUDITED-DEPENDENCIES.csv` names them route by route: those that the route itself cites, and those cited only by the classed routes behind it. They run from 1 (∗30·1 ·11 ·2) to 30 (∗30·41 ·42), and are the same by all four readings. What these numbers cite in their turn is not followed, and the definitions stand apart. The eight routes above are therefore not cleared; only nothing worse than EXACT *from ∗14 on* is known behind them.

## 5. Derivability

| What is enough | Routes | |
|---|---|---|
| the calculus alone | 12 | ∗30·1 ·11 ·15 ·16 ·17 ·18 ·2 ·22 ·32 ·34 ·4 ·5 |
| strict comprehension | 6 | ∗30·3 ·341 ·35 ·36 ·41 ·42 |
| that, and ∗13·101 at the arbitrary function χ or ψ | 7 | ∗30·12 ·13 ·14 ·141 ·142 ·19 ·33, as their models in ∗14 |
| strict comprehension if y is of no higher order than x | 2 | ∗30·21 ·31 |
| strict comprehension if x is of no higher order than y | 1 | ∗30·37 |
| strict comprehension if b and c are of the same order | 3 | ∗30·501 ·51 ·52 |

- **∗12·1 gives the last 13 in every case**, by ∗13·101 at expressions (`subs2_red`, and `expressions_subs` for χ and ψ).
- **∗21·43 brings ∗12·11 at R and S into the printed routes of ∗30·35 ·36 ·41 ·42.** Proofs of our own do without (`f30_35`, `f30_36`, `f30_41`, `f30_42`). In ·41 it is E! Rʻy that makes this possible: in our reading, "x is an R of y" for a letter R already says that R has a predicative equivalent (`Read.mem`), so one member is enough. That is about membership as this project interprets it, and not about any function of two variables.
- **∗30·4 needs less than its route**: neither ∗13·16 nor ∗13·101 (`f30_4`).
- "x" and "y" here are the types of the arguments of R. For two individuals every condition on orders is met.

**Two remarks of PM, confirmed in the calculus.** They say that "we do not necessarily have Rʻy = (ιx)(xRy)" (p. 249): for Λ̇ the denial is derivable (`null_undescribed`). They say that in ∗30·37 the hypothesis E! is essential (p. 247): without it, it is refutable for Λ̇ (`need_E_37`).

**Two unnumbered propositions of p. 247**, E! Rʻy . y = Sʻw .⊃. Rʻy = RʻSʻw and E! RʻTʻv . Tʻv = Sʻw .⊃. RʻTʻv = RʻSʻw, are proved too (`p247_1`, `p247_2`). PM argue for them in the text from ∗30·37, ∗30·18 and ∗14·21; our proofs go another way. They have no class and are in none of the counts.

## 6. Open questions, for Jack and Codex

1. **The class of ∗30·501** turns on whether a change of the scope of a description inside a demonstration is substantive. By the standard as it is, it is.
2. **∗30·22 and ·37**: is there evidence in PM for passing from one elimination of a repeated description to two? It would have to meet the standard, and would restore EXACT.
3. **A second reader for pp. 245–250.** I read them once, on one copy. Codex has compared the statements with the transcription, and not with the page images.
4. *Closed.* On 29 December this page asked whether the work may go on beyond ∗30. ∗31 was taken up afterwards, in PR #232.

## 7. Not shown

- Whether the six propositions with a condition on orders fail from strict comprehension alone when the condition is not met. They are open, like ∗25·37.
- What the propositions need when comprehension is dropped as well.
- Everything carried forward from below: the calculi of `Research/M3` are experimental reconstructions of PM's, ∗14·3 is UNRESOLVED (no route of ∗30 goes back to it), and ∗1 to ∗13 are not classed.

## 8. Checks

129 theorems. Axioms: 23 none, 13 `propext` and `Quot.sound`, 93 `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.

## 9. What the review of 29 December changed

Codex reviewed commit fc10eb3 and found no reason to reject any of the 31 propositions. It read the source and the records, and did not run Lean. Each of its findings on ∗30 was checked again here, and all of them held. The changes of class are the coordinator's provisional decisions under the authority Jack delegated, with Codex's concurrence. Jack has not decided them.

| Finding | Done |
|---|---|
| ∗30·22 and ·37 use a form of ∗14·28 that PM do not prove | PARTIAL, from EXACT |
| ∗10·35 at ∗30·41 is not an established misprint | record corrected. Codex's argument for it is now proved in Lean, which goes beyond the review |
| ∗14·242 at ∗30·501 was not named | named in "uncited" |
| tacit steps at ·41 ·501 ·51 incomplete or without their expressions | 17 rows for 14 (but see §10); ∗10·33 no longer named at ·41, since our proof does not use it |
| nothing recorded as discharged by definition | seven routes have it |
| the numbers without a class were not named | `UNAUDITED-DEPENDENCIES.csv` |
| "It adds nothing", of the combined table | corrected, with two columns added |
| comments on `subs_x_strict` and `subs_y_strict` | made clearer |

No statement, no derivability result, and no inherited class or source has changed. The first edition stays in the history at fc10eb3.

## 10. What the second look changed (30 December)

Codex reviewed commit 1d09ece, kept 25 EXACT and 6 PARTIAL, and found `line3_by_35` to be the argument that it had given. Three points about the records remained. Each was checked here and holds.

| Finding | Done |
|---|---|
| two rows of `TACIT-STEPS.csv` for ∗30·41, line (3), gave steps of our proof as PM's | marked "ours". The graph then has them as in Lean only |
| PM's middle line in ∗30·41 has (x,y), and we had written y first | corrected. The image of p. 250 (Michigan copy) has "(x, y)" |
| "class_before" was empty at ∗30·22 and ·37 | EXACT, at fc10eb3 |

No class, no inherited class and no Lean file has changed.

Later on 30 December the named references Comm (∗30·341), Imp (∗30·36) and Ass (∗30·37) were added to "citations_as_printed" and "printed_citations", where they were wanting, and the wording about the state of the work was dated. Comments of the two Lean files changed with it, and no theorem.
