# ∗36, relations with limited fields: results and routes

30 December 2026 · Claude (AI-assisted) · provisional. **Nothing here has been independently verified,** and Codex has not seen it.
Base: `claude/project-thread-he0ylu` (PR #241, commit b6dc437), which has ∗35 as corrected after Codex's review; it is unchanged.
The project's coordinator started ∗36 on 30 December under the authority that Jack delegated, on the six conditions of Codex's review of ∗35 (§8). Jack has not approved ∗36 in his own words. ∗37 is not begun.

## 1. Results

- **∗36 is complete: 1 definition and 23 propositions, all proved as printed.** PM print lines at 4 and references only at 19. No proof is left to the reader, none is "as in" another, and none is without a reference.
- **Provisional local classes: 12 EXACT, 11 PARTIAL,** and none of the others.
- **Of the 12 EXACT, 10 inherit UNRESOLVED,** from ∗35·101 ·102 ·103, where PM print nothing. Quote the classes only with that (§4).
- **The notice of p. 291 is used here for the first time,** at 12 routes, of which 9 are EXACT. It is in force by the coordinator's provisional decision of 30 December, and Codex has yet to review it (§3).
- **No class rests on the notice of p. 272 or of p. 257.** Neither is used.
- **All 23 follow from ∗12·1 and ∗12·11, and all from comprehension by order on no condition on orders** (§5).
- **No new primitive** was needed.

| Question | File |
|---|---|
| Is this what the page says? | `STATEMENT-FIDELITY.csv` (also the inventory) |
| Does the proof go as PM say it goes? | `LOCAL-FIDELITY.csv` |
| Does it rest on routes that do not? | `INHERITED-FIDELITY.csv` |
| Does it follow, and from what? | `DERIVABILITY.csv` |

| Other files | |
|---|---|
| `SPECIFICATION.md` | pages, definition, scopes, types, premisses, readings that are ours |
| `CONCORDANCE.csv` | the lines of each proof beside the printed references, with what is added |
| `TACIT-STEPS.csv` | uncited quantifier steps that the standard allows, and steps of the Lean proof only |
| `T4-STEPS.csv` | the 14 places at which ∗36·11 is left out under the notice of p. 291 |
| `P272-ENDINGS.csv` | the two places where ∗21·43 is wanting; p. 272 is refused at both |
| `EXCHANGES.csv` | empty: no route exchanges quantifiers |
| `UNAUDITED-DEPENDENCIES.csv` | for each route, the numbers of ∗1 to ∗13 behind it, which have no class |
| `ROUTE-CLASSES.csv` | the second to fourth records in one table, for the dependency graph |
| `VERIFIED-DECLARATIONS.csv` | the 41 theorems with their axioms |

In `Research/M3`: `Star36.lean` (the propositions) and `Star36Premisses.lean` (what they rest on).

## 2. How a route is followed

As for ∗35. Each proof begins from ∗36's own printed evidence. Where PM quote ∗35 the Lean proof quotes the same proposition, with the letters put in that the statement asks for.
Where PM cite a chain of equations, as at ·203 ·27 ·28, the equation that is meant is taken from it; that is propositional.

## 3. Local classes

Standard: CC-126, version 2.3, with §§4.7 and 4.8 (PR #222, commit ff0a033), themselves provisional. §4.8 (3) is the coordinator's decision of 30 December 2026 on p. 291.

| Class | Routes | |
|---|---|---|
| EXACT | 12 | lines ·22; references ·13 ·2 ·203 ·23 ·24 ·241 ·27 ·28 ·29 ·34 ·35 |
| PARTIAL | 11 | lines ·25 ·3 ·4; references ·11 ·201 ·202 ·21 ·26 ·31 ·32 ·33 |

### Why the 11 are PARTIAL

| Route | What is used and not cited |
|---|---|
| ·11 | ∗21·2, that a relation is equal to itself |
| ·201 | ∗23·5, P ∩̇ P = P; ∗21·22; equals put within ⥏ |
| ·202 | ∗22·5, α ∩ α = α; ∗21·22; equals put within ⥏ |
| ·21 | ∗35·21, to have (P⥏α)⥏β as β↿{(P⥏α)↾β}; ∗22·51, for β ∩ α; ∗21·22; equals put within ↿ and ↾ |
| ·25 | ∗21·43, in the first line |
| ·26 | ∗33·161, ∗22·48 with ∗20·57, ∗22·55, ∗24·13: from CʻP ∩ α = Λ to the hypotheses of ∗35·473 ·474 |
| ·3 | ∗21·43, at the end |
| ·31 | ∗21·22; equals put within ⥏ |
| ·32 | ∗21·21 ·22; equals put within ⥏ |
| ·33 | ∗22·42, CʻP ⊂ CʻP; ∗20·57, to put CʻP for α in ∗36·25 |
| ·4 | ∗21·21 ·22; equals put within ↿ and ↾ |

**"Equals put within ⥏"** is that P = Q gives P⥏α = Q⥏α, and that α = β gives P⥏α = P⥏β. PM have no proposition for either, as they have none for ↿ and ↾ (∗35·26). The last column of `ROUTE-CLASSES.csv` has it. One could take ∗21·18 or ∗20·18 for the function "P⥏α = Q̂⥏α", with ∗21·2; PM cite neither, so no class would change.
PM do cite such steps at other places: ∗21·43 at ∗34·2 ·202 ·21, ∗20·2 at ∗22·2 ·3 ·31, ∗22·42 at ∗24·481.

### The notice of p. 291

After ∗36·13: "The following propositions are obtained from those of ∗35 by means of ∗36·11, which, as it is used in each case, is not referred to again." Two Claudes have checked the words on the image of the page.
**In force from ∗36·2, inside ∗36 only, for the reference to ∗36·11 and nothing else:** the coordinator's decision of 30 December 2026, provisional, not yet reviewed by Codex and not adopted by Jack in his own words.

| | Routes |
|---|---|
| used, and EXACT | ·2 ·203 ·23 ·24 ·241 ·27 ·28 ·29 ·34 |
| used, and PARTIAL for other reasons | ·21 ·26 ·4 |
| not wanted: the route has ∗36·13 ·2 ·22 ·25 ·27 ·3 cited, by which it comes in | ·201 ·202 ·22 ·25 ·3 ·31 ·32 ·33 ·35 |

| ∗36, 23 propositions | EXACT | PARTIAL |
|---|---|---|
| with the notice (recorded) | 12 | 11 |
| without it, if the missing reference is a gap | 3 (·13 ·22 ·35) | 20 |
| without it, if the definition (∗36·01) may stand for it, as T2 allows | 12 | 11 |

**So whether any class turns on the notice depends on how ∗36·11 is taken.** By (∗36·01) P⥏α and α↿P↾α are one formula (`dis36_01`), and to write one for the other needs no equation and no ∗21·18: the standard lets that pass uncited, as T2. By that reading the notice only confirms what is allowed already. I have recorded each omission under T4 as asked, since PM themselves speak of the reference as wanted.
**The notice does not cover anything else that PM leave out in these places,** such as the order or repetition in ·201 ·202 ·21.

### The notices of p. 272 and p. 257

- **P. 272 is refused at ·3.** Its second side has the description CʻP. And the last printed line is "(1) . ∗36·13": (1) is not yet x(P⥏α)y .≡. x{P⥏(α ∩ CʻP)}y.
- **At ·25 there is no ending of that kind.** ∗21·43 is wanted in the first line, from the equation P⥏α = P to the equivalence.
- If ∗21·43 were let go at both, both would be EXACT, and ∗36 would have 14 and 9. No one has proposed that.
- The routes with references only have no last line, so that p. 272 says nothing of them. ∗35·15 and the others that they quote end in equations already.
- **P. 257:** ∗20·57 is wanting at ·26 and ·33. No identity is cited there, and the notice is kept narrow, so that it is not used. By neither of the two extensions that stand open would a class of ∗36 change, since ·26 and ·33 have other gaps.

### Exchanges of quantifiers

None. ∗36·22 has one apparent variable, y, throughout.

### Readings on which a class depends

- **∗36·11: a definition cited for an assertion.** "[(∗36·01)]" gives leave to write P⥏α for α↿P↾α. That they are equal is then ∗21·2, which is not cited. Its omission made ∗24·101 PARTIAL, and I have followed that. If the citation of a definition is taken to carry the equation with it, ·11 is EXACT, ∗36 has 13 and 10, and ∗24·101 would have to be looked at again.
- **∗36·3: ∗22·33 at CʻP,** which has a description in it, is ∗20·3 at the class α ∩ CʻP. So it was accepted for ∗33 to ∗35. The route is PARTIAL either way.
- **∗36·34: "CnvʻP⥏α" is Cnvʻ(P⥏α).** The page has no brackets. The citation of ∗35·53 settles it. The rule about brackets of ∗35·05 is for ↑ and goes the other way.
- **∗36·22:** ∗36·13 is cited in the first line and is wanted again in the last, where only ∗10·35 and ∗34·1 are cited. A reference given once in a demonstration counts for all of it, as before.
- **∗36·35: (∗34·02),** the square, is not cited. An uncited definition is T2.
- **∗36·4: "Similarly"** is taken with ∗35·644 for ∗35·643. PM do not print that number, and it is recorded as ours (as at ∗34·36). It is PARTIAL as ∗35·643 is, so that nothing inherited changes.

### Emendations

None. Neither the errata of Volume I nor the "Additional errata" of 1912 have an entry for pp. 291–292, and **no dot over Λ is missing.**

## 4. Inherited classes

By what PM cite; in brackets with the references followed that PM announce they leave out, where that differs.

| | UNRESOLVED | PARTIAL | EXACT-ANALOGUE | none |
|---|---|---|---|---|
| EXACT, 12 | 10 | 0 (2) | 2 (0) | |
| PARTIAL, 11 | 10 | | | 1 (·11) |

- **EXACT and inherit UNRESOLVED:** ·13 ·2 ·203 ·22 ·23 ·27 ·28 ·29 ·34 ·35. **·24 and ·241** inherit EXACT-ANALOGUE by what is cited; with ∗36·11 followed they inherit PARTIAL, from ∗36·11 itself.
- UNRESOLVED comes from ∗35·101 ·102 ·103 at all but one, and from ∗35·473 ·474 at ·26. ∗33·103 is behind no route of ∗36.
- **If ∗35·101 ·102 ·103 had the proof of ∗35·1,** with its class and its ∗21·3, then of the 12 EXACT 10 would inherit PARTIAL and 2 EXACT-ANALOGUE (with omitted references all 12 PARTIAL).
- The readings with ∗23 and ∗25 taken by their counterparts give the same classes and sources.

The figures are worked out with `build_graph.py` of PR #242 (commit 22a8251) over the audits of ∗14 and ∗20 to ∗36, with ∗35 at b6dc437 and the standard at 86e61b6. Its checks of the columns, the inherited classes, the copies and the sources find no difference.
**That program does not know the notice of p. 291 yet.** It has to be entered in the list of notices of `inherited.py` before ∗36 is taken in, for ∗36·11 only and for sources of ∗36 from ·2 on.
**∗1 to ∗13 have no classes, and count for nothing** (`UNAUDITED-DEPENDENCIES.csv`, by the reading with omitted references).

## 5. Derivability

| What is enough | Routes |
|---|---|
| ∗12·1 and ∗12·11 | all 23, for letters given by typed functions of any order, over a predicative type and in a well-formed context with no end of letters of every type (`star36_red`) |
| comprehension by order, with no reducibility and no condition on orders, the letters that need one having predicative functions | all 23 (`star36_order`) |

- **No condition on orders is wanted because all terms are of one type.** α limits both arguments of P.
- **Which letters need a predicative function** is in `DERIVABILITY.csv`: none at ·11 ·13 ·2 ·203 ·21 ·23 ·24 ·241 ·29 ·34; α at ·202; P (and Q at ·22, R at ·4) at the others. The proofs as they stand do not go through without them. That the propositions need them is shown only where the next point says so.
- **∗36·25 ·28 ·33 have instances that are not derivable without ∗12·11.** P⥏V = P and P⥏CʻP = P each say that P has a predicative function, and so does ·25 with V for α. For ·28 that holds whatever the comprehension (`star36_28_not_free`), and for ·25 and ·33 in comprehension by order (`star36_not_free`), with ∗12·1 if wanted. The instance is a function of two individuals, of order 2 or more, in a well-formed context with no end of letters. For the others it is not settled.
- **"Not derivable" means not derivable in general in the experimental calculi of `Research/M3`,** which are reconstructions. It is no theorem about PM's own system.

## 6. Open questions, for Codex and Jack

1. **The notice of p. 291.** Is it rightly in force, and is ∗36·11 a reference that needs it, or T2 already? Nine EXACT classes are concerned if it is neither.
2. **∗36·11:** does the citation of a definition carry the equation, so that ∗21·2 is not wanting? ∗24·101 goes with it.
3. **∗36·21:** is ∗35·21 wanting, or is it covered by "∗35·33·34", which PM may have meant loosely? I have kept it as wanting; the route is PARTIAL without it too.
4. **∗35·101 ·102 ·103** again: 19 of the 23 inherit UNRESOLVED from them.
5. **An independent reader for pp. 291–292.** Two Claudes have read them, on images of one copy. The second found no difference in statements, pages, references or lines, and three slips of wording in the records, now corrected; no class was touched.

## 7. Not shown

- Whether strict comprehension gives any of ∗36.
- Whether the propositions other than ·25 ·28 ·33 need ∗12·11.
- What PM say in the summary only: that P⥏α is a descriptive function of α or of P, which is ∗38, and what it means for serial relations.
- Everything carried forward from below: the calculi of `Research/M3` are experimental reconstructions of PM's, and ∗1 to ∗13 are not classed.

## 8. Checks

41 theorems. Axioms: 3 `propext` and `Quot.sound`, 38 `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.
The graph's checks of the audit (columns, inherited classes, copies, sources, steps) were run on these tables with ∗36 added to its lists, and find nothing at ∗36. Its comparison of citations, with the index of the transcription extended to ∗36, finds no difference at any of the 23. Its check of notices was not run, since it lacks p. 291 (§4).
