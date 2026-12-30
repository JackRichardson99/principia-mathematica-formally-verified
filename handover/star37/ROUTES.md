# ∗37, plural descriptive functions: results and routes

30 December 2026 · Claude (AI-assisted) · provisional. **Nothing here has been independently verified.** Codex reviewed commit 4304d724 on 30 December 2026; §9 has what it looked at, what it did not, and what was corrected.
Written on `claude/project-thread-z134r9` (PR #243, commit 3a49ed6), which has ∗36. The commits and PRs named below are those that the work was done with, and say nothing of where it has been merged since.
The project's coordinator started ∗37 on 30 December under the authority that Jack delegated. Jack has not approved ∗37 in their own words. ∗38 is not begun.

## 1. Results

- **∗37 is complete: 6 definitions and 132 propositions, all proved as printed.** Of the definitions, four define a form of expression and two, ·03 and ·371, only say how a sign is to be read. PM print lines at 50, references only at 65, and "Proof as in" or "Similar proof" at 17. None is without a reference.
- **Provisional local classes: 35 EXACT, 28 EXACT-ANALOGUE, 69 PARTIAL,** and none of the others.
- **Of the 35 EXACT, 24 inherit PARTIAL and 2 UNRESOLVED;** of the 28 EXACT-ANALOGUE, 24 and 1. Quote the classes only with that (§4).
- **Ten classes rest on two readings that Codex accepts,** case by case, and that the coordinator adopted provisionally; Jack has not in their own words. Two (·8 ·81) rest on the notice of p. 272, and eight (·702 ·703 ·706 ·707 ·708 ·709 ·712 ·713) on a sentence of p. 308. Without both there would be 34 EXACT, 19 EXACT-ANALOGUE and 79 PARTIAL (§3).
- **All 132 follow from ∗12·1 and ∗12·11. 66 of them were proved from comprehension by order too,** without reducibility, if all terms are of one type and the letters concerned have predicative functions. The other 66 were not examined for that (§5, with the numbers of both).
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
| `TACIT-STEPS.csv` | uncited quantifier steps that the standard allows: 108 in PM's argument, and 6 that only our Lean makes |
| `T4-STEPS.csv` | 30 references left out under a notice of PM: 24 by p. 221, 4 by p. 257, 2 by p. 272 |
| `P272-ENDINGS.csv` | the two endings for which p. 272 is used, and one where it is not |
| `P308-CITATIONS.csv` | the ten routes that need the sentence of p. 308, with the class without it |
| `EXCHANGES.csv` | exchanges of quantifiers: 9 cited, and one that is not (·171) |
| `UNAUDITED-DEPENDENCIES.csv` | for each route, the numbers behind it that have no class |
| `ROUTE-CLASSES.csv` | the second to fourth records in one table, for the dependency graph |
| `VERIFIED-DECLARATIONS.csv` | the 513 theorems with their axioms |

In `Research/M3`: `Star37Kit` and `Star37`, `Star37Prod`, `Star37Lim`, `Star37Sub` for R“β with terms; `Star37Kd`, `Star37De` to `Star37K` for the same with classes as terms; `Star37Premisses` for what they rest on.

## 2. How a route is followed

As for ∗36. Each proof begins from ∗37's own printed evidence, and each analogy is one that PM direct, with its model named in `LOCAL-FIDELITY.csv`.
Where PM print only "Similar proof", with no number (·201 ·211 ·221 ·301 ·311 ·401 ·502 ·52), the model is the nearest demonstration before it. That is our reading of the page.

**Terms of two kinds.** R“β is used with terms and, from ·24 on, also with classes for terms: R_∈“κ, R⃗“β, P“Q_∈ʻα. So the general propositions, such as ∗37·6, are proved once for both kinds (`Kd`, in `Star37Kd`), and no proposition is assumed for the second kind. It works for the types to which these proofs apply it, and is no general principle of typical ambiguity.

**Where Lean and the printed lines differ in form.** ∗37·61 and ·63 have one proof in Lean, `k37_63a`, and ·6 and ·65 have theirs by `k37_6` and `k37_65`. These use what PM cite, and have no theorem of its own for each printed line; where they generalize at another place than PM do, `TACIT-STEPS.csv` says so at ·6, ·61 and ·63.
**∗37·45 is proved twice.** `p37_45` follows PM, by ∗33·431 and ∗37·43. `k37_45`, for arguments that may be classes, is a direct proof by the witnesses. It serves only as the ∗37·45 that ·47 and ·73 quote, and is not PM's demonstration carried to a higher type.

## 3. Local classes

Standard: CC-126, version 2.3, with §§4.7 to 4.9 and 5.2 (PR #222, commit bc89047), themselves provisional.

| Class | Routes | |
|---|---|---|
| EXACT | 35 | lines ·106 ·13 ·15 ·17 ·18 ·2 ·21 ·22 ·26 ·264 ·29 ·33 ·35 ·353 ·501 ·6 ·601 ·61 ·62 ·63 ·64 ·65 ·8; references ·1 ·102 ·104 ·105 ·36 ·37 ·39 ·41 ·45 ·46 ·772 ·773 |
| EXACT-ANALOGUE | 28 | as in another ·181 ·201 ·211 ·221 ·451 ·502 ·81; lines ·24 ·47 ·5; references ·101 ·103 ·111 ·7 ·701 ·702 ·703 ·704 ·705 ·706 ·707 ·708 ·709 ·712 ·713 ·73 ·79 ·791 |
| PARTIAL | 69 | lines ·131 ·14 ·171 ·231 ·25 ·265 ·3 ·31 ·32 ·34 ·4 ·402 ·411 ·412 ·413 ·43 ·51 ·66 ·67 ·68 ·69 ·72 ·74 ·76; as in another ·301 ·311 ·401 ·431 ·441 ·52 ·721 ·75 ·761 ·771; references ·11 ·12 ·16 ·202 ·212 ·222 ·23 ·261 ·262 ·263 ·27 ·271 ·28 ·302 ·321 ·322 ·323 ·341 ·351 ·352 ·354 ·355 ·38 ·42 ·421 ·44 ·461 ·462 ·71 ·711 ·731 ·77 ·78 ·781 ·82 |

**Why 21 routes with lines or references of their own are only analogues:** they quote a number for terms that are classes, or for a relation of a class to a term, where it was proved for terms of the lowest type. PM announce on p. 206 that this is allowed, and we class it as an analogue.

### Why the 69 are PARTIAL

A route can stand in more than one row. `LOCAL-FIDELITY.csv` says where each is wanted.

| What is used and not cited | Where |
|---|---|
| ∗20·57, a property of classes asserted of a description, DʻR, ᗡʻR, CʻR, R_∈ʻβ and the like, with no identity cited in the form it wants | ·12 ·16 ·23 ·231 ·25 ·261 ·265 ·27 ·271 ·28 ·3 ·301 ·302 ·31 ·311 ·32 ·321 ·322 ·323 ·34 ·351 ·352 ·354 ·355 ·4 ·401 ·402 ·411 ·412 ·413 ·42 ·44 ·441 ·461 ·51 ·52 ·72 ·721 ·76 ·761 ·77 ·771 |
| ∗20·59, to turn such an identity round | ·12 ·23 ·28 ·3 ·301 ·31 ·311 ·34 ·351 ·352 ·354 ·355 ·411 ·412 ·43 ·431 ·72 ·721 ·76 ·761 ·78 ·781 |
| ∗20·22, to join equations of classes | ·27 ·271 ·302 ·32 ·321 ·322 ·413 ·42 ·72 ·721 |
| ∗21·57, the same for descriptions of relations, sgʻR, gsʻR, CnvʻR⃗ | ·3 ·301 ·302 ·31 ·311 ·341 ·38 ·462 ·71 ·711 |
| ∗22·51, the order in α ∩ β | ·265 ·27 ·271 ·42 ·421 ·461 ·66 |
| ∗20·15, from an equivalence to an equation of classes | ·23 ·3 ·301 ·67 ·68 |
| ∗12·1, the scope of a class that is put for a letter for terms | ·11 ·14 ·34 ·66 |
| ∗22·44, to join inclusions | ·202 ·212 ·51 ·52 |
| ∗30·37, to put equals within "Dʻ" | ·32 ·411 ·412 |
| ∗31·12, CnvʻP = P̆ | ·32 ·71 ·711 |
| ∗22·52, the brackets of ∩ | ·212 ·265 |
| ∗22·481, equals put within ∩ | ·261 ·413 |
| ∗20·21, to turn an equation of classes round | ·321 ·322 |
| ∗21·22, to join equations of relations | ·341 ·82 |
| ∗37·11, R_∈ʻβ = R“β | ·354 ·355 |
| ∗32·23, from "sg" to the arrow | ·38 ·462 |
| ∗24·51, from ∼∃! to "= Λ" | ·461 ·731 |
| ∗14·131, to turn an equation of descriptions round | ·67 ·69 |
| ∗14·142, from an equation of descriptions to an equivalence | ·67 ·68 |
| ∗20·33, from an equation of a class to membership | ·76 ·761 |
| ∗20·25, from α = β to γ = α .≡. γ = β | ·131 |
| ∗21·43, that relations are equal if they hold of the same terms | ·131 |
| ∗11·2, the order of (x) and (y) | ·171 |
| ∗22·49, the common part of two inclusions | ·212 |
| ∗22·55, equals put within an inclusion | ·212 |
| ∗22·7, the brackets of ∪ | ·222 |
| ∗22·73, equals put within ∪ | ·222 |
| ∗31·11, the converse, for terms | ·301 |
| ∗30·36, R = S gives Rʻz = Sʻz | ·302 |
| ∗37·131, P = Q gives P_∈ = Q_∈ | ·341 |
| ∗21·21, to turn an equation of relations round | ·411 |
| ∗37·13, P = Q gives P“β = Q“β | ·413 |
| ∗32·231, from "gs" to the arrow | ·462 |
| ∗34·27, equals put within a relative product | ·82 |
| equals put within R“ or R̆“: α = β gives R“α = R“β. PM have no proposition for it | ·261 ·262 ·263 ·265 ·27 ·271 ·32 ·421 |
| equals put within "ʻx" | ·462 |
| a change of scope of ∃! with a description of a class | ·74 ·75 |

PM do cite several of these at other places of ∗37: ∗14·131 at ·353 and ·68, ∗11·2 at ·61 and ·63, ∗32·23 at ·302, ∗37·11 at ·351. So their omission is no rule of theirs.

### The sentence of p. 308: accepted by Codex, provisional

Before ∗37·7: "It will be observed that the hypothesis E!! R⃗“β or E!! R⃖“β is always verified, in virtue of ∗32·12·121. Hence the following applications of ∗37·6 ff.:"

**The coordinator's provisional reading (standard §4.9):** this is PM's own citation of ∗32·12 and ∗32·121, for that hypothesis only, from ∗37·7 to ·791, at applications of ∗37·6 ff. It is no notice of omission. The step from E! at each term to the hypothesis E!! is accounted for by itself, as T3-01.

| Routes that do not print ∗32·12 or ·121 | With the sentence | Without it |
|---|---|---|
| ·702 ·703 ·706 ·707 ·708 ·709 ·712 ·713 | EXACT-ANALOGUE | PARTIAL |
| ·71 ·711 | PARTIAL | PARTIAL |

**Against it:** PM print the reference all the same at ·7 ·701 ·704 ·705 ·79 ·791, and at ·73 too, which applies ∗37·45 and not ∗37·6 ff. So one could say that at the other ten it is missing. That would leave 35 EXACT, 20 EXACT-ANALOGUE and 77 PARTIAL.

### The notice of p. 272: two uses, accepted by Codex, provisional

| Route | The ending | With the notice | Without it |
|---|---|---|---|
| ·8 | from "x{(α↑β) \| S}z .≡. x(α↑S̆“β)z" to the equation. PM print the line, and "⊃⊢. Prop" | EXACT | PARTIAL |
| ·81 | the same, from the model. PM print "Proof as in ∗37·8" and no line; the line is supplied by us | EXACT-ANALOGUE | PARTIAL |

There is no hypothesis, and no side is a description. The sides are written out by (∗35·04) and (∗37·01), since the check in the graph has no rule for "↑" beside "“". `T4-STEPS.csv` has PM's own lines too.
Without this notice alone there would be 34 EXACT, 27 EXACT-ANALOGUE and 71 PARTIAL.
At ·131 the last line is general already, and only ∗21·43 is wanting; the notice is not used, and the route would be PARTIAL with it too.

### The notice of p. 257: no class rests on it

Kept as narrow as the standard has it: ∗20·57 only, the identity cited at the place, and the class first. It is used at ·43 and ·431, twice each, where line (1) has the identities with the class first. Both stay PARTIAL, for ∗20·59, by which ∗37·401 and ∗35·65 are turned round into that line.

| Reading | Leave PARTIAL |
|---|---|
| **As the standard stands (recorded)** | none |
| The notice also covers turning the identity round | ·43 to EXACT; ·12 ·351 ·352 ·431 to EXACT-ANALOGUE |
| And the identity need not be cited, having been shown before | also ·16 ·231 ·25 ·28 ·323 ·4 ·401 ·402 ·44 ·441 ·77 ·771, each of which wants nothing else. I have not classed them for that case |

·78 and ·781 want ∗20·59 alone too, but to turn round what they state, and not for a use of ∗20·57; no reading of p. 257 is about that.
Nothing of this has been adopted.

### Exchanges of quantifiers

∗11·2 is cited at ·14 ·61 ·63, ∗11·23 at ·24 ·32 ·33 and ∗11·6 at ·264 ·64. **·171 uses ∗11·2 and does not cite it:** ∗10·23 gives the order (y, x), and the line has x, y. That alone makes it PARTIAL.

### Readings on which a class depends

- **∗37·231: "a Greek letter always stands for an expression of the form ẑ(φ!z)"** (p. 299). The printed lines are read by it. The route is PARTIAL for another reason.
- **∗37·355: the scope of Qʻz in "RʻSʻz = P“Qʻz"** is the whole equation, as PM's rule for descriptions has it, and so it is proved. If one took the scope to be the inside of P“, the hypothesis could hold where Qʻz does not exist, both sides being then Λ, and the conclusion would not follow. That last remark is an argument on paper and was not checked in Lean. Codex agrees with it, and gives a case: one z in γ; Sʻz exists, Rʻ(Sʻz) = Λ, Qʻz does not exist, P is empty. Then R“S“γ has Λ for a member and P“ʻQ“γ has none.
- **∗37·46, ∗37·772 ·773: ∗22·33 and ∗24·63 at a class that has a description in it and is none.** So it was accepted for ∗33 to ∗36.
- **∗37·41: ∗36·11 is discharged by the definition (∗36·01),** as at ∗36·13. PM cite it.
- **∗37·36 ·37 ·39: R² is R | R** by (∗34·02), a definition, which is not cited there (T2).
- **∗37·64 ·65** use E!! R“β for "y ∈ β .⊃ᵧ. E! Rʻy" and do not cite ∗37·104, which PM cite for it at ·61 ·63. The definition (∗37·05) makes the two one, so that this is T2 and no gap.
- **∗37·703 ·709** have β for the class that ·701 calls α.
- **∗37·72:** its last line has the sides the other way round than the proposition.

### Misprints in demonstrations

| Where | Printed | Read |
|---|---|---|
| ∗37·67 | γ for z, twice | z |
| ∗37·68, last line | R“z | R“γ |
| ∗37·354, statement | one dot after ⊢ | a colon |

No statement is changed, and no class depends on them. Neither list of PM's errata has an entry for them.

## 4. Inherited classes

By what PM cite; in brackets with the references followed that PM announce they leave out, where that differs.

| | UNRESOLVED | PARTIAL | RECONSTRUCTED | EXACT-ANALOGUE | EXACT | none |
|---|---|---|---|---|---|---|
| EXACT, 35 | 2 | 24 (27) | 1 (0) | 4 (2) | 3 | 1 |
| EXACT-ANALOGUE, 28 | 1 | 24 |  | 2 | 1 |  |
| PARTIAL, 69 | 7 | 60 |  | 2 |  |  |

- **EXACT and inherit UNRESOLVED:** ·41 ·8. **EXACT and inherit PARTIAL:** ·106 ·13 ·15 ·18 ·21 ·22 ·26 ·264 ·29 ·35 ·353 ·36 ·37 ·45 ·46 ·501 ·6 ·601 ·61 ·62 ·63 ·64 ·772 ·773.
- **EXACT and inherit nothing below EXACT-ANALOGUE:** ·102 ·105 ·33 ·39 ·1 ·17 ·2 ·104. With omitted references ·33 and ·39 fall to PARTIAL, for ∗20·43, and so does ·65, which has RECONSTRUCTED behind it by what is cited.
- **EXACT-ANALOGUE and inherit UNRESOLVED:** ·81.
- **All ten that inherit UNRESOLVED have it from ∗35·101 ·102 ·103,** where PM print nothing.
- The readings with ∗23 and ∗25 taken by their counterparts give the same classes.
- **An "as in" route is followed to its model only.**

| Inherited, by what PM cite | EXACT that inherit PARTIAL or UNRESOLVED | EXACT-ANALOGUE that do |
|---|---|---|
| as recorded | 26 of 35 | 25 of 28 |
| without the sentence of p. 308 | 26 of 35 | 17 of 20 |
| without the notice of p. 272 | 25 of 34 | 24 of 27 |
| without both | 25 of 34 | 16 of 19 |

The figures are worked out with `build_graph.py` of the branch `claude/graph-star37` (commit c312b1e) over the audits of ∗14 and ∗20 to ∗37.
**∗1 to ∗13 have no classes, and count for nothing** (`UNAUDITED-DEPENDENCIES.csv`).

## 5. Derivability

| What is enough | Routes |
|---|---|
| ∗12·1 and ∗12·11 | all 132, for letters given by typed functions of any order, over predicative types and in a well-formed context with no end of letters of every type (`star37_red1` to `star37_red4`, `star37_redK1` to `star37_redK4`, `star37_red106`) |
| comprehension by order, with no reducibility, all terms being of one type, the letters named in `DERIVABILITY.csv` having predicative functions | the 66 of `star37_order1` to `star37_order4` and `star37_order106`: ·1 ·105 ·106 ·13 ·15 ·16 ·17 ·171 ·18 ·181 ·2 ·201 ·202 ·21 ·211 ·212 ·22 ·221 ·222 ·25 ·26 ·261 ·262 ·263 ·264 ·265 ·27 ·271 ·28 ·29 ·3 ·301 ·302 ·32 ·321 ·322 ·323 ·33 ·36 ·38 ·39 ·4 ·401 ·402 ·41 ·411 ·412 ·413 ·42 ·421 ·43 ·431 ·44 ·441 ·45 ·451 ·46 ·461 ·462 ·501 ·502 ·51 ·52 ·8 ·81 ·82 |
| the same: **not examined** | the 66 of `star37_redK1` to `star37_redK4`: ·101 ·102 ·103 ·104 ·11 ·111 ·12 ·131 ·14 ·23 ·231 ·24 ·31 ·311 ·34 ·341 ·35 ·351 ·352 ·353 ·354 ·355 ·37 ·47 ·5 ·6 ·601 ·61 ·62 ·63 ·64 ·65 ·66 ·67 ·68 ·69 ·7 ·701 ·702 ·703 ·704 ·705 ·706 ·707 ·708 ·709 ·71 ·711 ·712 ·713 ·72 ·721 ·73 ·731 ·74 ·75 ·76 ·761 ·77 ·771 ·772 ·773 ·78 ·781 ·79 ·791 |

- **R“β exists by comprehension by order** if y is of no higher order than x and R has a predicative function (`img11_order`). ∗12·1 gives it whatever those orders are (`img11_red`).
- **At ∗37·106 R needs a predicative function too,** for ∗13·101 at its section (`star37_order106`). At ·105 ·171 ·181 ·4 no letter does.
- **The second 66 are not "those about classes".** Many, such as ·35 ·353 ·6 ·61 ·63, hold of ordinary terms as well; they were proved for both kinds at once, from ∗12·1 and ∗12·11. Nothing here shows that they need reducibility, or that they fail without it.
- **One type for all terms is a convenience,** to have one condition for the 66. What is needed for terms of different types was not worked out.
- **Not examined:** whether comprehension by order gives any of the second 66; and which propositions have instances that need ∗12·11.

## 6. Open questions, for Jack

1. **Whether to adopt what is provisional here:** the sentence of p. 308 as a citation (eight classes), and the two endings under p. 272. Codex accepts both.
2. **P. 257:** the first extension would free five routes here. Kept narrow; Codex sees no reason here to widen it.
3. **An independent reader for pp. 293–310.** Two Claudes have read them, on images of one copy. The second found no difference in statements, printed references or lines, and wrong page numbers at ·12 and ·352 and three slips in notes, now corrected; no class was touched. Codex had the transcription only.

## 7. Not shown

- Whether strict comprehension gives any of ∗37.
- That reducibility is needed for any proposition of ∗37.
- The case against the narrow scope at ·355, in Lean.
- What PM say in the summary only, on pp. 293–296, about the use of plural descriptive functions.
- Everything carried forward from below: the calculi of `Research/M3` are experimental reconstructions of PM's, and ∗1 to ∗13 are not classed.

## 8. Checks

513 theorems. Axioms: 45 none, 97 `propext` and `Quot.sound`, 371 `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.
**The dependency graph was built in full with ∗37 added,** as it was at commit 4304d724, before the corrections of §9, in a copy, from its programs on `claude/graph-star37` (commit c312b1e): the checks of columns, inherited classes, copies, sources, citations, steps, notices, axioms and running text find nothing at ∗37, after these entries that are for the graph's thread to make or to refuse:

- eight models for the "Similar proof" of §2;
- the ten citations of p. 308, which stand in running text before ∗37·7 and not at the number;
- a rule for "“" in the check of p. 272, by which "R“β" is written out by (∗37·01). Without it the check cannot confirm the two endings;
- the text on p. 305 before ∗37·6, which names ∗37·05 and ∗37·7 and is no part of the proof of ∗37·52.

By that copy 185 of the 322 routes that are EXACT through ∗37 inherit PARTIAL by what PM cite, and 214 with the references that PM announce they leave out. The figures of record are those of the graph's own branch.

## 9. After Codex's review

Codex reviewed commit 4304d724 on 30 December 2026, and advised to correct first and then to merge as provisional work. That is Codex's opinion. That the readings stand is the coordinator's provisional decision, under the authority Jack delegated, and not adopted by Jack in their own words. No statement and no class changed.

**What the review covers.** Codex compared all 132 statements, and looked one by one at the routes classed EXACT and EXACT-ANALOGUE. It did not read every line of the Lean proofs, and took the 69 PARTIAL routes by groups. It had the Gutenberg transcription and no images of the pages, so that it cannot say which faults are the transcription's alone. It ran no Lean and none of the checks, and saw neither the graph with ∗37 nor the results of CI. The corrections below have not been seen by it.

| Point | What was done |
|---|---|
| ∗37·111: the Lean proof took a name for R“β by ∗12·1 and made the witness, and did not use ∗37·11 and ∗14·21, which PM cite | proved anew: `k37_111` takes the equation of `k37_11` and gets the existence from it by ∗14·21 (`k14_21`). So the class stays EXACT-ANALOGUE, and inherits PARTIAL as before |
| ∗37·106: "no letter is concerned" | wrong: R needs a predicative function (§5). ·105 ·171 ·181 ·4, where the same is said, were compared with the Lean theorems and are right |
| ∗37·106: xRy in a step | yRx |
| ∗37·13: the last step | T3-02. T3-06 stands for the second and third lines, with their own endpoints |
| ∗37·65: the last step | T3-03, the case of x. T3-06 stands at line (1), where E! Rʻy lies below y ∈ β |
| ∗37·6 ·61 ·63: PM's steps and Lean's not kept apart | separate rows; the first line of ·6 is no step by itself. The endpoints at ·353 ·501 ·502 are made plain too |
| The two groups of 66 were called terms and classes | told by what was proved, with the numbers (§5) |
| The status of `Kd`, of the shared proofs and of `k37_45` | §2 |

**Accepted:** the class of every other route, the eight models for "Similar proof", the eight classes on p. 308 (·702 ·703 ·706 ·707 ·708 ·709 ·712 ·713), the endings of ·8 and ·81, and the scope at ·355.
