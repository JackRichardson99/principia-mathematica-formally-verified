# ∗33, domains, converse domains and fields: results and routes

30 December 2026 · Claude (AI-assisted) · provisional. **Nothing here has been independently verified,** and Codex has not reviewed it yet.
Base: `claude/project-thread-3h1w87` (PR #234, commit 47b0ca8), which has ∗32; it is unchanged.
The project's coordinator started ∗33 on 30 December under the authority that Jack delegated, on the six conditions of Codex's review of ∗32 (§9). Jack has not approved ∗33 in his own words. Nothing beyond ∗33 is begun.

## 1. Results

- **∗33 is complete: 4 definitions and 69 propositions, all proved, in printed order.** 66 are proved as printed. At ∗33·28 ·29 ·32 a dot is missing over V or Λ, and the types leave one reading only.
- **Provisional local classes: 7 EXACT, 7 EXACT-ANALOGUE, 6 RECONSTRUCTED, 49 PARTIAL.** PM print lines at 28 propositions, send the reader to a similar proof at 13, give references only at 15, and print nothing at 13.
- **All 7 EXACT inherit PARTIAL**, and so do all 7 EXACT-ANALOGUE and all 6 RECONSTRUCTED. Quote the classes only with that (§4).
- **Most of the 49 are PARTIAL for one reason, which is a ruling and not a fault in PM:** a property of classes is asserted of DʻR, ᗡʻR or CʻR, and no identity of the description with a class is cited there. If the notice of p. 257 were read as widely as it can be, 20 routes would leave PARTIAL (§3).
- **19 propositions have instances that are not derivable without ∗12·11.** All follow from ∗12·1 and ∗12·11, and 64 from comprehension by order under conditions (§5).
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
| `T4-STEPS.csv` | references left out under a notice of PM: ∗20·57 (p. 257), and ∗20·43 and ∗22·34 (p. 221), each with its evidence |
| `EXCHANGES.csv` | the one exchange that an analogy of PM forces (∗33·351) |
| `UNAUDITED-DEPENDENCIES.csv` | for each route, the numbers of ∗1 to ∗13 behind it, which have no class |
| `ROUTE-CLASSES.csv` | the second to fourth records in one table, for the dependency graph |
| `VERIFIED-DECLARATIONS.csv` | the 257 theorems with their axioms |

In `Research/M3`: `Star33Kit.lean` (what PM quote at a description that is a class, and relations of terms to relations), `Star33.lean` (the propositions) and `Star33Premisses.lean` (what they rest on).

## 2. How a route is followed

Each proof begins from ∗33's own printed evidence. Analogies are only those that PM direct:
"Similar proof" and "Proof as in"; the notice of p. 206, that propositions of ∗14 and ∗20 are quoted for classes and relations by the number of the original; and, for ∗33, a note on p. 262:

> The proofs of propositions concerning ᗡ and C are usually similar to those for D, and are therefore often omitted.

**12 of the 13 propositions with nothing printed fall under that note** (·101 ·102 ·111 ·112 ·121 ·122 ·131 ·132 ·151 ·152 ·61 ·62). They are compared "as in" the proposition on D. "Usually" does not say which are the exceptions, so the note directs an analogy and does not vouch for it.
**∗33·103 is the thirteenth.** It is about F, which the note does not name. I took ∗21·3 with (∗33·04), as at ∗33·1.

D, ᗡ and C are treated by one proof for any function of two terms (`Mk`). That is our economy and not PM's.
The Lean proofs keep the quantifier where PM work with a free x and generalize at the end. Where a step of the Lean proof is not PM's, `TACIT-STEPS.csv` has "ours", and `CONCORDANCE.csv` "in Lean".

## 3. Local classes

Standard: CC-126, version 2.3, with §§4.7 and 4.8 (PR #222, commit 6e547d7), themselves provisional.

| Class | Routes | |
|---|---|---|
| EXACT | 7 | on lines ∗33·14 ·15 ·24 ·3 ·35; on references ·17 ·51 |
| EXACT-ANALOGUE | 7 | lines ·431; references ·12; "as in" ·121 ·122 ·151 ·31 ·351 |
| RECONSTRUCTED | 6 | lines ·25 ·263; "as in" ·152 ·251 ·252 ·264 |
| PARTIAL | 49 | lines ·16 ·18 ·181 ·2 ·22 ·26 ·27 ·28 ·32 ·34 ·352 ·4 ·42 ·43 ·432 ·44 ·45 ·47 ·5 ·6; references ·1 ·11 ·123 ·124 ·125 ·13 ·161 ·241 ·262 ·265 ·272 ·29; "as in" ·101 ·102 ·103 ·111 ·112 ·131 ·132 ·182 ·21 ·261 ·271 ·33 ·41 ·46 ·48 ·61 ·62 |

### The notice of p. 257

"The use of ∗20·57 will in general be tacit." It is in force from ∗32·14, for ∗20·57 and nothing else. As the standard has it (§4.8), the identity of the description with a class must be proved *and cited where it is used*, and must stand with the class first; to turn it round is ∗20·59, which the notice does not name.

**∗33·11, DʻR = x̂{(∃y) . xRy}, has the description first,** as ∗32·13 has. So the question of ∗32 is here again, and a second one with it.

| Reading | Leave PARTIAL | Result |
|---|---|---|
| **As the standard stands (recorded)** | none | 7 EXACT, 7 EXACT-ANALOGUE, 6 RECONSTRUCTED, 49 PARTIAL |
| The notice also covers turning the identity round (∗20·59) | ·13 to EXACT; ·131 ·132 to EXACT-ANALOGUE | 8, 9, 6, 46 |
| And the identity need not be cited, having been "shown" before, at ∗33·11 ·111 ·112 or ∗32·13 ·131 | also ·16 ·161 ·18 ·2 ·241 ·26 ·265 ·27 ·352 ·4 ·432 to EXACT; ·182 ·21 ·261 ·41 to EXACT-ANALOGUE; ·28 ·29 to RECONSTRUCTED, for the dots | 19, 13, 8, 29 |

- **Nothing of this has been adopted.** Both were put aside, provisionally, after Codex's review of ∗32. The second rests on a rule of this project and not on PM's words: they speak of an expression that "is shown to be identical with a class", which can mean shown earlier.
- **What ∗33 adds to the evidence.** At ∗33·13 PM cite ∗20·57 by number, *after* the notice, and with ∗33·11 as it stands, with the description first. That speaks for the reading that they did not feel the turning as a step. It also shows that they did not always leave ∗20·57 out.
 And where a class property is asserted of DʻR, ᗡʻR or CʻR they never cite ∗33·11 or its like, though they do cite ∗33·13. A reader who takes "will in general be tacit" as it stands would not miss it.
- **Four uses fall under the notice as it is, and none frees its route:** at ∗33·42 the classes of ∗33·4 ·41 are put for DʻR and ᗡʻR, and at ∗33·28 V for DʻV̇ and ᗡʻV̇. In each the identity is cited or is a line of the proof, with the description first (`T4-STEPS.csv`). Both routes have other gaps as well.
- The notice is not used for D, ᗡ, C, F or R̆, which are relations.

### Where a class property is asserted of a description

I took these as uses of ∗20·57: ∗20·33, ∗20·43, ∗24·14 and ∗24·51 at a description, and the theorems of ∗22 and ∗24 with a description for a letter (∗22·49 ·56 ·58 ·59 ·62 ·72, ∗24·56).

**I did not take ∗22·33 and ∗22·34 so,** and this is a reading of ours. "DʻR ∪ DʻS" is, by ∗22·03, ẑ(z ∈ DʻR .∨. z ∈ DʻS), each description with the smallest scope. "x ∈ DʻR ∪ DʻS .≡: x ∈ DʻR .∨. x ∈ DʻS" is then ∗20·3 for that class, which is how PM prove ∗22·34, and asks for no property of DʻR. The Lean proofs do just that (`Is.cup34`, `Is.cap33`).
If it is not accepted, ∗33·25 ·251 ·252 ·152 go from RECONSTRUCTED to PARTIAL, and nothing else changes.
In the same way "DʻR ⊂ DʻS" is x ∈ DʻR .⊃ₓ. x ∈ DʻS, by ∗22·01.

### The other grounds

**A change of scope.** ∗33·1 ·101 ·102 ·103: ∗21·3 gives the whole for the scope of R, as at ∗32·2. ∗33·11 ·111 ·112: x̂{(∃y) . xRy} for the letter of ∗30·3, as at ∗32·11. ∗33·123 ·124 ·125: α for the letter of ∗30·4. ∗33·6 ·61 ·62: α and R for the letters of ∗32·181.

**Commutative laws and the like, uncited, which the standard does not let go** (§4.5 (2)):
- *∗22·57* at ∗33·181 ·22 ·262 ·271 ·42, and *∗22·7* at ·262. PM print one order where the references give the other.
- *∗22·56* at ∗33·272.
- *∗22·44* at ∗33·34.
- *∗24·51* at ∗33·32 ·33 ·47 ·48: from ∼∃! α to α = Λ.
- *∗20·15 and ∗20·25* at ∗33·5, as at ∗32·24.
- *∗31·11* at ∗33·46, which its model ∗33·45 has no need of.

At ·262 ·271 ·272 ·34 ·42 the Lean proof takes the exchange in the propositional calculus, under the quantifier, and calls none of these by name.

**∗30·18 at ∗33·43 ·44.** ∗33·14 is taken at Rʻy for x. On p. 247 PM say what ∗30·18 is for, and give no leave to omit it.

**∗13·16 at ∗33·45 ·46.** ∗13·195 begins "(∃y) . y = x", and the line before it has "b = c" with c bound (standard §4.4).

### What had to be emended

| Where | Printed | Read | Whose |
|---|---|---|---|
| ∗33·16, 3rd line | ∗20·34 | ∗22·34 | PM's, 1912: not classed lower for it (§4.7) |
| ∗33·26, 2nd line | ∗21·34 | ∗23·34 | PM's, 1912 |
| ∗33·125 | ∗32·123 | ∗33·122; there is no ∗32·123 | ours |
| ∗33·25, 2nd line | ∗21·33 | ∗23·33 | ours |
| ∗33·25, 5th line | ∗21·33 | ∗22·33 | ours |
| ∗33·263, last line | ∗23·1 | ∗22·1 | ours |
| ∗33·28 ·29 ·32, in the statement | V, Λ | V̇, Λ̇ | ours |

**∗33·25 has another reading.** ∗21·33 can give the second line, with (∗23·02) and an uncited ∗21·2, which is how ∗31·14 was classed. The fifth line is about classes, and ∗21·33 cannot give it; but p. 221 lets ∗22·33 go, so that the printed number would be idle. That reading needs no emendation and is PARTIAL.
I preferred the emendation because PM made the same slip at ∗33·26, on the next page, and corrected it there. ∗33·251 ·252 go with ·25.

**∗33·152 is a proof of ours in part.** The note of p. 262 directs to ∗33·15, but the class is a sum, and ∗22·34, ∗32·181 and ∗10·24 for a disjunction had to be supplied.

**∗33·252** says "Similar proof", and its second line is only an implication: (xRy . xSy) .∨. (yRx . ySx) gives (xRy .∨. yRx) . (xSy .∨. ySx), and not the converse. ∗10·28 stands for ∗10·281.

## 4. Inherited classes

| | |
|---|---|
| EXACT, inherit PARTIAL | **7 of 7**: ∗33·14 ·15 ·17 ·24 ·3 ·35 ·51 |
| EXACT-ANALOGUE, inherit PARTIAL | 7 of 7 |
| RECONSTRUCTED, inherit PARTIAL | 6 of 6 |
| PARTIAL, inherit PARTIAL | 48 |
| PARTIAL, inherit EXACT-ANALOGUE | 1: ∗33·1, from ∗21·3 |

**The four readings give the same class for every route.** They differ in the sources: with omitted references at ∗33·6 ·61 ·62, and with ∗23 and ∗25 taken by their counterparts at ·241 ·26 ·261 ·262 ·27 ·271 ·272 ·32 ·33 ·34.
**∗33·13 is behind every EXACT route,** and through it ∗33·1 ·11, ∗14·202 and ∗20·13 ·14 ·57 ·59, all PARTIAL. So even on the widest reading of p. 257 the EXACT routes would inherit PARTIAL.
∗33·125 cites a number that does not exist. The figures follow what is printed there, and not ∗33·122; its class and what it inherits would be PARTIAL either way.
The figures are worked out with `build_graph.py` of PR #235 (commit 2292b9b) over the audits of ∗14 and ∗20 to ∗33, and its own checks find no difference and no notice wrongly used.

**∗1 to ∗13 have no classes, and count for nothing.** All 69 routes go back to some of them (`UNAUDITED-DEPENDENCIES.csv`, by the reading with omitted references).

## 5. Derivability

Five things are kept apart, since each asks for something else:

| | |
|---|---|
| that there is a class x̂{(∃y) . xRy} | ∗20 has it for any R, by its definitions. It is a manner of speaking |
| that it is not empty | a hypothesis, or ∃̇! R (∗33·24). It is never assumed |
| that DʻR exists (∗33·12) | that x̂{(∃y) . xRy} has a predicative function, **and that R has one** |
| that the relation D exists | comprehension at "α = x̂{(∃y) . xRy}", as a function of α and R |
| conditions on orders | which of the two arguments may be of the higher order |

| What is enough | Routes |
|---|---|
| ∗12·1 and ∗12·11 | all 69, for letters given by typed functions of any order, over predicative types and in a well-formed context with no end of letters of every type (`star33_red`, `star33_redC`) |
| comprehension by order, the letters being predicative functions, for the field and F | 29: the 30 with C or F but ·62 (`star33_orderC`). x and y are of one type, so that there is no condition on orders |
| the same for D and ᗡ, if also x and y are of one order | 35: all but ·45 ·46 ·6 ·61 (`star33_order`) |

- **D alone needs only that y is of no higher order than x, and ᗡ that x is of no higher order than y** (`d1_orderD`, `d1_orderI`). The relations D, ᗡ, C, F exist by order whatever the orders are (`d11_order`, `d11_orderC`, `df11_order`).
- **These conditions are sufficient. That they are necessary is not shown.**
- **∗12·11 at R cannot be spared at sixteen: ∗33·11 ·111 ·112 ·12 ·121 ·122 ·16 ·2 ·21 ·22 ·27 ·271 ·272 ·4 ·41 ·42.** Each has an instance that gives it back. For a function of two individuals of order 2 or more, none of them is derivable by any comprehension here, with ∗12·1 if wanted (`star33_not_free`). In short, anything said of DʻR says that R has a predicative equivalent (`DoD_needs`). PM's "We have always E! DʻR" (p. 262) is not free.
- **∗33·1 ·101 ·102 are like them, if ∗12·1 is given** (`star33_1_not_free`).

## 6. Open questions, for Jack and Codex

1. **How far does the notice of p. 257 go?** (§3) The two extensions together decide 20 of the 69 routes. ∗33·13 is new evidence for the first.
2. **∗22·33 and ∗22·34 at descriptions without ∗20·57:** is our reading right? It decides ∗33·25 ·251 ·252 ·152.
3. **∗33·25:** RECONSTRUCTED with our emendations, or PARTIAL without them?
4. **∗33·103, with nothing printed and no note that covers it:** I class it as the analogue it seems to be. UNRESOLVED would be the other way. The definitions ∗14·1 ·11 and the like, which have nothing printed either, were classed.
5. **A second reader for pp. 260–268.** I read them on one copy.

## 7. Not shown

- Whether strict comprehension gives any of ∗33.
- Whether the conditions on orders can be spared.
- Whether comprehension by order gives ∗33·45 ·46 ·6 ·61 ·62.
- Whether the propositions not named in §5 need ∗12·11 or ∗12·1 at their letters.
- What PM say in the text only: that the converse of ∗33·32 is not true (p. 266), and what is said of functions and series on pp. 260–261, 263–264.
- Everything carried forward from below: the calculi of `Research/M3` are experimental reconstructions of PM's, ∗14·3 is UNRESOLVED (no route of ∗33 goes back to it), and ∗1 to ∗13 are not classed.

## 8. Checks

257 theorems. Axioms: 5 none, 1 `propext`, 55 `propext` and `Quot.sound`, 196 `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.
The notice of p. 272 is switched off and does not reach back to ∗33. No route uses it.
