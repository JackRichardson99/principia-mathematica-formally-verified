# ∗34, the relative product of two relations: results and routes

30 December 2026 · Claude (AI-assisted) · provisional. **Nothing here has been independently verified.** Codex has not reviewed it yet.
Base: `claude/project-thread-vw47f9` (PR #237, commit 24b063e), which has ∗33; it is unchanged.
The project's coordinator started ∗34 on 30 December under the authority that Jack delegated, on the six conditions of Codex's review of ∗33 (§8). Jack has not approved ∗34 in his own words. Nothing beyond ∗34 is begun.

## 1. Results

- **∗34 is complete: 4 definitions and 53 propositions, all proved, in printed order.** 50 are proved as printed. In ∗34·12 a letter is wrong, and in ∗34·301 ·32 dots are missing over Λ; what is meant is plain from the propositions that PM cite.
- **Provisional local classes: 15 EXACT, 2 EXACT-ANALOGUE, 4 RECONSTRUCTED, 32 PARTIAL, none UNRESOLVED.** PM print lines at 32 propositions, references only at 15, and send the reader to another proof at 6. There is something printed at every one.
- **Of the 15 EXACT, 11 inherit PARTIAL and 4 inherit EXACT-ANALOGUE** (∗34·1 ·5 ·51 ·54). Both EXACT-ANALOGUE inherit PARTIAL. Quote the classes only with that (§4).
- **No class turns on the notice of p. 272,** which is switched off. One route has an ending of the kind it speaks of, ∗34·63, and that is PARTIAL for another reason too (§3).
- **The relative product exists whatever the orders, by ∗12·11.** By comprehension by order it exists if the middle term is of no higher order than the higher of the outer two. All 53 follow from ∗12·1 and ∗12·11, and all 53 from comprehension by order under conditions (§5).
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
| `T4-STEPS.csv` | references left out under a notice of PM: ∗20·43 (p. 221), and ∗20·57 (p. 257), each with its evidence |
| `EXCHANGES.csv` | every exchange of quantifiers: five cited, three not |
| `P272-ENDINGS.csv` | the route with an ending that the notice of p. 272 might cover |
| `UNAUDITED-DEPENDENCIES.csv` | for each route, the numbers of ∗1 to ∗13 behind it, which have no class |
| `ROUTE-CLASSES.csv` | the second to fourth records in one table, for the dependency graph |
| `VERIFIED-DECLARATIONS.csv` | the 149 theorems with their axioms |

In `Research/M3`: `Star34Kit.lean` (the product, and propositions of ∗10 and ∗11 at names), `Star34.lean` (the propositions) and `Star34Premisses.lean` (what they rest on).

## 2. How a route is followed

Each proof begins from ∗34's own printed evidence. Analogies are only those that PM direct: "Similar proof" and "Proof as in", and the notice of p. 206, that propositions of ∗14 and ∗20 are quoted for classes and relations by the number of the original.
Five kinds of dependency are kept apart: what PM print; what an analogy of theirs brings; what they announce that they omit; what they use and don't cite; and what only the Lean proof uses, which `TACIT-STEPS.csv` marks "ours" and `CONCORDANCE.csv` "in Lean".

The Lean proofs work at names x, y, z, as PM do with real variables, and generalize at the end. To take names and generalize in another order is an exchange of quantifiers, and is recorded as one.

## 3. Local classes

Standard: CC-126, version 2.3, with §§4.7 and 4.8 (PR #222, commit 6e788d8), themselves provisional.

| Class | Routes | |
|---|---|---|
| EXACT | 15 | lines ∗34·11 ·202 ·21 ·23 ·3 ·33 ·4 ·41 ·51 ·54 ·6; references ·1 ·5 ·52 ·85 |
| EXACT-ANALOGUE | 2 | "as in" ·203 ·24 |
| RECONSTRUCTED | 4 | lines ·34 ·36; references ·12 ·32 |
| PARTIAL | 32 | lines ·2 ·25 ·27 ·29 ·302 ·31 ·35 ·361 ·42 ·62 ·63 ·7 ·702 ·73 ·8 ·82 ·83 ·84 ·841; references ·301 ·37 ·38 ·53 ·531 ·55 ·56 ·701 ·81; "as in" ·26 ·28 ·351 ·703 |

### Why the 32 are PARTIAL

A route can stand in more than one row.

| What is used and not cited | Where |
|---|---|
| ∗20·57, a property of classes asserted of DʻR, ᗡʻR, CʻR or R⃖ʻx with no identity cited | ·302 ·31 ·35 ·351 ·361 ·37 ·38 ·53 ·56 ·702 ·703 ·84 ·841 |
| ∗21·57, a property of relations asserted of CnvʻP | ·2 ·63 ·7 ·701 |
| ∗21·43, that relations are equal if they hold of the same terms | at the end of a proof ·25 ·26 ·63; within one ·361 ·8 ·82 ·83 ·841 |
| ∗11·2, an exchange of quantifiers | ·27 ·28 ·55 |
| ∗21·21 ·22, to turn an equation of relations round or to join two | ·29 ·62 ·7 ·701 ·73 ·81 |
| ∗34·21, the associative law, where P \| R \| Q is (P \| R) \| Q | ·29 ·361 |
| ∗22·51, ∗22·56, ∗23·7: order and repetition in products and sums | ∗22·51 at ·302 ·351 ·53; ∗22·56 at ·56 ·702 ·703; ∗23·7 at ·62 |
| ∗22·44, α ⊂ β . β ⊂ γ .⊃. α ⊂ γ | ·302 ·361 ·38 |
| ∗22·49 ·58, ∗24·13, from the fields to the domains | ·302 |
| ∗24·51 with ∗25·51, from ∼∃! to "= Λ" | ·301 ·531 |
| ∗23·73, to put equals in a sum | ·62 ·73 |
| ∗23·41 | ·81 |
| ∗31·12, a converse of a converse | ·7 ·701 |
| ∗14·131 ·144 | ·42 |
| ∗20·59, to have ∗32·111 with the class first | ·83 |

PM do cite several of these at other places of ∗34: ∗21·43 at ·2 ·202 ·21, ∗25·51 at ·32, ∗11·2 at ·34 ·51. So their omission is no rule of theirs.

### Exchanges of quantifiers

| | |
|---|---|
| Cited | ∗11·24 at ·3; ∗11·6 at ·21, where the two middle variables change places; ∗11·2 at ·34 ·51; ∗11·23 at ·36 |
| **Not cited** | **·27 and ·28,** where (y) must come within (x) and (z) before ∗10·281; **·55,** from (x,z) : (y) to (x,y,z) |

At ·28 the model, ·27, leaves the same exchange uncited, so that "Similar proof" does not excuse it (standard §6). If uncited exchanges were let go, ·27 and ·55 would be EXACT and ·28 EXACT-ANALOGUE, and nothing else would change.

### The notice of p. 272: listed apart

"We shall in future omit these steps, and write '⊃⊢. Prop' after we have established xRy .≡. xSy or Hp .⊃: xRy .≡. xSy." It stands before ∗34·3 and is switched off (standard §4.8 (2)). An omission that it might cover counts here as uncited.

| | |
|---|---|
| Route | **∗34·63**, the only one |
| Last line, as printed | x{Cnvʻ(R²)}y .≡: yR²x : ≡: (∃z) . yRz . zRx : ≡: (∃z) . xR̆z . zR̆y : ≡: x(CnvʻR)²y :⊃⊢. Prop |
| Last line, normalized | x{Cnvʻ(R²)}y .≡. x(CnvʻR)²y |
| Proposition | Cnvʻ(R²) = (CnvʻR)² |
| Would be left out | ∗11·11 and ∗21·43 |
| Obligations | ∗21·57, for the description Cnvʻ(R²): uncited |
| Class, with the notice off or on | **PARTIAL either way.** The notice supplies nothing for a description, and ∗21·57 is wanting whatever is decided |

**So no class of ∗34 turns on p. 272.** These are not uses of it:
- *∗34·25 ·26* end so, without ∗21·43, but stand before the notice, which says "in future".
- *∗34·8 ·82 ·83 ·841* use ∗21·43 within the proof.
- *∗34·702 ·703* end with an equation of classes; ∗10·11 is cited, and p. 221 lets ∗20·43 go.

### The notice of p. 257

It is kept as narrow as the standard has it: ∗20·57 only, the identity cited at the place, and the class first.
**One route uses it, ∗34·83, twice,** for R⃖ʻx and R⃖ʻy, with ∗32·111 cited. ∗32·111 has the description first, so that ∗20·59 is wanting; and ∗21·43 is wanting too. The route stays PARTIAL.

| Reading | Leave PARTIAL | Result (EXACT, EXACT-ANALOGUE, RECONSTRUCTED, PARTIAL) |
|---|---|---|
| **As the standard stands (recorded)** | none | 15, 2, 4, 32 |
| The notice also covers turning the identity round (∗20·59) | none | 15, 2, 4, 32 |
| And the identity need not be cited, having been shown before | ·31 ·35 ·84 to EXACT; ·37 to RECONSTRUCTED, for its emendation | 18, 2, 5, 28 |

Nothing of this has been adopted. At the other nine routes with ∗20·57 something else is wanting as well.
∗21·57 is no matter of p. 257. If PM could put CnvʻP for a relation without it, ∗34·2 would be EXACT; ·63 ·7 ·701 would stay PARTIAL.

### Readings on which a class depends

- **∗34·202 ·203: (CnvʻR̆) | S is a relation and no description.** By ∗34·01 it is x̂ẑ{(∃y) . x(CnvʻR̆)y . ySz}, and ∗34·1 is there ∗21·3 for that relation. So ∗21·43 at the end needs no ∗21·57. That is the reading which Codex accepted for ∗22·33 ·34 at descriptions in ∗33. **If it is not accepted here, both are PARTIAL.** The Lean proofs do just this, and use ∗31·131 for the description within.
- **∗34·11 ·3: ∗22·33 at two descriptions,** read in the same way, and ∗24·5 at the class. That ∗12·1 may be had for the class is shown through ∗20·57 (`Is.redCap`). If this is not accepted, both are PARTIAL.
- **∗34·51: ∗11·2 for an exchange of "∃",** as at ∗33·24.

### What had to be emended

| Where | Printed | Read | Whose |
|---|---|---|---|
| ∗34·6, 4th line | (∃z) . xRz . zSy | (∃z) . xRz . zRy | PM's, 1912: not classed lower for it (§4.7) |
| ∗34·12, in the statement | S⃗ʻx | S⃗ʻz | ours |
| ∗34·301, in the statement | P \| Q = Λ | P \| Q = Λ̇ | ours |
| ∗34·32, in the statement | P = Λ, P \| Q = Λ | P = Λ̇, P \| Q = Λ̇ | ours |
| ∗34·34, 2nd line | ∗10·41 | ∗10·14 | ours |
| ∗34·36, line (2) | z ∈ ᗡʻP | z ∈ ᗡʻQ | ours |
| ∗34·37 | ∗33·161 | ∗33·16 | ours |

- **∗34·12, ·32, ·34 and ·36 are RECONSTRUCTED for the emendation alone.** All else is as printed and cited.
- **∗34·34 has another reading.** ∗10·41, (x) . φx .∨. (x) . ψx :⊃. (x) . φx ∨ ψx, has nothing to do where two general propositions are taken together at y. ∗10·14 does just that, with the same figures in another order. Or ∗10·41 is idle, and ∗10·1, which is cited beside it, is used twice; the Lean proof goes so. On that reading no emendation is needed and the route is EXACT.
- **∗34·36** has the slip in a line and not in the statement. "z ∈ ᗡʻ(P | Q) .⊃: z ∈ ᗡʻP" is not true in general, and the proposition has ᗡʻQ.
- **∗34·37:** ∗33·161, DʻR ⊂ CʻR . ᗡʻR ⊂ CʻR, cannot give an upper bound for Cʻ(P | Q). PM have it again in the next reference, where it is right.

## 4. Inherited classes

| | |
|---|---|
| EXACT, inherit PARTIAL | **11 of 15**: ∗34·11 ·202 ·21 ·23 ·3 ·33 ·4 ·41 ·52 ·6 ·85 |
| EXACT, inherit EXACT-ANALOGUE | **4 of 15**: ∗34·1 ·5 ·51 ·54, from ∗21·3 |
| EXACT-ANALOGUE, inherit PARTIAL | 2 of 2 |
| RECONSTRUCTED, inherit PARTIAL | 3: ∗34·12 ·32 ·36 |
| RECONSTRUCTED, inherits EXACT-ANALOGUE | 1: ∗34·34 |
| PARTIAL, inherit PARTIAL | 31 |
| PARTIAL, inherits EXACT-ANALOGUE | 1: ∗34·55 |

**The four readings give the same class for every route.** They differ in the sources: with omitted references at ∗34·11 ·12 ·83, and with ∗23 and ∗25 taken by their counterparts at ·23 ·24 ·25 ·26 ·32 ·6 ·62 ·73.
**∗33·103, which is UNRESOLVED, is behind no route of ∗34.** F does not come in.
∗34·34 and ·37 are followed by what is printed there, ∗10·41 and ∗33·161, and not by the numbers we read. Their inherited classes would be the same.
The figures are worked out with `build_graph.py` of PR #238 (commit fe313c6) over the audits of ∗14 and ∗20 to ∗34, and its own checks find no difference.

**∗1 to ∗13 have no classes, and count for nothing.** All 53 routes go back to some of them, 4 to 33 propositions each (`UNAUDITED-DEPENDENCIES.csv`, by the reading with omitted references).

## 5. Derivability

| What is enough | Routes |
|---|---|
| ∗12·1 and ∗12·11 | all 53, for letters given by typed functions of any order, over predicative types and in a well-formed context with no end of letters of every type (`star34_red`, `star34_redC`, `star34_redE`) |
| comprehension by order, with no reducibility, for letters that have predicative functions | all 53, on these conditions: |
| … none on orders, x, y and z being of one type | 21: ·302 ·38 and all of ·5 to ·63, ·73, ·8 to ·85 (`star34_orderC`) |
| … y of no higher order than the higher of x and z | 11: ·1 ·2 ·202 ·203 ·23 ·24 ·25 ·26 ·27 ·28 ·34 (`star34_order`) |
| … the like for each of the four products in it | 2: ·21 ·29 (`star34_order`) |
| … all terms of one order | 16: ·11 ·12 ·3 ·301 ·31 ·32 ·33 ·35 ·351 ·36 ·361 ·37 ·7 ·701 ·702 ·703 (`star34_order_same`) |
| … x and y of one order, and z of no higher | 3: ·4 ·41 ·42 (`star34_orderE`) |

- **These conditions are sufficient. That they are necessary is not shown.** For the 16, "all of one order" is a convenience: DʻR and the arrows ask only for one order to be no higher than another, and I have not separated the cases.
- **That the letters stand for predicative functions is a condition too,** and where it fails ∗12·11 at the letter is asked for.
- **∗34·702 ·703 have instances that are not derivable without ∗12·11,** by any comprehension here, with ∗12·1 if wanted (`star34_not_free`): Cʻ(S | S̆) = DʻS says that there is DʻS, as at ∗33. For the others it is not settled.
- **"Not derivable" means not derivable in general in the experimental calculi of `Research/M3`,** which are reconstructions. It is no theorem about PM's own system.
- Existence, being non-empty, and equality are kept apart as at ∗33: ∃̇! (P | Q) is ∗34·3, and is never assumed.

## 6. Open questions, for Jack and Codex

1. **∗34·202 ·203:** is (CnvʻR̆) | S to be taken as a relation, by ∗34·01? If not, both are PARTIAL (§3).
2. **∗34·27 ·28 ·55:** does the order of the letters written below ⊃ or ≡ count as an order of quantifiers? I took it so, by ∗11·01, as at ∗33·28.
3. **∗34·34:** RECONSTRUCTED with ∗10·14, or EXACT with ∗10·41 idle?
4. **∗34·36:** does a slip in a line, which the proposition itself puts right, lower the class?
5. **P. 272:** is it right that ∗34·63 is the only ending of that kind, and that no class turns on it? The first uses that could matter would then come after ∗34.
6. **P. 257:** the widest reading would free four routes here (§3).
7. **A second reader for pp. 269–277.** One reader, one copy.

## 7. Not shown

- Whether strict comprehension gives any of ∗34.
- Whether the conditions on orders can be spared.
- Whether the propositions other than ·702 ·703 need ∗12·11, above all ·2 ·63 ·7 ·701, which speak of Cnvʻ(R | S).
- What PM say in the text only, on pp. 269 and 277, about the uses of the relative product and about relations with the properties of ∗34·8.
- Everything carried forward from below: the calculi of `Research/M3` are experimental reconstructions of PM's, ∗14·3 and ∗33·103 are UNRESOLVED (no route of ∗34 goes back to either), and ∗1 to ∗13 are not classed.

## 8. Checks

149 theorems. Axioms: 19 none, 2 `propext`, 20 `propext` and `Quot.sound`, 108 `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.
