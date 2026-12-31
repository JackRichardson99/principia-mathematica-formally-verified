# ∗32, referents and relata: results and routes

30 December 2026 · Claude (AI-assisted) · provisional. **Nothing here has been independently verified.**

**Status, 30 December 2026.** Codex reviewed commit e52dc59 on the records and the Lean text, and did not open the page images or run Lean. What that changed is in §9. What this page says of branches, drafts and pull requests holds for the day it was written. Whether it has been merged is seen in the repository's history, and being merged settles no class and adopts no provisional decision.

Written as PR #234 on `claude/project-thread-0kf61p` (PR #232, commit c5aeec7), which has ∗31; it is unchanged.
The project's coordinator started ∗32 on 30 December under the authority that Jack delegated, on the six conditions of Codex's review of ∗31 (§7). Jack has not approved ∗32 in Jack's own words.

## 1. Results

- **∗32 is complete: 4 definitions and 38 propositions, all proved as printed, in printed order.** No misprint was found in a statement. One was found in a demonstration (∗32·24), and PM corrected one reference themselves.
- **Provisional local classes: 6 EXACT, 10 EXACT-ANALOGUE, 22 PARTIAL.** PM print lines at 5 propositions, send the reader to a similar proof at 7, and give references only at 26.
- **All 6 EXACT inherit PARTIAL**, and 8 of the 10 EXACT-ANALOGUE do. Quote the classes only with that (§4).
- **The notice of p. 257 is applied here for the first time, and as the standard has it, it frees no route** (§3). What stands in the way is which way round PM's identity is. The coordinator has kept the narrow reading, provisionally.
- **13 propositions have instances that are not derivable without ∗12·11.** All follow from ∗12·1 and ∗12·11, and all from comprehension by order under conditions on the orders and the letters (§5).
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
| `TACIT-STEPS.csv` | uncited quantifier steps that the standard allows |
| `T4-STEPS.csv` | references left out under a notice of PM: ∗20·57 (p. 257) and ∗20·43 (p. 221), each with its evidence |
| `UNAUDITED-DEPENDENCIES.csv` | for each route, the numbers of ∗1 to ∗13 behind it, which have no class |
| `ROUTE-CLASSES.csv` | the second to fourth records in one table, for the dependency graph |
| `VERIFIED-DECLARATIONS.csv` | the 244 theorems with their axioms |

In `Research/M3`: `Star32Kit.lean` (∗14, ∗20, ∗21 and ∗30 for classes and relations as arguments), `Star32.lean` (the propositions, from its §5 on) and `Star32Premisses.lean` (what they rest on).

## 2. How a route is followed

Each proof begins from ∗32's own printed evidence. The only analogies are those that PM direct: "Similar proof" at ·15 ·241, the note after ·35, and the notice of p. 206 that propositions of ∗14 and ∗20 are quoted for classes and relations by the number of the original.
R⃗ and R⃖ are treated by one proof for any function of two terms (`SPECIFICATION.md` §2). That is our economy and not PM's. At each proposition the route is compared with the references printed for it.

## 3. Local classes

Standard: CC-126, version 2.3, with §4.8 (PR #222, commit 6e547d7), itself provisional.

| Class | Routes | |
|---|---|---|
| EXACT | 6 | on lines ∗32·19; on references ·13 ·131 ·16 ·182 ·4 |
| EXACT-ANALOGUE | 10 | lines ·14; "Similar proof" ·15; references ·1 ·101 ·12 ·121 ·22 ·221 ·23 ·231 |
| PARTIAL | 22 | lines ·24 ·3 ·41; similar proof ·241 ·31 ·32 ·33 ·34 ·35; references ·11 ·111 ·132 ·133 ·18 ·181 ·2 ·201 ·21 ·211 ·25 ·251 ·42 |

### The notice of p. 257, and which way round the identity is

After ∗32·133 PM say that the use of ∗20·57 "will in general be tacit", in cases "such as ∗32·13, in which a descriptive expression is shown to be identical with a class".
∗20·57 begins "ẑ(φz) = (ια)(fα) .⊃": **it has the class first.** So has ∗32·11, x̂(xRy) = R⃗ʻy. **∗32·13, which is PM's own example and what they cite from here on, has the description first.** To use it one must turn it round, and that is ∗20·59. The notice does not name ∗20·59, and the standard says that an uncited turning stays an uncited need.

| Reading | ∗32·18 ·181 | The rest |
|---|---|---|
| **As the standard stands (recorded)** | PARTIAL | as in the table above |
| The notice covers the turning, since its own example needs it | EXACT, inheriting PARTIAL | unchanged: ·3 ·31 to ·35 have other gaps; ·41 ·42 cite no identity; ·132 ·133 stand before the notice, and it does not reach back |

The other reading would give 8 EXACT, 10 EXACT-ANALOGUE, 20 PARTIAL. No inherited class of ∗32 would change; ∗20·59 would stay behind these routes.
For it speaks that PM would hardly give an example to which their notice does not apply, and that at ∗32·132 ·133, just before, they cite ∗32·13 ·131 with ∗20·57 and say nothing of ∗20·59. Against it, that the notice names one proposition, that ∗20·59 is a theorem of its own, and that PM cite it by number at ∗32·13 ·131.
**The narrow reading is kept, provisionally:** Codex recommended it (its review, §3) and the coordinator chose it on 30 December 2026. Jack has not ruled on it. The wider one is a possible later extension, with Codex's limits: only the conversion that ∗20·57 needs, only for an identity between a class and a description that the route expressly cites, shown in the proof, and with ∗20·59 kept as a source. It would not reach back to ∗32·132 ·133 and would not cover ∗21·57.
 In Lean the two are apart: `q13_all` turns the identity and `ref_put`, `put_x`, `put_33` are ∗20·57.
In each use of the notice, both sides of the identity are classes of terms of one type, the identity is proved, and the lemma is named (`T4-STEPS.csv`). It is not used for sgʻR, which is a relation. At ∗32·3 to ·35 it is used once for each class in the last line, and once more for {sgʻ(…)}ʻy on the left, which is a class: what is proved of x̂{x(R ∩̇ S)y} is said of it.

### The other grounds

**A class or a relation put for the letter of ∗30·3 or ∗30·4: ∗32·11 ·111 ·21 ·211 ·25 ·251.** ∗30·3 is "x = Rʻy .≡: zRy .≡_z. z = x". Taken one type up, x is a letter for a class, and PM put x̂(xRy) for it. To have x̂(xRy) with the smallest scope at both places takes ∗12·1, or ∗12·11 for a relation. That is the ground on which ∗20·25, ∗20·55 and ∗31·12 are PARTIAL. At ·25 ·251 it is the letter A that may be any relation, as Q at ∗31·132.

**The scope of R: ∗32·2 ·201.** ∗21·3 for a relation of relations gives "A = R⃗" with the whole for the scope of R, and the print has "xRy" inside (`sg_scope`). It is as at ∗31·1. **∗32·1 ·101 have not this gap**: there the class α has the whole equation for its scope in any case.

**∗21·57, uncited: ∗32·24 ·241 ·3 ·31 ·32 ·33 ·34 ·35.** sgʻR is a description of a relation. PM put it for K in "αKy" and in ∗21·33 and ∗21·43. **At ∗32·23 ·231, just before, they do cite ∗21·57**, for the same descriptions. The notice of p. 257 is for ∗20·57 only.

**How ∗32·24 is followed.** Its second line is "α(sgʻR̆)y .≡. α = x̂(xR̆y)", from the first by ∗21·33. ∗21·33 says that R = x̂ŷφ(x,y) is xRy .≡_{x,y}. φ(x,y). The Lean proof does not call it. It has "α(sgʻR̆)y .≡_{α,y}. α{R̆⃗}y" by ∗21·57 (`putK_all`), and what the abstract α̂ŷ{α = x̂(xR̆y)} means by ∗21·3 (`f21_3`), and joins the two. That is what ∗21·33 comes to when the relation is a description, so the line and its place are PM's, and the way to it is our reconstruction.
The third line is made by `sect_ext`, which carries xR̆y .≡ₓ. yRx into the equation with α in one step. On paper that is ∗20·15, which PM cite, and then ∗20·25, which they do not.

**The rest.**
- *∗32·132 ·133*: ∗20·57 is cited, and ∗20·59 is wanted for the reason above. If α is any class and not a predicative function, there is a change of scope by ∗12·1 as well.
- *∗32·24*: also ∗20·25. ∗20·15 gives x̂(xR̆y) = x̂(yRx), and the line has "α = …" on both sides. And the slip of x for y (`SPECIFICATION.md` §1), which would make the route RECONSTRUCTED at best.
- *∗32·3 to ·35*: also ∗20·15, to pass from ∗23·33 to an equation between classes. PM name ∗23·33 alone.
- *∗32·41 ·42*: from R⃗ʻy = S⃗ʻy to x ∈ R⃗ʻy .≡ₓ. x ∈ S⃗ʻy is ∗20·43, which p. 221 lets go, taken for two descriptions, which is ∗20·57. But no identity is cited. That it must be is a rule of this project (standard §4.8): the notice speaks of an expression that "is shown to be identical with a class", which may have been shown earlier.
- *∗32·41*: also ∗10·35, at the end, and ∗14·113, since the two descriptions are eliminated in the other order. ∗32·181 is cited there and has nothing to do: only R⃗ occurs.

**What is EXACT needs no notice.** ∗32·19 has one form for both halves: from (x,y) one letter is taken and the other generalized again (T3-03, T3-02). No quantifiers are exchanged, so ∗11·2 is not wanted. The Lean proof keeps to ∗32·18 ·181 and ∗22·1 but takes the quantifiers in another order: `at_y` in the first half and `at_fst` in the second, and then T3-06 (`q19`). `TACIT-STEPS.csv` has PM's steps and ours apart.

**∗32·14** is the first number that the notice reaches, and Codex asked for the notice to be in the standard before it was classed. It turns out not to use ∗20·57: R⃗ and S⃗ are relations given by ∗32·01 and not descriptions. Both exchanges are cited (∗11·2).

**The note after ∗32·35** says "∗32·2", which PM corrected to ∗32·3 in 1912. The five routes are marked author-corrected and are not classed lower for it (standard §4.7, itself provisional).

## 4. Inherited classes

| | |
|---|---|
| EXACT, inherit PARTIAL | **6 of 6**: ∗32·13 ·131 ·16 ·182 ·19 ·4 |
| EXACT-ANALOGUE, inherit PARTIAL | 8: ∗32·12 ·121 ·14 ·15 ·22 ·221 ·23 ·231 |
| EXACT-ANALOGUE, inherit EXACT-ANALOGUE | 2: ∗32·1 ·101, from ∗21·3 |
| PARTIAL, inherit PARTIAL | 20 |
| PARTIAL, inherit EXACT-ANALOGUE | 2: ∗32·2 ·201 |

**The four readings give the same class for every route.** They differ in the sources at thirteen: ∗32·18 ·181 ·182 ·19 ·3 to ·35 ·4 ·41 ·42. There the readings with omitted references have ∗20·57 as well.
The figures are worked out with `build_graph.py` of PR #233 (commit 7875963) over the audits of ∗14 and ∗20 to ∗31, and its own checks find no difference and no notice wrongly used. At ·15 ·241 ·31 to ·35 the tables follow the proposition that PM point to, and not the number that takes its place (such as ∗32·101 for ∗32·1).

**∗1 to ∗13 have no classes, and count for nothing.** All 38 routes go back to some of them. `UNAUDITED-DEPENDENCIES.csv` names them, by the reading with omitted references.

## 5. Derivability

| What is enough | Routes |
|---|---|
| ∗12·1 and ∗12·11 | all 38, for relations and classes given by typed functions of any order, over predicative types and in a well-formed context with no end of letters of every type (`star32_red`) |
| comprehension by order, if y is of no higher order than x (R⃗, sg) or x of no higher order than y (R⃖, gs) | 19: ∗32·1 ·101 ·11 ·111 ·12 ·121 ·13 ·131 ·18 ·181 ·3 to ·35 ·4 ·41 ·42 |
| the same, x and y being of one order | ·182 ·19, which have both arrows |
| as in the first of these lines (∗32·16: as in the second), if also the letters stand for predicative functions | 17: ·132 ·133 ·14 ·15 ·16 ·2 to ·251 |

- **The conditions on orders are sufficient. That they are necessary is not shown.**
- **∗12·11 at R cannot be spared at thirteen: ∗32·14 ·15 ·16 ·2 ·201 ·21 ·211 ·22 ·221 ·23 ·231 ·24 ·241.** Each has an instance that gives it back. For a function of two individuals of order 2 or more none of them is derivable by any comprehension here, with ∗12·1 if wanted (`star32_not_free`). In short: "A sg R" already says that R has a predicative equivalent (`sg_needs`), and so does "R⃗ = Λ⃗ .≡. R = Λ̇" (`need_32_14`).
- **E! R⃗ʻy and E! sgʻR differ in this.** The first holds of every R under the condition on orders. The second does not.

## 6. Open questions, for Jack and Codex

1. **Does the notice of p. 257 cover turning ∗32·13 round, which is ∗20·59?** (§3) Answered for now: no. It decides ∗32·18 ·181, and comes back wherever a later number cites an identity in the form of ∗32·13. The final word is Jack's.
2. **A second reader for pp. 255–259.** I read them on one copy. Codex read the transcription.

Answered by Codex's review, and provisional as the rest:
- The identity must be cited at each use of the notice, as our own safeguard. ∗32·42 stays PARTIAL.
- x̂(xRy) for the letter of ∗30·3 asks for ∗12·1 (∗32·11 ·111), or ∗12·11 (·21 ·211).
- sgʻR for a relation asks for ∗21·57. That PM cite it at ∗32·23 and not at ∗32·24 shows that they sometimes left it out, and gives no leave to. If it were allowed, no class of ∗32 would change: the eight routes have other gaps.
- The emendation at ∗32·24 is right.
- ∗33 may begin, on conditions. It was taken up afterwards, in PR #237. The check for the notice of p. 272 has to be settled before ∗34·3.

## 7. Not shown

- Whether strict comprehension gives any of ∗32.
- Whether the conditions on orders can be spared.
- Whether ∗32·132 ·133 need ∗12·1 at α and β, and ·25 ·251 need ∗12·11 at R and A.
- What PM say in the text only: that sgʻ(R ∩̇ S) = sgʻR ∩̇ sgʻS does not hold (p. 259). ∗32 gives it no number.
- Everything carried forward from below: the calculi of `Research/M3` are experimental reconstructions of PM's, ∗14·3 is UNRESOLVED (no route of ∗32 goes back to it), and ∗1 to ∗13 are not classed.

## 8. Checks

244 theorems. Axioms: 21 none, 3 `propext`, 76 `propext` and `Quot.sound`, 144 `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.

## 9. What Codex's review changed

Codex reviewed commit e52dc59 on 30 December 2026. It kept all classes and inherited figures and found no wrong statement. I checked each of its corrections on the page images and in the Lean files, and all of them hold. **No class, inherited figure, statement or Lean file changed with it.**

| | Before | Now |
|---|---|---|
| ∗32·01 ·02 | p. 257 | p. 256, at its foot; ·03 ·04 are on p. 257 |
| notes on pages | ∗32·12 ·121 "p. 255"; ·19 "p. 256, in words"; ·1 "p. 256" | ·12 ·121 p. 256; nothing for ·19; ·1 ·101 ·2 ·201 p. 255, in words; ·23 ·231 p. 256 added |
| uncited quantifier steps of ∗32·24 ·241 ·3 to ·35 ·41 | named in the class table only | a row for each. At ·41 a second use of ∗10·11·281 (T3-09) is added |
| ∗32·19 | PM's steps and those of the Lean proof in one | apart |
| ∗20·57 at ∗32·3 to ·35 | one row for each, with the identity for R | one for each class in the last line, and one for the description on the left |
| ∗20·43 at ∗32·3 to ·35 | one row, "3 uses" | one equation turned round, two joined |
| ∗32·24, second and third lines | "followed" | what is reconstructed is said (§3) |
| conditions on orders | could be read as necessary | sufficient |
| ∗32·42 | the citing of the identity put down to p. 257 | to our standard |

Later on 30 December the wording about the state of the work was dated. The opening comments of the three Lean files changed with it, and no theorem.
