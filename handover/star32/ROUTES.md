# ∗32, referents and relata: results and routes

30 December 2026 · Claude (AI-assisted) · provisional. **Nothing here has been independently verified**, and Codex has not yet reviewed it.
Base: `claude/project-thread-0kf61p` (PR #232, commit 2923254), which has ∗31; it is unchanged.
The project's coordinator started ∗32 on 30 December under the authority that Jack delegated, on the six conditions of Codex's review of ∗31 (§7). Jack has not approved ∗32 in his own words. Nothing beyond ∗32 is begun.

## 1. Results

- **∗32 is complete: 4 definitions and 38 propositions, all proved as printed, in printed order.** No misprint was found in a statement. One was found in a demonstration (∗32·24), and PM corrected one reference themselves.
- **Provisional local classes: 6 EXACT, 10 EXACT-ANALOGUE, 22 PARTIAL.** PM print lines at 5 propositions, send the reader to a similar proof at 7, and give references only at 26.
- **All 6 EXACT inherit PARTIAL**, and 8 of the 10 EXACT-ANALOGUE do. Quote the classes only with that (§4).
- **The notice of p. 257 is applied here for the first time, and as the standard has it, it frees no route** (§3). What stands in the way is which way round PM's identity is. That is the first question for review.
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

Standard: CC-126, version 2.3, with §4.8 (PR #222, commit 2ee7eaa), itself provisional.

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

The other reading would give 8 EXACT, 10 EXACT-ANALOGUE, 20 PARTIAL. For it speaks that PM would hardly give an example to which their notice does not apply. Against it, that ∗20·59 is itself PARTIAL (∗11·23, twice), and that PM cite it by number twice just above. **I have not decided it.** In Lean the two are apart: `q13_all` turns the identity and `ref_put`, `put_x`, `put_33` are ∗20·57.
In each use of the notice, both sides of the identity are classes of terms of one type, the identity is proved, and the lemma is named (`T4-STEPS.csv`). It is not used for sgʻR, which is a relation.

### The other grounds

**A class or a relation put for the letter of ∗30·3 or ∗30·4: ∗32·11 ·111 ·21 ·211 ·25 ·251.** ∗30·3 is "x = Rʻy .≡: zRy .≡_z. z = x". Taken one type up, x is a letter for a class, and PM put x̂(xRy) for it. To have x̂(xRy) with the smallest scope at both places takes ∗12·1, or ∗12·11 for a relation. That is the ground on which ∗20·25, ∗20·55 and ∗31·12 are PARTIAL. At ·25 ·251 it is the letter A that may be any relation, as Q at ∗31·132.

**The scope of R: ∗32·2 ·201.** ∗21·3 for a relation of relations gives "A = R⃗" with the whole for the scope of R, and the print has "xRy" inside (`sg_scope`). It is as at ∗31·1. **∗32·1 ·101 have not this gap**: there the class α has the whole equation for its scope in any case.

**∗21·57, uncited: ∗32·24 ·241 ·3 ·31 ·32 ·33 ·34 ·35.** sgʻR is a description of a relation. PM put it for K in "αKy" and in ∗21·33 and ∗21·43. **At ∗32·23 ·231, just before, they do cite ∗21·57**, for the same descriptions. The notice of p. 257 is for ∗20·57 only.

**The rest.**
- *∗32·132 ·133*: ∗20·57 is cited, and ∗20·59 is wanted for the reason above. If α is any class and not a predicative function, there is a change of scope by ∗12·1 as well.
- *∗32·24*: also ∗20·25. ∗20·15 gives x̂(xR̆y) = x̂(yRx), and the line has "α = …" on both sides. And the slip of x for y (`SPECIFICATION.md` §1), which would make the route RECONSTRUCTED at best.
- *∗32·3 to ·35*: also ∗20·15, to pass from ∗23·33 to an equation between classes. PM name ∗23·33 alone.
- *∗32·41 ·42*: from R⃗ʻy = S⃗ʻy to x ∈ R⃗ʻy .≡ₓ. x ∈ S⃗ʻy is ∗20·43, which p. 221 lets go, taken for two descriptions, which is ∗20·57. But no identity is cited, and the standard asks for it.
- *∗32·41*: also ∗10·35, at the end, and ∗14·113, since the two descriptions are eliminated in the other order. ∗32·181 is cited there and has nothing to do: only R⃗ occurs.

**What is EXACT needs no notice.** ∗32·19 has one form for both halves: from (x,y) one letter is taken and the other generalized again (T3-03, T3-02). No quantifiers are exchanged, so ∗11·2 is not wanted.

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
| ∗12·1 and ∗12·11 | all 38, for letters of any order (`star32_red`) |
| comprehension by order, if y is of no higher order than x (R⃗, sg) or x of no higher order than y (R⃖, gs) | 19: ∗32·1 ·101 ·11 ·111 ·12 ·121 ·13 ·131 ·18 ·181 ·3 to ·35 ·4 ·41 ·42 |
| the same, x and y being of one order | ·182 ·19, which have both arrows |
| as in the first of these lines (∗32·16: as in the second), if also the letters stand for predicative functions | 17: ·132 ·133 ·14 ·15 ·16 ·2 to ·251 |

- **∗12·11 at R cannot be spared at thirteen: ∗32·14 ·15 ·16 ·2 ·201 ·21 ·211 ·22 ·221 ·23 ·231 ·24 ·241.** Each has an instance that gives it back. For a function of two individuals of order 2 or more none of them is derivable by any comprehension here, with ∗12·1 if wanted (`star32_not_free`). In short: "A sg R" already says that R has a predicative equivalent (`sg_needs`), and so does "R⃗ = Λ⃗ .≡. R = Λ̇" (`need_32_14`).
- **E! R⃗ʻy and E! sgʻR differ in this.** The first holds of every R under the condition on orders. The second does not.

## 6. Open questions, for Jack and Codex

1. **Does the notice of p. 257 cover turning ∗32·13 round, which is ∗20·59?** (§3) It decides ∗32·18 ·181, and will come back wherever a later number cites an identity in the form of ∗32·13.
2. **Must the identity be cited at each use of the notice?** Taken so. If ∗32·18 were enough at ∗32·42, that route would turn on question 1 only.
3. **x̂(xRy) for the letter of ∗30·3** (∗32·11 ·111 ·21 ·211): is ∗12·1 to be asked for without a reference? We say it is a gap, after ∗20·25 and ∗31·12. It is question 2 of ∗31 again.
4. **sgʻR for a relation without ∗21·57**, question 1 of ∗31 again. That PM cite it at ∗32·23 and not at ∗32·24 is new evidence, and speaks against a silent rule. If it were allowed, no class of ∗32 would change: the eight routes have other gaps.
5. **The slip at ∗32·24.** Is the emendation right?
6. **A second reader for pp. 255–259.** I read them once, on one copy.
7. **May the work go on beyond ∗32?** The check for the notice of p. 272 has to be settled before ∗34·3.

## 7. Not shown

- Whether strict comprehension gives any of ∗32.
- Whether the conditions on orders can be spared.
- Whether ∗32·132 ·133 need ∗12·1 at α and β, and ·25 ·251 need ∗12·11 at R and A.
- What PM say in the text only: that sgʻ(R ∩̇ S) = sgʻR ∩̇ sgʻS does not hold (p. 259). ∗32 gives it no number.
- Everything carried forward from below: the calculi of `Research/M3` are experimental reconstructions of PM's, ∗14·3 is UNRESOLVED (no route of ∗32 goes back to it), and ∗1 to ∗13 are not classed.

## 8. Checks

244 theorems. Axioms: 21 none, 3 `propext`, 76 `propext` and `Quot.sound`, 144 `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.
