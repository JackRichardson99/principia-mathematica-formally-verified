# ∗31, converses of relations: results and routes

30 December 2026 · Claude (AI-assisted) · provisional. **Nothing here has been independently verified.**

**Status, 30 December 2026.** Codex reviewed commit de57673 on the records and the Lean text, and did not open the page images or run Lean. What that changed is in §9. What this page says of branches, drafts and pull requests holds for the day it was written. Whether it has been merged is seen in the repository's history, and being merged settles no class and adopts no provisional decision.

Written as PR #232 on `claude/project-thread-ph4lth` (PR #229, commit ab3374c), which has ∗30; it is unchanged.
The project's coordinator started ∗31 on 30 December under the authority that Jack delegated, on the six conditions of Codex's reply of that day (§4). Jack has not approved ∗31 in Jack's own words.

## 1. Results

- **∗31 is complete: 2 definitions and 25 propositions, all proved as printed, in printed order.** No misprint was found in a statement.
- **Provisional local classes: 9 EXACT, 2 EXACT-ANALOGUE, 14 PARTIAL.** PM print lines at 10 propositions, "Similar proof" at 3, and references only at 12.
- **Most of the 14 are PARTIAL for one reason.** From ∗31·131 on, PM put "CnvʻP" where the propositions they cite have a relation. CnvʻP is a description, and what allows it is ∗21·57, which they do not cite (§3). It is the only reason at 5 of the 14 and one of two or three at 6 more.
- **Of the 9 EXACT, 7 inherit PARTIAL**, and both EXACT-ANALOGUE do. Quote the classes only with that (§4).
- **9 propositions follow from strict comprehension alone. 8 have instances that are not derivable without ∗12·11.** This is unlike ∗30, where none was found to need it (§5).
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
| `TACIT-STEPS.csv` | 15 uncited quantifier steps that the standard allows, in twelve routes |
| `UNAUDITED-DEPENDENCIES.csv` | for each route, the numbers of ∗1 to ∗13 behind it, which have no class |
| `T4-STEPS.csv` | empty: no reference is left out under a notice of PM |
| `ROUTE-CLASSES.csv` | the second to fourth records in one table, for the dependency graph |
| `VERIFIED-DECLARATIONS.csv` | the 148 theorems with their axioms |

In `Research/M3`: `Star31.lean` (the propositions, and the steps they need) and `Star31Premisses.lean` (what they rest on).

## 2. How a route is followed

Each proof begins from ∗31's own printed evidence, and nothing is taken from ∗22 to ∗30 by analogy. The only analogies are those that PM direct: "Similar proof" at ·15 ·22 ·24, and the notice of p. 206 that propositions of ∗14 and ∗20 are quoted for classes and relations by the number of the original.

## 3. Local classes

Standard: CC-126, version 2.3.

| Class | Routes | |
|---|---|---|
| EXACT | 9 | on lines ∗31·101 ·23 ·32; on references ·11 ·111 ·17 ·18 ·5 ·52 |
| EXACT-ANALOGUE | 2 | ·13 (∗14·21 for a relation), ·24 ("Similar proof" to ·23) |
| PARTIAL | 14 | lines ·12 ·14 ·16 ·21 ·33 ·34 ·51; "Similar proof" ·15 ·22; references ·1 ·131 ·132 ·4 ·41 |

**CnvʻP for a relation: ∗31·131 ·132 ·14 ·15 ·16 ·21 ·22 ·33 ·34 ·41 ·51.** ∗31·12 gives P̆ = CnvʻP. To pass from there to x(CnvʻP)y, or from (1) to Cnvʻ(P ∩̇ Q) = … by ∗21·43, a description must take the place of a relation letter. For classes PM prove this as ∗20·57 and for relations as **∗21·57**. In ∗31 it is never cited.
- The notice that lets ∗20·57 go is on p. 257. It speaks of what follows it, and does not reach back to ∗31.
- In Lean it is one lemma, `iota_put`, and every use of it can be found.
- **The strongest evidence the other way is on p. 247**, on ∗30·18, E! Rʻy : (z) . φz :⊃. φ(Rʻy). PM say that, if Rʻy exists, its being an incomplete symbol "does not prevent its being substituted as a value of z whenever we have (z).φz, or an assertion of the propositional function φz". That is a rule about putting descriptions for variables, it is printed before ∗31, and by p. 206 it may be read of relations. Codex pointed to it.
- **We do not take it as enough**, for two reasons. (1) It asks that the description exist. For CnvʻP that is ∗31·13, which only ∗31·132 cites. (2) It puts the description into φ as a whole. In ∗31 each "CnvʻP" has the smallest scope, inside an equivalence, a product or a negation. At ∗31·131, ∗21·43 with CnvʻP for the scope of the whole is not yet the line with "P̆ = CnvʻP" and "x(CnvʻP)y" eliminated apart. That is the work of `isCnv`, `iota_put` and `put_43'`. Standard 2.3 has no class of permitted steps for it.
- **∗32 has evidence of practice.** At ∗32·23 and ·231 PM cite ∗21·57 for the description sgʻR, and at ∗32·24, just after, they put the same kind of description for a relation without it (`handover/star32/ROUTES.md`, in PR #234). So they held ∗21·57 to be what is needed, and sometimes left it out. That gives no leave to, and Codex agrees that it changes nothing here.
- If a later ruling allows it, with existence and scope shown at each use, ∗31·131 ·16 ·21 ·33 would be EXACT and ·22 EXACT-ANALOGUE: 13, 3 and 9 in all. ∗31·132 ·14 ·15 ·34 ·41 ·51 would stay PARTIAL on their other grounds.

**A change of scope: ∗31·1 ·12 ·132.** ∗21·3, for a relation of relations, gives "xQy .≡ₓ,ᵧ. yPx" with the whole expression for the scope of Q and of P. The print has each with the smallest scope. If Q and P are any relations, that takes **∗12·11** (`cnv_scope`). At ∗31·12 the same happens when P̆ is put into ∗30·31, and at ∗31·132 when Q is put into ∗30·4. This is the ground on which ∗20·25 is PARTIAL. If the letters stood for predicative functions only, ∗31·1 would be EXACT-ANALOGUE.

**The other uncited steps.**
- *∗31·4*: **∗11·2**. ∗31·11 and ∗11·33 give "yP̆x .⊃. yQ̆x" for all x and y, and P̆ ⋐ Q̆ has the variables in the other order. PM cite ∗11·2 for the same step at ·23 and ·32. An exchange of quantifiers is not tacit (standard §4.1).
- *∗31·34*: **∗21·22 with ∗21·21, or ∗21·18**, where Q is put for (Q̆)˘ beside "=" (`cEq2`), and **∗21·21** at the end. The lines arrive at P̆ = Q, and the proposition has Q = P̆.
- *∗31·41 ·51*: **∗21·18**, to put a relation for an equal one, beside "⋐" and in "fP".
- *∗31·51*: **∗21·17**, which rests on ∗12·11, where "∗10·1" puts P̆ for the apparent variable P.
- *∗31·14 ·15*: **∗21·2**. See the next point.

**∗21·33 and "∗21·35".**
- At *∗31·16* the page has "∗21·35" in the 2nd and 4th lines. PM correct both to **∗23·35** in "Additional errata to Volume I" (Vol. II, 1912). The route is marked author-corrected, and is not classed lower for it (standard §4.7, itself provisional).
- At *∗31·14* the page has "∗21·33" twice. The errata say nothing of it. ∗23·33 would be the direct reference, so one may suspect the same slip. **That is a conjecture and not a finding**: ∗21·33 as printed does the work, with (∗23·02), if ∗21·2 is added (`by_21_33`), and our proof goes that way.

**∗31·52** uses ∗10·01 for ∼f. In our calculus (∃P) is primitive and ∗10·01 a proved equivalence (`ex_not`). Standard §5.1 allows it, as at ∗20·6.

No printed citation is left unused. `CONCORDANCE.csv` shows where each comes in.

## 4. Inherited classes

| | |
|---|---|
| EXACT, inherit PARTIAL | **7**: ∗31·101 ·111 ·17 ·23 ·32 ·5 ·52 |
| EXACT, inherit EXACT-ANALOGUE | 2: ∗31·11 ·18, from ∗21·3 |
| EXACT-ANALOGUE, inherit PARTIAL | 2: ∗31·13 ·24 |
| PARTIAL, inherit PARTIAL | 12 |
| PARTIAL, inherit EXACT-ANALOGUE | 2: ∗31·1 ·4 |

**The four readings give the same class for every route.** They differ in the sources at ∗31·16 ·21 ·22 ·23 ·24 ·5, which go back to ∗23 or ∗25: by the printed citations these reach ∗20·13, through the models in ∗22 and ∗24, and by the substituted citations they do not. At ·23 ·24 ·5 the substituted citations bring in ∗21·13 and ∗21·14 instead. Omitted references change nothing.
The figures are worked out with `build_graph.py` of PR #230 (commit 0de895b) over the audits of ∗14 and ∗20 to ∗30, and its own check finds no difference from these tables. At ·15 ·22 ·24 the table follows the proposition that "Similar proof" points to. Following ∗25·104 ·14 at ·22 and ∗25·15 at ·24 as well changes no class and no source.

**∗1 to ∗13 have no classes, and count for nothing.** All 25 routes go back to some of them, from 4 numbers to 25. `UNAUDITED-DEPENDENCIES.csv` names them.

## 5. Derivability

| What is enough | Routes | |
|---|---|---|
| strict comprehension | 9 | ∗31·11 ·17 ·18 ·4, and by proofs of ours ·23 ·41 ·5 ·51 ·52 |
| comprehension by order | 2 | ∗31·21 ·22 |
| ∗12·1 and ∗12·11; or comprehension by order, if the letters stand for predicative functions | 14 | the rest |

- **∗12·11 at P cannot be spared at ∗31·1 ·111 ·12 ·13 ·24 ·32 ·33 ·34.** Each has an instance that gives it back. For a function of two individuals of order 2 or more, none of these is derivable by any comprehension here, with ∗12·1 if wanted (`star31_not_free`). The reason is short: "Q Cnv P" already says that P has a predicative equivalent (`cnv_needs`). "The converse of any relation exists" thus holds, in this reading, of any relation only by ∗12·11.
- **That there is such a relation as Cnv** is needed at ∗31·1 ·111 to ·16 ·21 ·22 ·33 (`need_rel`). It is ∗21·703 at "xQy .≡ₓ,ᵧ. yPx". That expression has apparent variables, so it is not a case of strict comprehension.
- **P̆ asks for less than CnvʻP.** "yPx" always has a predicative equivalent by strict comprehension (`conv11_strict`), in our reading of xPy. So (P̆)˘ = P comes without Cnv (`f31_33`). That is not the same as from strict comprehension alone: **`f31_33` keeps the hypothesis `[RdC Ax P]`**, which is ∗12·11 at P.

## 6. Open questions, for Jack and Codex

1. **CnvʻP for a relation without ∗21·57.** Is p. 247 on ∗30·18 (§3) to be taken as leave for it? Codex and we say not under the present standard; neither found a better passage. It decides ∗31·131 ·16 ·21 ·22 ·33. The class stands until there is a ruling.
2. **Relation letters in propositions quoted one type up** (∗31·1 ·12 ·132): may they stand for any relation without a further reference? We say no, after ∗20·25.
3. **A second reader for pp. 251–254.** I read them once, on one copy. Codex compared the statements and proofs with the transcription only.
4. *Closed.* On 30 December this page asked whether the work may go on beyond ∗31. ∗32 was taken up afterwards, in PR #234.

## 7. Not shown

- Whether ∗31·101 ·131 ·132 ·14 ·15 ·16 need ∗12·11 at their letters.
- Whether strict comprehension gives the existence of Cnv.
- What PM say in the text only: that the converse of identity is identity, and of diversity, diversity (p. 251). ∗31 gives it no number.
- Everything carried forward from below: the calculi of `Research/M3` are experimental reconstructions of PM's, ∗14·3 is UNRESOLVED (no route of ∗31 goes back to it), and ∗1 to ∗13 are not classed.

## 8. Checks

148 theorems. Axioms: 10 none, 38 `propext` and `Quot.sound`, 100 `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.

## 9. What Codex's review changed

Codex reviewed commit de57673 on 30 December (`star31-review-reply.md` in the project's files). **No class, inherited figure, statement or proof changed.** I checked each point before I took it up.

| Point | Correction |
|---|---|
| ∗31·34 | the congruence at the third line was missing: ∗21·22 with ∗21·21, or ∗21·18. It is in the Lean proof as `cEq2` |
| ∗31·14 ·15 | ∗21·33 gives the line for all x and y. The four places where PM take one case are now in `TACIT-STEPS.csv`, as T3-03 |
| ∗31·23 ·4, and ·24 by its model | ∗11·33 is cited, so only ∗11·11 is tacit: T3-01, where the table had T3-07 |
| CnvʻP and ∗21·57 | p. 247 is recorded, with the reasons why it is not taken as enough (§3) |
| `f31_33` | its hypothesis is stated (§5) |
| `RelFn` | all that it asks is stated (`SPECIFICATION.md` §4) |
| ∗31·16 | the transcription is mixed (`SPECIFICATION.md` §1) |

In `Star31.lean` five comments now name every uncited step. No line of proof is changed.

Later on 30 December the evidence of ∗32·23 to ·24 was added to §3, and the wording about the state of the work was dated. The opening comments of the two Lean files changed with it, and no theorem.
