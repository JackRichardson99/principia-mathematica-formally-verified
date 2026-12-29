# ∗30, descriptive functions: results and routes

29 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Base: `claude/project-thread-sygs6p` (PR #224, commit ee3bb33), which has ∗25; it is unchanged.
The project's coordinator started ∗30 on 29 December under the authority that Jack delegated, on Codex's six conditions. Jack has not approved ∗30 in his own words. Nothing beyond ∗30 is begun.

## 1. Results

- **∗30 is complete: 2 definitions and 31 propositions, all proved as printed, in printed order.** No misprint was found in a statement.
- **PM print a demonstration or references for every one.** Provisional local classes: **27 EXACT, 4 PARTIAL.** Of the 27, 3 are compared on printed lines (∗30·341 ·37 ·5) and 24 on references alone.
- **The 4 PARTIAL are ∗30·41 ·501 ·51 ·52.** Each needs a step that the print does not give (§3).
- **Of the 27, 15 inherit PARTIAL**, by the printed citations and equally with the omitted references. Quote "EXACT" for these only with "inherits PARTIAL" (§4).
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
| `TACIT-STEPS.csv` | the 14 uncited steps that the standard allows |
| `T4-STEPS.csv` | empty: no reference is left out under a notice of PM |
| `ROUTE-CLASSES.csv` | the second to fourth records in one table, for the dependency graph. It adds nothing |
| `VERIFIED-DECLARATIONS.csv` | the 123 theorems with their axioms |

In `Research/M3`: `Star30.lean` (98 theorems: the propositions, and the steps they need) and `Star30Premisses.lean` (25).

## 2. How a route is followed

Each proof begins from ∗30's own printed demonstration. Nothing is taken over from ∗22 to ∗25 by analogy, and PM direct none here, so neither EXACT-ANALOGUE nor T5 is used.
Most of ∗30 is ∗14 with xRy for φx: 18 of the 31 are one application of a proposition of ∗14.

## 3. Local classes

Standard: CC-126, version 2.3.

| Class | Routes | |
|---|---|---|
| EXACT | 27 | on lines ∗30·341 ·37 ·5; on references the other 24 |
| PARTIAL | 4 | ∗30·41 ·501 (lines), ·51 ·52 (references) |

**∗30·41.** Two things are wanting.
- *Line (2)* says that (y) . Rʻy = Sʻy gives x = Rʻy .≡. x = Sʻy, by "∗14·13·142". ∗14·142 gives ⊃. The converse needs Sʻy = Rʻy, and that is **∗14·131**, not cited. Then "[(1).∗30·4]" turns x = Sʻy into xSy. For that ∗30·4 needs E! Sʻy, and line (1) gives only E! Rʻy. It comes by ∗14·21 once ∗14·131 has turned the equation.
- *Line (3)* cites "∗10·11·27·35". ∗10·35 is about (∃x). What takes R = S into (y) is **∗10·33**.
- "∗14·13·142" may be a misprint for "∗14·131·142", and "·35" for "·33". ∗14·13 is not used. If both emendations were adopted, the route would be RECONSTRUCTED. They are ours, PM's lists of errata do not have them, and they are not used here.

**∗30·501.** The first line has "bP(Qʻz) : xP(Qʻz) .⊃ₓ. x = b", where "Qʻz" stands twice, each time with the smallest scope. The second line comes "[∗14·205]" from a single Qʻz whose scope is the whole. That the two agree is true, but it is a **change of the scope of a description**, which the standard does not count as tacit, and it is not cited.
Our proof (`scope_501`) goes by ∗14·242 at xPc. If one gave Qʻz the larger scope in the first line already, the gap would only move into the step before it.

**∗30·51** [∗30·501.∗13·195]. ∗30·501 gives (∃b',c) . c = Qʻz . b' = Pʻc . b = b'. For ∗13·195, "b = b'" must come out of (∃c), by **∗10·35** (or ∗11·55), and be turned round, by **∗13·16**. Uncited ∗13·16 and ∗11·55 are substantive by the decision of 26 December.

**∗30·52** [∗30·51.∗14·204]. ∗14·204 has "PʻQʻz = b", and ∗30·51 has "b = PʻQʻz". **∗14·13** is not cited.

Tacit steps are used in eight routes: T3-02 and T3-03 (∗30·35 ·36 ·41, and T3-03 at ·4), T3-04 and T3-08 (∗30·5), T3-09 (∗30·501 ·51 ·52). No two quantifiers are exchanged anywhere.

**Notices of omission.** P. 221 lets go only ∗22·33 ·34 ·35 and ∗20·43. No route of ∗30 omits any of them. ∗21·43 is not in that notice; ∗30 uses it at ·35 ·36 ·41 and cites it each time. The notices on pp. 257 and 272 are later than ∗30 and are not applied.

## 4. Inherited classes

| Of the 27 EXACT | Routes | |
|---|---|---|
| inherit PARTIAL | **15** | ∗30·12 ·13 ·14 ·141 ·142 ·16 ·17 ·3 ·31 ·33 ·341 ·35 ·36 ·4 ·42 |
| inherit RECONSTRUCTED | 1 | ∗30·21, from ∗14·203 |
| inherit EXACT | 10 | ∗30·11 ·15 ·18 ·19 ·2 ·22 ·32 ·34 ·37 ·5 |
| have nothing with a class behind them | 1 | ∗30·1 |

The four PARTIAL routes inherit PARTIAL as well. The sources are ∗14·202 (most), ∗14·111 (·16 ·17), ∗14·32 (·13), ∗14·241 (·4 ·41 ·42), ∗14·142 (·41 ·42), ∗20·14 ∗21·13 ∗21·14 through ∗21·43 (·35 ·36 ·41 ·42), and within ∗30 ·41 ·501 ·51.

**Four readings, one result.** The table gives the class and the sources by (1) the printed citations, (2) these and what PM announce they omit, (3) the substituted citations for ∗23 and ∗25, and (4) both. For ∗30 all four agree in class and in sources, because no route of ∗30 goes back to ∗23 or ∗25 and none omits a reference.
They were computed with `build_graph.py` of PR #220 (commit 1e34e7f) over the audits of ∗14 and ∗20 to ∗25, and its own check finds no difference from these tables. The graph itself does not yet hold ∗30.

**∗1 to ∗13 have no classes, and count for nothing.** ∗30 cites ∗4·2, ∗10·1 ·11 ·27 ·35, ∗13·12 ·15 ·195. The ten routes above are therefore not cleared; only nothing worse than EXACT *from ∗14 on* is known behind them.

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
- **∗21·43 brings ∗12·11 at R and S into the printed routes of ∗30·35 ·36 ·41 ·42.** Proofs of our own do without (`f30_35`, `f30_36`, `f30_41`, `f30_42`). In ·41 it is E! Rʻy that makes this possible: a relation that holds of something has a predicative equivalent already.
- **∗30·4 needs less than its route**: neither ∗13·16 nor ∗13·101 (`f30_4`).
- "x" and "y" here are the types of the arguments of R. For two individuals every condition on orders is met.

**Two remarks of PM, confirmed in the calculus.** They say that "we do not necessarily have Rʻy = (ιx)(xRy)" (p. 249): for Λ̇ the denial is derivable (`null_undescribed`). They say that in ∗30·37 the hypothesis E! is essential (p. 247): without it, it is refutable for Λ̇ (`need_E_37`).

**Two unnumbered propositions of p. 247**, E! Rʻy . y = Sʻw .⊃. Rʻy = RʻSʻw and E! RʻTʻv . Tʻv = Sʻw .⊃. RʻTʻv = RʻSʻw, are proved too (`p247_1`, `p247_2`). PM argue for them in the text from ∗30·37, ∗30·18 and ∗14·21; our proofs go another way. They have no class and are in none of the counts.

## 6. Open questions, for Jack and Codex

1. **The class of ∗30·501** turns on whether a change of the scope of a description inside a demonstration is substantive. By the standard as it is, it is.
2. **∗30·41**: are "∗14·13" and "∗10·35" to be recorded as misprints? It would change the class to RECONSTRUCTED.
3. **A second reader for pp. 245–250.** I read them once, on one copy. Another assistant has been asked for an independent inventory; it had not come when this was written.
4. **May the work go on beyond ∗30?** It is not authorized.

## 7. Not shown

- Whether the six propositions with a condition on orders fail from strict comprehension alone when the condition is not met. They are open, like ∗25·37.
- What the propositions need when comprehension is dropped as well.
- Everything carried forward from below: the calculi of `Research/M3` are experimental reconstructions of PM's, ∗14·3 is UNRESOLVED (no route of ∗30 goes back to it), and ∗1 to ∗13 are not classed.

## 8. Checks

123 theorems. Axioms: 20 none, 13 `propext` and `Quot.sound`, 90 `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.
