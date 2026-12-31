# ∗25, the universal relation, the null relation and the existence of relations: results and routes (CC-181 to CC-184)

28 December 2026 · Claude (AI-assisted) · provisional.
**Nothing here has been independently verified.**

**Status, 30 December 2026.** Codex reviewed parts of these records on 29 December, twice: it read records and Lean text, and did not open the printed pages or run Lean. What this page says of branches, drafts and pull requests holds for the day it was written.
Whether it has been merged is seen in the repository's history, and being merged settles no class and adopts no provisional decision.

Base: `claude/star23-24-decisions-cc178` (PR #223, commit a7d79f2), which has ∗24 (PR #218) with the decisions of 28 and 29 December. Both are unchanged.

## 1. Results

- **∗25 is complete: 3 definitions and 70 propositions, all proved, in printed order.** 68 propositions are proved as printed. **∗25·37 and ∗25·412 are misprinted on p. 242, and false as printed.** They are proved as PM themselves correct them, in the
  "Additional errata to Volume I" of Vol. II (1912).
- **No route can be EXACT, because PM print no demonstration in ∗25.** Provisional classes: **47 EXACT-ANALOGUE, 23 PARTIAL.**
- **Of the 47, 42 inherit PARTIAL by the printed citations, and 43 when the references that PM say they omit are followed too.**
- **46 of the 70 follow from strict comprehension without any axiom of reducibility and without any other restriction. ∗25·37 does too when x and y are of the same order; the unrestricted ∗25·37 is open.** The other 23 have instances that are not derivable
  without ∗12·11. §5 says which instances, and in what calculus.
- **No new primitive** was needed.
- **∗25 is the last number before ∗30** (contents of Vol. I: ∗25 at p. 241, Section D at p. 244, ∗30 at p. 245). So CC-183 has no further number to take up.

The four questions are kept in four records, because a good answer to one says nothing about the others:

| Question | File |
|---|---|
| Is this what the page says? | `STATEMENT-FIDELITY.csv` (also the inventory) |
| Does the proof go as PM say it goes? | `LOCAL-FIDELITY.csv` |
| Does it rest on routes that do not? | `INHERITED-FIDELITY.csv` |
| Does it follow, and from what? | `DERIVABILITY.csv` |

| Other files | |
|---|---|
| `SPECIFICATION.md` | pages, misprints, definitions, types, premisses, readings that are ours, limits |
| `SUBSTITUTIONS.csv` | for each citation in ∗24, what takes its place in ∗25, and by what authority |
| `COUNTEREXAMPLES.csv` | the substitutions behind the 23 propositions that need ∗12·11 (§5) |
| `CONCORDANCE.csv`, `TACIT-STEPS.csv`, `T4-STEPS.csv` | the lines of the proofs, and the uncited steps, read for two variables |
| `ROUTE-CLASSES.csv` | the second to fourth records in one table, with the columns of ∗23, for the dependency graph. It adds nothing |
| `VERIFIED-DECLARATIONS.csv` | the 112 theorems with their axioms |

In `Research/M3`: `Star25.lean` (80 theorems, the propositions) and `Star25Premisses.lean` (32).

## 2. How a route is followed

PM say: "Proofs will not be given, as they proceed precisely as in ∗24" (p. 241). `Star24.lean` proves ∗24 line by line for any list of arguments. The proof of ∗25·N is that proof at two arguments, so it has the steps of ∗24·N and no others. Three are not mere instances:

- **∗25·313** is printed "R ∸ S = R", where ∗24·313 has "α = α − β". One step of the model, which turns the equation round, falls away.
- **∗25·37** is about x, y, z, w. It is proved in full, with ∗13·21, "the analogue, for two variables, of ∗13·191" (p. 180).
- **∗25·412** is the model with the misprint corrected.

Citations are replaced thus: ∗24·N by ∗25·N, ∗22·N by ∗23·N, ∗20·N by ∗21·N, ∗12·1 by ∗12·11, and ∗10 by the counterpart in ∗11. **Every proposition of ∗10 that ∗24 cites about x has a printed counterpart in ∗11,** so no route is PARTIAL on that account.

## 3. Local classes

Standard: CC-126, version 2.3. The basis is "as in" for every route.

| Class | Routes | |
|---|---|---|
| EXACT-ANALOGUE | 47 | the model is EXACT (46) or EXACT-ANALOGUE (∗24·63) |
| PARTIAL | 23 | the model is PARTIAL, and the same reference is wanting |

The 23 are ∗25·101 ·23 ·24 ·34 ·35 ·36 ·37 ·4 ·401 ·411 ·412 ·431 ·432 ·45 ·47 ·48 ·481 ·49 ·491 ·492 ·493 ·494 ·495. In most of them the uncited step is a commutative or associative law (∗23·51 ·52 ·57 ·7), which is not tacit by the decision of 28 December.

- **∗25·47 has a second gap, which its model has not.** ∗24·47 uses ∗22·45 as an equivalence. ∗23·45 is printed with ⊃ only (p. 227), and the converse is needed. It is derivable (`p23_45_lines`), but not printed. So a proof "precisely as in ∗24" needs the ≡ in ∗23·45. This speaks for a misprint there.
  PM's errata do not list it. ∗23·74 has the same gap, and is PARTIAL for it since 29 December.
- **∗25·37 and ∗25·412 are marked "author-corrected".** A correction by the authors in a printed list of errata does not of itself lower a class (`STANDARD.md` §4.7 on `claude/standard-decisions-cc172`, the coordinator's decision of 29 December, in which Codex concurs; provisional until Jack adopts it). The two are PARTIAL on account of their models.
- **T5 is not used.** No route of ∗25 itself needs a form for two variables that ∗11 does not state, so there is no table of such forms here.
- **p. 221.** ∗21·43 and ∗23·33 ·34 ·35 are left out only where the model leaves out ∗20·43 and ∗22·33 ·34 ·35. `T4-STEPS.csv` has each case.
- **Tacit steps.** 14, those of ∗24, by T3-06, T3-07 and T3-09. PM's page asks for each of them in the model, so the column "asked by" says "PM", as for ∗24. No quantifiers are exchanged.
- **∗25·313 has no T4.1.** Its model turns an equation round. ∗25·313 does not, and since 29 December its row no longer lists that step.

## 4. Inherited classes

| Of the 47 EXACT-ANALOGUE | inherit PARTIAL | do not |
|---|---|---|
| by the printed citations: from ∗25·N to ∗24·N (p. 241), and on through the numbers cited there | **42** | ∗25·104 ·11 ·17 ·5 ·58 |
| the same, and the references that PM say they omit (p. 221) | **43** | ∗25·104 ·11 ·5 ·58 |

Counted through the citations put for two variables, the figures are the same, 42 and 43 (columns "…_substituted"). The sources are mostly ∗20·13 and ∗20·14, or ∗21·13 and ∗21·14. The five routes of ∗23 that were PARTIAL on 28 December (∗23·351 ·45 ·551 ·59 ·73)
are EXACT-ANALOGUE again since 29 December, by T5 (pp. 161 and 226), and are no longer among the sources. No route of ∗25 goes back to ∗23·74, which is PARTIAL now, or to ∗23·81. None of these changes moved a class or a figure of ∗25.

**Two readings, not to be mixed.** "inherits_with_omitted" follows the *printed model*: ∗25·N to ∗24·N, and there ∗24's own citations and omissions. "…_substituted_with_omitted" follows the *substituted demonstration*, with the omissions carried over to ∗21 and ∗23. The classes agree in all but a few rows; the sources do not (∗25·14: ∗20·13 ∗20·14 by the first, ∗20·14 ∗21·13 ∗21·14 by the second).
A list that joins both, as the impact table of the dependency graph did on 29 December for 35 routes of ∗25, is a third reading and not either of these.

**Corrected on 29 December, on Codex's review (F1).** The columns "…_substituted" were computed with only PARTIAL and RECONSTRUCTED counted as weak, and with the transcription's citations for ∗20 and ∗21. Now they follow the recorded audits of ∗14, ∗20, ∗21 and ∗23, with every class in the order of §7 of the standard.
- ∗25·101 ·104 ·11 ·17 inherit EXACT-ANALOGUE and not EXACT, by the citations put for two variables; ∗25·104 and ·11 also with the omitted references.
- ∗20·13 was wrongly among the sources of 41 routes, and of 53 with the omitted references; ∗14·202 of 51 of these. They come from ∗20·14, ∗21·13 and ∗21·14, as the audit of ∗21 has it.
- The columns by the printed citations, and the figures 42 and 43, are as before.

The procedure now gives back every class *and every list of sources* recorded for ∗24, by both readings, and for ∗23 by the citations put for two variables.

∗1 to ∗13 have no classes, and count for nothing. Neither figure is about derivability.

## 5. Derivability

| | Routes | |
|---|---|---|
| the route needs no reducibility at a letter | 30 | |
| the same, but only if x and y are of the same order | 1 | ∗25·37; for other orders it is open |
| it does, and another proof does without | 16 | `f25_102` and so on; these proofs are ours and not PM's |
| instances fail without ∗12·11 | 23 | `star25_not_free` |

So 46 need no reducibility, given strict comprehension, and ∗25·37 is a case by itself.

**What is shown for the 23.** Each has an instance that is not derivable. In it the letter named in "shown_needed_at" is w, that is x̂ŷ f!(x,y), where f is a variable function *of two individuals* and of order 2 or more.
**What is put for the other letters is in `COUNTEREXAMPLES.csv`, for each of the 27 parts of `star25_not_free`** (∗25·32 ·4 ·47 ·494 are tested at two letters each). Mostly it is V̇, Λ̇, w again or any relation, but not always: at ∗25·47 for Q, R is P ⊍ w, and at ∗25·492, R is V̇ ∸ w.
Lean confirmed for each row that the proposition with these substitutions is the formula in `star25_not_free`.
It is not derivable in the family `Hist G c r ks`: any of the three modes of comprehension (none, strict, by order), with reducibility only for functions of *at most one argument* (`∀ i ∈ ks, i ≤ 1`), so with ∗12·1 but without ∗12·11. Nothing is shown here about letters on other types, about
functions f of the lowest order, or about systems outside this family.

**∗25·37 needs more than ∗24·37.** Besides ∗13·16, it needs "x = z .⊃: xSw .⊃. zSw", and the same in the other place. This is not a weakness of the proof: ∗25·37 for S and ∸S gives it back (`need_25_37`). Strict comprehension supplies it if x and y are of the same order (`p25_37_strict`), and
∗12·1 always (`p25_37_red`).

**The misprinted forms.** With "zRw", ∗25·37 fails for every R that exists, if S is Λ̇ (`star25_37_printed`). With "R ⋐ Q", ∗25·412 fails for every P that exists, if S is P, and Q and R are Λ̇ (`star25_412_printed`). For V̇ and Λ̇ the denials are derivable
(`star25_37_refuted`, `star25_412_refuted`).

## 6. Open questions, for Jack and Codex

The class of a statement that PM correct, and the note on ∗23·45, were settled on 29 December by the project's coordinator, to whom Jack had delegated it. Codex concurs. Jack has not adopted them in Jack's own words, so they are provisional (`handover/cc-167/ROUTES.md` §12).

1. **A second reader for pp. 241–243.** I read them once, on one copy.
2. *Closed.* On 29 December this page asked whether the work may go on to ∗30. It was taken up afterwards, in PR #229.

## 7. Not shown

- Whether ∗25·37 fails from strict comprehension alone when x and y are of different orders.
- For the 23, whether ∗12·11 is needed at *every* letter where the route uses it. The column "shown_needed_at" says at which it is.
- What the 46, and ∗25·37, need when comprehension is dropped as well.

## 8. Checks

The tables were made anew on 29 December after Codex's review; the statements and proofs in Lean are unchanged.

112 theorems. Axioms: 3 none, 7 `propext` and `Quot.sound`, 102 also `Classical.choice`. No `sorry`, `admit` or new axiom, and no earlier Lean file is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.
