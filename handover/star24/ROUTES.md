# ∗24, the universal class, the null-class and the existence of classes: results and routes

27 December 2026 · Claude (AI-assisted) · provisional.
**Nothing here has been independently verified.** **Questions 1 and 2 of §5 were decided on 28 December 2026, as assumed here:** see §8. Base: `claude/project-thread-vzofuc` (PR #211), which is unchanged.

**Status, 30 December 2026.** Codex reviewed parts of these records on 29 December, twice: it read records and Lean text, and did not open the printed pages or run Lean. What this page says of branches, drafts and pull requests holds for the day it was written. Whether it has been merged is seen in the repository's history, and being merged settles no class and adopts no provisional decision.

## 1. Results

- **All 70 propositions of ∗24 are proved as printed, in printed order,** with the 3 definitions. No statement was emended, and none was strengthened or weakened.
- **No new primitive** was needed.
- **Provisional classes: 46 EXACT, 1 EXACT-ANALOGUE, 23 PARTIAL.** Of the 46, 41 inherit PARTIAL by the printed citations.
- **47 of the 70 follow from strict comprehension without any axiom of reducibility.** The other 23 need ∗12·1 at a letter, and fail for a letter where it fails.

| File | Contents |
|---|---|
| `SPECIFICATION.md` | pages, definitions, types, readings that are ours, premisses, limits |
| `STAR-24-INVENTORY.csv` | statements, citations, pages, slips of the transcription |
| `ROUTE-CLASSES.csv` | fidelity, one row for each proposition |
| `TACIT-STEPS.csv` | the uncited quantifier steps, by list T3-1.0 |
| `T4-STEPS.csv` | what is done by the references that PM say they leave out |
| `CONCORDANCE.csv` | the lines of the proofs as they stand in Lean, with the citation for each |
| `PREMISSES.csv` | where reducibility is used, and where it is needed |
| `VERIFIED-DECLARATIONS.csv` | the 237 theorems with their axioms |

In `Research/M3`: `Star24Kit.lean` (71 theorems, tools), `Star24.lean` (103, the propositions), `Star24Premisses.lean` (63).

## 2. Local classes

Standard: CC-126, version 2.2. "Lines" means that PM print a demonstration, "references" that they give only a bracket.

| Class | Routes | lines | references |
|---|---|---|---|
| EXACT | 46 | 26 | 20 |
| EXACT-ANALOGUE | 1 (∗24·63) | 1 | |
| PARTIAL | 23 | 17 | 6 |

**Why 23 are PARTIAL.** In each, all printed lines are proved in the printed order, by what is cited. But some step also needs a proposition that PM do not cite, and that no
notice of theirs covers.

| What is not cited | Routes |
|---|---|
| ∗13·16 | ∗24·37 |
| only ∗22·51 ·52 ·57 ·7, the commutative and associative laws | ∗24·23 ·24 ·34 ·35 ·36 ·4 ·401 ·411 ·431 ·432 ·45 ·47 ·48 ·481 ·49 ·491 ·492 ·494 (18) |
| these, and ∗24·23 or ·24 | ∗24·412 ·495 |
| ∗22·8, double negation | ∗24·493 |
| ∗20·2 | ∗24·101 |

- **∗24·37** has "x = y" where ∗13·191 has "y = x". By Jack's decision of 26 December an uncited ∗13·16 is substantive.
- **The 18 are a strict reading.** PM do cite ∗22·51 and ·57 in this number (∗24·33 ·4 ·431 ·432), so leaving them out elsewhere is an omission and not a rule. But they announce no such omission. See §5, question 2.
- **∗24·63** uses ∗13·191 for classes. PM say on p. 209 that this is allowed, and the standard calls that EXACT-ANALOGUE.
- **∗24·493** rests on ∗22·84 as emended (∪ for the printed ∨).

**Tacit steps.** 14 rows in `TACIT-STEPS.csv`, by T3-06, T3-07 and T3-09 only. No quantifiers are exchanged. An uncited ∗20·43 turns, joins or carries an equation between classes under T4.1, by explicit
lemmas (`eqTurn`, `eqJoin`, `carry` and those made from it). They use ∗20·43, ∗22·33·34·35 and T3 steps, and not ∗20·21·22 or ∗22·54·55.

## 3. Inherited classes

| Of the 46 EXACT | inherit PARTIAL | EXACT | nothing that has a class |
|---|---|---|---|
| by the printed citations | **41** | 3 | 2 |
| with the references PM say they leave out | **42** | 2 | 2 |

The five of the first row are ∗24·104 ·11 ·17 (EXACT) and ·5 ·58 (none). ∗24·17 is PARTIAL in the second row. ∗24·63 inherits PARTIAL in both. The sources are mostly ∗20·13 and ∗20·14, and also routes of ∗22 and ∗24 that are PARTIAL themselves;
the column "inherits" names them. So "EXACT" should not be said of ∗24 without "most inherit PARTIAL".
∗13·15 and ∗13·191 have no class yet, and are not counted.

## 4. Reducibility

| | Routes | |
|---|---|---|
| the route needs none at a letter | 31 | "Cal" alone |
| the route uses it at a letter, and another proof does without | 16 | `f24_102` and so on; these proofs are ours and not PM's |
| needed at a letter | 23 | `need_24_13` and so on give ∗12·1 back; `star24_not_free` shows that they fail |

"Cal" is what strict comprehension gives (`cal_1_strict`, `cal_2_strict`), or ∗12·1 (`cal_1`, `cal_2`). With ∗12·1 at expressions all 70 hold (`rdc_1`, `rdc_2`).

## 5. Open questions, for Jack and Codex

The classes depend on them. `ROUTE-CLASSES.csv` has a column for the first two.

1. **Do the notices of p. 221 reach ∗24?** PM say that references to ∗22·33·34·35 and ∗20·43 "will in future often be omitted", and state no end. T4.1 has "from each notice on". I took it that they do. If they end with ∗22,
   17 more become PARTIAL: 29 EXACT, 1 EXACT-ANALOGUE, 40 PARTIAL (column "class_if_notices_of_star22_end_there").
2. **Is an uncited commutative or associative law of ∗22 tacit?** I took it that it is not. If it is, 18 become EXACT: 64 EXACT, 1 EXACT-ANALOGUE, 5 PARTIAL (column "class_if_commutative_and_associative_laws_are_tacit").
3. **Which inherited figure to quote** (§3). This is open for ∗22 and ∗23 too (CC-170 handover, §6).
4. **A second reader for the pages.** I read pp. 231–240 once, on one copy.

## 6. Tried, and given up

- **To prove all 70 without ∗12·1 at letters.** 23 refuse (`star24_not_free`).
- **To follow ∗24·37 without ∗13·16.** ∗13·191 as printed gives "y = x". The page needs it turned round.
- **To read ∗24·24 so that ∗24·12 and ∗22·62 give it outright.** They give Λ ∪ α = α (`p24_24_0`). The page has α ∪ Λ = α.

## 7. Checks

237 theorems. Axioms: 6 none, 2 `propext`, 23 `propext` and `Quot.sound`, 206 also `Classical.choice`. No `sorry`, `admit` or new axiom, and no proof of an earlier pull request is changed.
`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory too. No check was removed or relaxed.

## 8. Decisions of 28 December 2026 (CC-172, CC-173)

Jack relayed Codex's directions. **No class of ∗24 changes, and no figure.**

1. **p. 221.** "Accept the p. 221 omission convention through ∗24 and subsequently, limited to the four expressly named propositions." So ∗22·33 ·34 ·35 and ∗20·43 may be left out in ∗24, and the 17 routes that turned on it keep their class. All 95 steps in `T4-STEPS.csv` were looked through:
   the derivations have those four and rules of list T3-1.0, and nothing else.
2. **Commutative and associative laws.** "Do not admit uncited commutativity and associativity as tacit steps without further textual authorization. Preserve the existing ∗24 classifications." The 18 routes stay PARTIAL.
   ∗22·51 and ·57 are cited in ∗24·33 ·4 ·431 ·432, after the notice, and never again after p. 236. No passage announces that. (`handover/omissions/CONVENTIONS.md` §4, on branch `claude/standard-decisions-cc172`.)

The columns "class_if_notices_of_star22_end_there" and "class_if_commutative_and_associative_laws_are_tacit" are kept as a record of the readings that were not adopted. They are not classes.

Later notices, on pp. 257 and 272, come after ∗24 and do not reach back to it. Question 3, which inherited figure to quote, was answered too: both, each with its scope. Question 4 is open.

## 9. A correction of 29 December 2026

14 rows of `T4-STEPS.csv` had "turned round and joined, as above" for their derivation and named no proposition, so a reader of the table, or the dependency graph, missed ∗20·43 there. At ∗24·14 ·15 ·45 ·47 ·481 it was the only sign of ∗20·43. Codex found it. The rows now name the propositions and rules, after the proofs of `cEq1` and `cEq2`, which turn round once and join twice. No class changes.
