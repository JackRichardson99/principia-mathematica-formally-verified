# The routes of ∗14, ∗20 and ∗21 under the approved standard

26 December 2026 · Claude (AI-assisted). Standard: `STANDARD.md`, version 2.2. **Provisional**. (On 26 December: "every class here awaits review".) Codex has since reviewed a part, §13; it did not go through all 150 routes, read the pages or run Lean.
Lean checks the proofs and the lemmas named. It does not check a class.

127 routes were gone through one by one: the 102 of PR #186 (audited before in PR #200) and the 25 of PR #189 (sixteen once called exact, nine in part;
audited before in PR #193). The records of #193 and #200 are not changed. Two more numbers were audited later (§8), and then the last twenty-one (§9). They are not in the figures of §§1 to 6.

## 1. Result

| Local class | the 102 | the 25 | all |
|---|---|---|---|
| EXACT | 74 | 4 | 78 |
| EXACT-ANALOGUE | 9 | 5 | 14 |
| RECONSTRUCTED | 7 | 7 | 14 |
| PARTIAL | 12 | 9 | 21 |

**No local class changes.** Every uncited quantifier step on which an EXACT or EXACT-ANALOGUE route rests meets the five
conditions of T3, with T3.1 (§5). There are 83 such steps, in 56 routes. `TACIT-STEPS.csv` has a row for each.

What is new is the inherited class. Of the 78 that are EXACT by themselves, 41 rest on nothing weaker among the audited routes.
35 rest somewhere on a PARTIAL one and 2 on a RECONSTRUCTED one. Nearly all of the 35 come from three places:
∗14·202 (∗13·16 not cited), ∗20·13 and ∗20·14 (∗11·55 and ∗13·16 not cited; see `STAR20-13-14.md`), with their analogues in ∗21. "41" counts what has been audited:
the numbers of ∗14, ∗20 and ∗21 that have not been are named in the column "inherits", and ∗9 to ∗13 have no classes at all.

## 2. Corrections to PR #200

Found on going through the steps again. None changes a class.

| Route | What #200 said | What is so |
|---|---|---|
| ∗14·18 | no T3 step; EXACT also without T3 | ∗10·35 has its constant factor first, and PM print it last. That is T3-09 |
| ∗14·16 | no T3 step | line (2) replaces φx by x = b under two quantifiers, as ∗14·15 does |
| ∗14·112 | no T3 step | three factors are regrouped under "(∃b, c)" |
| ∗20·11 | T3 in line 1 | in line 2 also: ∗4·36 is used under "(φ)" |
| ∗20·12, ∗21·12 | T3 by ∗10·28 alone | "≡ₓ" of ∗12·1 is also turned round, ∗10·32 |
| ∗20·3, ∗21·3 | T3 in lines 1 and 3 | in line 4 also: the order of factors for ∗10·35 |
| ∗14·171 | ∗10·27·281 | also ∗10·11·23: "(∃χ)" of ∗12·1 has to go |

So #200's figure "35 EXACT if T3 is not allowed" should be 34, and its "44 turn on T3" should be 47.

Some Lean lines had been drawn from ∗10·301, which is not on the list, where ∗10·271 is what the print needs. The new
theorems `p20_11_all`, `p20_31_std` and `p20_33_std` go by ∗10·271. `p20_1_turned`, `p20_703_turned` and `line4_turned`
do the turning of "≡ₓ" that PM print and that Lean had passed over by keeping the other order.

## 3. ∗20·51: the unstated ∗10·271

Line 1 as printed is, for a real variable ψ, A(ψ) .≡. B(ψ), where A(ψ) is "(ιx)(φx) ∈ ẑ(ψ!z) .≡. b ∈ ẑ(ψ!z)" and B(ψ) is "ψ!(ιx)(φx) .≡. ψ!b".
Line 2 as printed is (ψ) . A(ψ) .≡. (ψ) . B(ψ), and PM cite ∗10·11 for it.

1. *Determined.* ∗10·11 gives (ψ) . A(ψ) ≡ B(ψ) and nothing more. The printed line has "≡" between two generalized sides.
   A and B are both in print. What leads from the one to the other is ∗10·271. PM cite the two together, for just this step, in the proof of ∗10·29 (p. 150).
2. *Side conditions.* A and B are typed with ψ the one bound variable, and b and φ do not contain it. They are hypotheses of `all_iff`.
3. *No existence.* ∗10·271 holds in an empty domain (`T3_07`).
4. *No premiss.* `all_iff` has none. ∗12·1 comes in only at the next line, with ∗14·17, which is cited.
5. *Named.* ∗10·11·271, T3-07, `all_iff`, in `p20_51b`.

All five are met, so ∗20·51 stays EXACT. It inherits EXACT.

## 4. ∗20·701, ∗20·702, ∗21·701: why the exchange is forced

PM's direction for ∗20·701 is that the proof goes "as in ∗20·112, using ∗12·11 instead of ∗12·1". So three things are fixed.

- *The start* is ∗12·11 at f(φ!ẑ, x), with "≡_{φ,x}". By ∗11·01 that is (φ) : (x).
- *The one step* is that of ∗20·112, which is ∗20·111. Its hypothesis is "f(φ!ẑ) .≡_φ. g(φ!ẑ)" for functions of φ *alone*. Here f and g have x as well. So ∗20·111 can be applied only
  for a fixed x, and what it needs is (x) : (φ). ∗20·111 is not a line for each φ: it generalizes on φ inside, since f{ẑ(φ!z)} has
  a "(∃ψ)" over all functions with the same extension as φ!ẑ. So the hypothesis must hold for every φ at once, for that x.
- *The end* is printed with "≡_{φ,x}", which is (φ) : (x) again.

(φ) : (x) to (x) : (φ), and back, is ∗11·2 twice. No order of the directed steps does without them. For ∗20·702 the start is f(x, φ!ẑ), with "≡_{x,φ}". That *is* (x) : (φ), so
∗20·111 applies at once. The end is printed "≡_{φ,x}", so there is one exchange and not two. ∗21·701 is ∗20·701 over again.

In Lean each exchange stands by itself. `p20_111_under` is ∗20·111 under "(x)", with x outside. `forced_701` is `cite11_07`,
that, `cite11_07`. `forced_702` has it once. `p20_701_std` and `p20_702_std` are the propositions. The exchanges are in
`EXCHANGES.csv`, one row for each. That no other route within PM's direction does it is an argument, given here, and not a theorem.

These routes stay EXACT-ANALOGUE. ∗21·702 has the same exchange and stays RECONSTRUCTED, for its statement is emended (E3).
**No other exchange is excused**: ∗20·4, ∗21·4 and ∗20·59 use ∗11·23 with no direction that forces it, and stay PARTIAL.

## 5. Adjacent printed expressions: settled by T3.1

Version 2.1 left open whether a bracket of references can fix a step. T3.1 (`STANDARD.md` §4.3) says that it can: the propositions cited, in the case the print
needs, and the proposition proved are the endpoints. So these 27 keep their classes, provisionally. They are the ones whose uncited steps rest on
references or on another demonstration, and not on lines of their own:

- EXACT (20): ∗14·171 ∗14·205 ∗20·12 ∗20·16 ∗20·17 ∗20·31 ∗20·32 ∗20·35 ∗21·11 ∗21·112 ∗21·12 ∗21·151 ∗21·16 ∗21·17 ∗21·2 ∗21·31 ∗21·32 ∗21·33 ∗21·42 ∗21·43
- EXACT-ANALOGUE (7): ∗14·33 ∗14·331 ∗14·332 ∗20·701 ∗20·702 ∗21·3 ∗21·701

The column "determined_by" says for each step what supplies the endpoints. In ∗21·11, ·111 and ·3 it is the lines of ∗20, by the general analogy of p. 212.
∗14·171 is there for its line (1) alone.

## 6. Every class, before and after

The column "class_before" of `ROUTE-CLASSES.csv` has the class of #200 or #193 beside the local class now. They are the same in all 127 rows. The classes of #193
and #200 were given under version 1, in which T3 was open-ended; so the same word now says more. The words of PR #186 and #189 ("exact", "in part") keep their old meaning in their own files.

A citation that a definition makes empty is no longer listed among the citations used, but under "discharged_by_definition", with the Lean check. This
concerns ∗14·1, ∗14·101, ∗14·11, ∗20·1, ∗21·1, ∗20·02 and ∗20·07 with their analogues, and ∗4·2 where it stands only for such an identity.

## 7. Files

`STANDARD.md`, `T3-RULES.csv`, `ROUTE-CLASSES.csv` (127), `TACIT-STEPS.csv` (83), `EXCHANGES.csv` (6), `DISCHARGED.csv` (10), `CONCORDANCE.csv` (302 lines: those of #200 and #193
joined, 18 with new Lean names, and a column for the tacit rules), `VERIFIED-DECLARATIONS.csv` (47). Lean: `Research/M3/FidelityStandard.lean` and `Star20Thirteen.lean`.
`STAR20-13-14.md` is the reconstruction of ∗20·13 and ∗20·14, with every row of these tables that it changed.
Emendations are where they were: `../cc-126/EMENDATIONS.csv` and `../audit-186/EMENDATIONS.csv`.
`scripts/check_fidelity_tables.py` checks that each step names a rule and a Lean lemma that is in the theorem named, and works out the inherited classes
again from the citations.

## 8. Two numbers added: ∗14·111 and ∗20·6

They were the last unaudited numbers of ∗14, ∗20 and ∗21 behind an EXACT route in the dependency graph. `ROUTE-CLASSES.csv` has 129 rows with them, and `CONCORDANCE.csv` 309. No Lean file is changed.
Provisional like the rest.

**∗14·111 (p. 184) is PARTIAL.** Every line is followed. ∗11·55, which is cited, takes "(∃c) :. … (∃b)" to "(∃c, b)". The last line and the proposition have "(∃b, c)". That is ∗11·23, which is not cited, and
an exchange is not tacit (`STANDARD.md` §4.1). `cc-120` had noted this already. The last line has the misprint E1 besides.

**∗20·6 (p. 206) is EXACT, on one reading that should be looked at.** The page was read in the Michigan copy. It has three lines, each by a definition: (∗20·071), (∗10·01), (∗20·07). The first and the last are one formula in Lean. The middle one is not:
in PM (∃x) is defined by ∗10·01, and in our calculus it is primitive, so that ∗10·01 is an equivalence with a proof. The proof uses it where PM cite it, with no further premiss.
We count that as following the print, since what is primitive belongs to the calculus and not to the route, as with ∗11·07 in ∗20·633. If a reviewer holds that a definition of PM has to be a definition in Lean, ∗20·6 is not EXACT.
No other route in the table cites ∗20·6.

| Route | Column | Before | Now | Why |
|---|---|---|---|---|
| ∗14·112 | inherited_class | EXACT | PARTIAL | ∗14·111 |
| ∗14·113 | inherited_class | RECONSTRUCTED | PARTIAL | ∗14·111 |
| ∗14·145 | inherited_class | EXACT | PARTIAL | ∗14·111 |
| ∗21·633 | inherited_class | none | RECONSTRUCTED | a correction: PM have "Proof as in ∗20·633", and the column had ∗11·07 in its place |

No local class given before changes. ∗14·112 keeps its own: following the pattern for it leads straight to "(∃b, c)", with nothing to exchange.

| | the 127 | with the two |
|---|---|---|
| EXACT | 78 | 79 |
| EXACT-ANALOGUE | 14 | 14 |
| RECONSTRUCTED | 14 | 14 |
| PARTIAL | 21 | 22 |
| EXACT, and nothing weaker behind it | 41 | 42 |
| EXACT, and PARTIAL somewhere behind it | 35 | 36 |
| EXACT, and RECONSTRUCTED at worst | 2 | 1 |

## 9. The last twenty-one numbers

27 December 2026. These are the propositions of ∗14, ∗20 and ∗21 that the dependency graph (PR #214) still listed as unaudited. With them every proposition that a route in the table rests on in those three chapters has a class.
`ROUTE-CLASSES.csv` has 150 rows, `CONCORDANCE.csv` 407, `TACIT-STEPS.csv` 95. New Lean: `Research/M3/Star14AuditedB.lean` and `Star20AuditedC.lean`. Provisional like the rest.
Read in the Michigan copy for this: pp. 185, 186, 187, 190, 194, 202, 203, 205, 209, 214. Not read in an image: pp. 189, 204, 208, 215, 216.

| Class | Numbers | |
|---|---|---|
| EXACT | ∗14·123, ·124, ·131; ∗20·191, ·53, ·54, ·71; ∗21·191, ·53, ·54 | 10 |
| EXACT-ANALOGUE | ∗21·6, ·71 | 2 |
| RECONSTRUCTED | ∗14·203; ∗20·81 | 2 |
| PARTIAL | ∗14·14, ·144, ·32; ∗20·19, ·25; ∗21·19 | 6 |
| UNRESOLVED | ∗14·3 | 1 |

**Why the six are PARTIAL.**

| Route | What is not cited | Where |
|---|---|---|
| ∗14·14 | ∗13·16 | ∗13·13 wants b = a, and the hypothesis has a = b |
| ∗14·144 | ∗13·16, twice | second line, by ∗13·195 |
| ∗14·32 | ∗14·21, twice | the references give ⊃ and the proposition has ≡ |
| ∗20·19 | ∗11·54 | line (5). Line (4) has "(∃φ, θ)", and ∗12·1 gives (∃φ) and (∃θ) one at a time |
| ∗20·25 | a change of scope by ∗12·1, as at ∗20·55 | first line: "∗10·1" puts ẑ(φz) for α |
| ∗21·19 | ∗12·11 and ∗11·54 | for the way back. The references are not those of ∗20·19. That this route cannot do without them is argued here, not proved |

**Emendations** (`EMENDATIONS.csv`). ∗14·203 (p. 190) prints "∗10·1·28" where ∗10·11·28 is wanted (E10). ∗14·144 (p. 187) prints ∗11·42 where ∗11·34 is wanted (E11).
At ∗20·81 PM cite ∗10·121 and ∗10·13 for a point about significance that has no formula; we supply one, in PM's own sense as they explain it on p. 209 (E12).

**Questions for a reviewer.**

1. **∗14·3 is UNRESOLVED.** PM bind the propositions p and q there, and say after the proof that this they "cannot do legitimately" without the hierarchy of propositions (p. 194). So the text does not settle what p, q and f range over.
   `p14_3` follows every line with f a truth-function; on that reading the class would be RECONSTRUCTED. No route in the table cites ∗14·3.
2. **∗20·53 and ∗20·54 (and ∗21·53, ·54) are EXACT with α read as ẑ(φ!z)**, which is how PM themselves read a real variable α at ∗20·61. If α is any class ẑ(φz), "∗10·1" is ∗20·17 and the first line of ∗20·53 is as at ∗20·25: ∗20·53 and ∗21·53 would be PARTIAL. For ∗20·54 and ∗21·54 the question is the same at ∗10·24.
3. **∗21·6 depends on an open decision**: whether ∗10·01, a definition in PM, may be a proved equivalence in Lean (§8). If not, ∗21·6 is no more EXACT-ANALOGUE than ∗20·6 is EXACT.
4. **∗20·81 against ∗20·631.** Both cite ∗10·121. In ∗20·631, which is PARTIAL, our proof makes no use of it; here it makes the use that PM describe.

**What changes in rows given before.** No local class and no inherited class. The nine rows that named ∗14·203, ∗20·54 or ∗21·54 as unaudited (∗14·241; ∗20·55 to ·58; ∗21·55 to ·58) no longer do, and stay PARTIAL as they were.

| | the 129 | with the 21 |
|---|---|---|
| EXACT | 79 | 89 |
| EXACT-ANALOGUE | 14 | 16 |
| RECONSTRUCTED | 14 | 16 |
| PARTIAL | 22 | 28 |
| UNRESOLVED | 0 | 1 |
| EXACT, and nothing weaker behind it | 42 | 45 |
| EXACT, and PARTIAL somewhere behind it | 36 | 43 |
| EXACT, and RECONSTRUCTED at worst | 1 | 1 |

"Nothing weaker behind it" is counted within ∗14, ∗20 and ∗21. ∗9 to ∗13 still have no classes.

## 10. The questions of §§8 and 9, decided

28 December 2026. Jack relayed Codex's directions (`STANDARD.md` §§4.5, 5.1). They answer questions 1 to 3 of §9 and the question on ∗20·6 in §8. Those sections are left as they were written.

| Question | Decision | Class before | Class now | Record |
|---|---|---|---|---|
| ∗14·3 | stays UNRESOLVED; the restricted reconstruction apart | UNRESOLVED | UNRESOLVED | `STAR14-3.md` |
| α at ∗20·53 ·54, R at ∗21·53 ·54 | the restricted reading is accepted; the other is kept apart | EXACT | EXACT | `ALTERNATIVE-READINGS.csv` |
| ∗10·01 at ∗20·6 | a proved equivalence is allowed | EXACT | EXACT | `DEFINITIONS-BY-EQUIVALENCE.csv` |
| the same at ∗21·6 | the same | EXACT-ANALOGUE | EXACT-ANALOGUE | the same |

**No local or inherited class changes, and no count.** In `ROUTE-CLASSES.csv` seven reasons are reworded, to say that the point is decided and where the alternative is, and two rows have one ground more (below). Question 4 of §9, ∗20·81 against ∗20·631, was not decided.

**Analogy with ∗21 (p. 212).** The numbers of ∗10 used for two variables in the routes of ∗21 were looked through again, since a missing counterpart in ∗11 is not authorized of itself. ∗10·32 at ∗21·21, ∗10·301 at ∗21·22 and ∗10·43 at ∗21·3 are printed there by PM
themselves. Two are not: ∗10·321 at ∗21·13 and ∗10·322 at ∗21·14 come from the lines of ∗20·13 and ∗20·14, and ∗11 has no counterpart of either. We had taken them by p. 212, and that is no longer enough.
Both routes are PARTIAL already, on ∗11·55 and ∗13·16. This is a third ground, and their column "uncited" now names it. `STAR20-13-14.md` §7 says of ∗10·321 what was held before.

**New Lean:** `Research/M3/DecidedReadings.lean`, four theorems. `def_10_01` is ∗10·01 for every formula, and `p20_6_by_def` gives ∗20·6 as a case of it. `p20_53_wide` and `p20_54_wide` show what ∗20·17 gives on the readings not adopted.

**E1 (∗14·111, p. 184).** Reported on the same day by the work on the printed pages (CC-186, CC-187), which will have its own record: the authors' "Additional errata to Volume I", in Volume II (1912), have for the last line 'for second "x = c" read "x = b"'. That confirms that x = c is printed twice. But the second
stands after ψ, so the authors' correction gives φ the c and ψ the b, and the proposition has it the other way. E1 changes the first, which is what the proposition needs. It is kept, and is ours and not theirs. ∗14·111 is PARTIAL either way.

## 11. Page 161 accepted, and T5

29 December 2026. Jack accepted p. 161 as authority for two-variable forms that ∗11 does not state, and relayed Codex's five conditions (`STANDARD.md` §4.6, version 2.3). In the 150 routes it concerns two, ∗21·13 (∗10·321) and ∗21·14 (∗10·322), which §10 had given a third ground for being PARTIAL.

| Condition | ∗10·321 at ∗21·13 | ∗10·322 at ∗21·14 |
|---|---|---|
| 1. identifiable | cited in the third line of ∗20·13 | cited in the last line of ∗20·14 |
| 2. structure | (x, y) for x, and nothing else | the same |
| 3. binding, scope, freshness, types | `xy_10_321`: (x) over (y), as ∗11·01; types predicative; unused variables by `Rich` | `xy_10_322`: the same |
| 4. derivable | `analogues21_pure`, without any further axiom | the same |
| 5. nothing concealed | the route draws no more from it than it says | the same |

The authority for the use is p. 212, where that for ∗23 is p. 226. So the third ground falls, and "uncited" no longer names the two. **Both routes stay PARTIAL,** on the uncited ∗11·55 and ∗13·16, by the decision of 26 December. No class and no count of the 150 routes changes.
In ∗23 five routes go back to EXACT-ANALOGUE (`../cc-167/ROUTES.md` §9, on `claude/star23-24-decisions-cc178`).

**New Lean:** `Research/M3/Analogues21.lean`, seven theorems: the two propositions for one variable as printed, for two, and for any list of arguments.

## 12. E1 and the authors' own correction

29 December 2026, decided by the project's coordinator under the authority that Jack delegated; Codex concurs; not adopted by Jack in Jack's own words, so provisional (§14): **E1 is kept, and recorded as departing from the authors' own errata.** ∗14·111 stays PARTIAL.

| Last line of the demonstration, p. 184 | after φ | after ψ |
|---|---|---|
| as printed | φx .≡ₓ. x = c | ψx .≡ₓ. x = c |
| "Additional errata to Volume I" (Volume II, 1912): 'for second "x = c" read "x = b"' | φx .≡ₓ. x = c | ψx .≡ₓ. x = **b** |
| E1 | φx .≡ₓ. x = **b** | ψx .≡ₓ. x = c |
| the proposition itself, and the line before | b | c |

The matrix is f(b, c), with b belonging to φ and c to ψ. The authors' correction exchanges the two; E1 agrees with the proposition. ∗14·112, "as in ∗14·111", carries E1, which is ours, and stays RECONSTRUCTED.

## 13. After Codex's review of the CC-190 package

29 December 2026. Codex read the records and selected Lean proofs of PR #227 and what it rests on, and wrote that it did not open the printed pages or run Lean. We reproduced each finding below before changing anything. **No local or inherited class changes, and no count.**

| Finding | Reproduced? | Done |
|---|---|---|
| T5 (3): a proved schema does not show that a substitution meets the side conditions | yes; the register spoke of the schema only | `STANDARD.md` §4.6; new column "condition_3_at_this_use" in `UNNUMBERED-ANALOGUES.csv` |
| ∗20·81 RECONSTRUCTED, ∗20·631 PARTIAL: keep both (§9, question 4) | yes: `p20_81_3` and `p20_81_lines` use the equality of types that `p20_81_type` proves; `g_631` puts typing evidence together again and uses no citation | both kept; Codex concurs with the classes as they were. For the status see §14 |
| ∗20·631: the citations should include ∗20·01 and ∗10·121 | yes, p. 207 read again | corrected, and marked as references in prose |
| "30 notices" is out of date | yes, once, in `CLAUDE-HANDOVER.md` | 35 |

Codex also concurred in what was decided provisionally, which does not adopt it (§14): E1 at ∗14·111 (§12), the rule on the authors' corrections (`STANDARD.md` §4.7), and the use of T5 through p. 212 for ∗21·13 and ∗21·14. That use was ours: the ruling as relayed named pp. 161 and 226.

**Two more of the same kind, found by comparing all of `CONCORDANCE.csv` with `ROUTE-CLASSES.csv`.** ∗20·632 lacked ∗10·122, which PM name in prose (p. 207). ∗14·27 lacked ∗10·23 and ∗14·11, which PM cite before "Prop" (p. 192). Neither changes a class: ∗14·11 is EXACT and rests on no other route.
`scripts/check_fidelity_tables.py` now compares the two tables. It leaves out routes "as in" another, whose lines are the model's, and definitions that PM put in round brackets, which come under T2.

## 14. Who decided what

29 December 2026, after Codex's second look, which found that §§12 and 13 and `STANDARD.md` §4.7 ran three things together. Its first review "supported those recommendations. It did not exercise Jack's authority." So they are kept apart here. **No class changes.**

| Question | Decided by | Codex | Adopted by Jack in Jack's own words |
|---|---|---|---|
| T5, on five conditions (`STANDARD.md` §4.6) | Jack, who chose p. 161 and relayed Codex's approval | approved it with the five conditions | **yes** |
| T5 through p. 212, at ∗21·13 and ∗21·14 (§11) | us, applying T5 | concurs | no |
| a correction by the authors does not of itself lower a class (`STANDARD.md` §4.7) | the coordinator, under the authority that Jack delegated on 29 December | concurs | no |
| E1 at ∗14·111 is kept (§12) | the same | concurs | no |
| ∗20·81 RECONSTRUCTED and ∗20·631 PARTIAL (§9, question 4) | us, on 27 December; left to Codex by the coordinator | concurs | no |
| T5 (3), that the instantiation is checked at each use | us, on Codex's advice | its proposal | no |

"No" means that Jack has not been asked, or has not said so, and not that Jack objects. What stands with "no" is in force as provisional, and Jack can undo it. The decisions on ∗23 are in `../cc-167/ROUTES.md` §12, on `claude/star23-24-decisions-cc178`.
