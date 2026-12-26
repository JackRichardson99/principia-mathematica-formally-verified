# The routes of ∗14, ∗20 and ∗21 under the approved standard

26 December 2026 · Claude (AI-assisted). Standard: `STANDARD.md`, version 2.1. **Provisional**: every class here awaits review.
Lean checks the proofs and the lemmas named. It does not check a class.

127 routes were gone through one by one: the 102 of PR #186 (audited before in PR #200) and the 25 of PR #189 (sixteen once called exact, nine in part;
audited before in PR #193). The records of #193 and #200 are not changed.

## 1. Result

| Local class | the 102 | the 25 | all |
|---|---|---|---|
| EXACT | 74 | 4 | 78 |
| EXACT-ANALOGUE | 9 | 5 | 14 |
| RECONSTRUCTED | 7 | 7 | 14 |
| PARTIAL | 12 | 9 | 21 |

**No local class changes.** Every uncited quantifier step on which an EXACT or EXACT-ANALOGUE route rests meets the five
conditions of T3, as we read the first of them (§5). There are 83 such steps, in 56 routes. `TACIT-STEPS.csv` has a row for each.

What is new is the inherited class. Of the 78 that are EXACT by themselves, 41 rest on nothing weaker among the audited routes.
35 rest somewhere on a PARTIAL one and 2 on a RECONSTRUCTED one. Nearly all of the 35 come from three places:
∗14·202 (∗13·16 not cited), ∗20·13 and ∗20·14 (∗11·55 not cited), with their analogues in ∗21. "41" counts what has been audited:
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

## 5. Open: "adjacent printed expressions" where there are no lines

Condition 1 asks that the adjacent printed expressions determine the step. Where PM print a Dem., these are its lines. Many routes are only a
bracket of references. We have then taken the proposition cited and the proposition proved as the adjacent expressions; and, where PM direct to another
demonstration, or in ∗21, the lines of that one. PM say of ∗21 (p. 211) that its propositions "are exactly analogous to those of ∗20".

The column "determined_by" says which it is. If only printed lines of the route's own Dem. were to count, these 27 would become PARTIAL:

- EXACT (20): ∗14·171 ∗14·205 ∗20·12 ∗20·16 ∗20·17 ∗20·31 ∗20·32 ∗20·35 ∗21·11 ∗21·112 ∗21·12 ∗21·151 ∗21·16 ∗21·17 ∗21·2 ∗21·31 ∗21·32 ∗21·33 ∗21·42 ∗21·43
- EXACT-ANALOGUE (7): ∗14·33 ∗14·331 ∗14·332 ∗20·701 ∗20·702 ∗21·3 ∗21·701

∗14·171 is there for its line (1) alone. The approval allows "lines, references or analogous demonstration" as a basis of comparison, which is why
we read it so.

## 6. Every class, before and after

The column "class_before" of `ROUTE-CLASSES.csv` has the class of #200 or #193 beside the local class now. They are the same in all 127 rows. The classes of #193
and #200 were given under version 1, in which T3 was open-ended; so the same word now says more. The words of PR #186 and #189 ("exact", "in part") keep their old meaning in their own files.

A citation that a definition makes empty is no longer listed among the citations used, but under "discharged_by_definition", with the Lean check. This
concerns ∗14·1, ∗14·101, ∗14·11, ∗20·1, ∗21·1, ∗20·02 and ∗20·07 with their analogues, and ∗4·2 where it stands only for such an identity.

## 7. Files

`STANDARD.md`, `T3-RULES.csv`, `ROUTE-CLASSES.csv` (127), `TACIT-STEPS.csv` (83), `EXCHANGES.csv` (6), `DISCHARGED.csv` (10), `CONCORDANCE.csv` (302 lines: those of #200 and #193
joined, 18 with new Lean names, and a column for the tacit rules), `VERIFIED-DECLARATIONS.csv` (36). Lean: `Research/M3/FidelityStandard.lean`.
Emendations are where they were: `../cc-126/EMENDATIONS.csv` and `../audit-186/EMENDATIONS.csv`.
`scripts/check_fidelity_tables.py` checks that each step names a rule and a Lean lemma that is in the theorem named, and works out the inherited classes
again from the citations.
