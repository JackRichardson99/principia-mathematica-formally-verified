# Two registers of omitted references: ∗13·16 and ∗11·55

26 December 2026 · Claude (AI-assisted). CC-148 and CC-149.
**Provisional**: not independently reviewed. It says what PM print. It changes no class and proposes no rule.
All the notices by which PM announce omissions are in `CONVENTIONS.md` (CC-188, 28 December 2026).

| File | What it lists |
|---|---|
| `IDENTITY-SYMMETRY.csv` | places where an equation is turned round, with the reference (∗13·16, ∗14·13, ∗14·131, ∗20·21, ∗21·21) or without it |
| `QUANTIFIER-STEPS.csv` | places where a factor passes an inner quantifier (∗11·55), or the order of two quantifiers changes (∗11·23), with the reference or without it |

Each row gives the printed expression before the step and the one after it. "Cited" means that the reference is printed at that step. "Uncited" means that the step, *with the references that are printed*, needs it as well.
Volume I from ∗13 to ∗97 was searched, first edition. §5 says how, and how far the result can be trusted.

## 1. Turning an equation round (CC-148)

| Part of the book | Cited | Uncited |
|---|---|---|
| ∗13 | 4 | 2 |
| ∗14 | 4 | 8 |
| ∗20, ∗21 | 7 | 11 |
| ∗22 to ∗43 | 4 | 5 |
| ∗50 to ∗56 | 9 | 20 |
| ∗60 to ∗97 | 0 | 25 |
| all | 28 | 71 |

1. **PM cite it and leave it out in the same parts of the book.** Up to p. 390 there are 28 places with the reference and 41 without. After p. 390 (∗55·43) we found none with it and 30 without.
   It begins in ∗13 itself: ∗13·192 needs ∗13·16 and does not have it, and the next proposition, ∗13·193, cites it twice.
2. **No passage says that it will be left out.** PM announce other omissions: ∗1·11 (p. 105), ∗4·22 (p. 123), the use of ∗10 for ∗11 (pp. 161–162), ∗20·43 among others (p. 221), ∗20·57 (p. 257), ∗36·11 (p. 291). For ∗13·16 and its analogues we found nothing of the kind.
3. **Most omissions are at ∗13·195 and its kin.** ∗13·195 is (∃y) . y = x . φy .≡. φx, with the letter that goes on the left. PM use it with that letter on the right 29 times, and say nothing. The others are at
∗13·13 (12), ∗14·15 (5), ∗13·191 (4), ∗20·54 (4), ∗21·54 (3), ∗13·196 (3), ∗13·21 or ·22 (3), ∗13·194 (2), and six single cases.
4. **They do keep the two orders apart when they state propositions.** ∗13·171 and ∗13·172 differ only in the order of their equations, and ∗13·16 is cited for each (p. 178).

**Not every uncited row is equally firm.** The column "other_way" tells them apart.

| Rows | What else would do |
|---|---|
| 36 | we found no other way with the printed reference: the reference to symmetry is missing |
| 18 | both letters are bound, so an exchange (∗11·23 or ∗11·2) and a change of letter would do instead. That is uncited too. ∗20·13 and ∗20·14 are of this kind |
| 14 | ∗13·12 in place of ∗13·13, or in one case each of ∗13·101 and ∗13·195, would need no turning. The missing reference may then be a loose number |
| 2 | ∗13·193 besides ∗13·194 (∗37·65, ∗71·19). That is a missing reference too, but not one to symmetry |
| 1 | ∗13·17 in place of ∗13·182 (∗92·14) |

**A further kind, not counted.** An equation can also be turned round in order to use a proposition that is not one of the rules of identity but states its equation the other way. PM give no reference there either:

| Place | Printed | As the cited proposition has it |
|---|---|---|
| ∗54·3, p. 378 | α − ι‘x = ι‘y, then ι‘x ∪ ι‘y = α | ∗51·22: ι‘y = α − ι‘x. ∗54·101: α = ι‘x ∪ ι‘y |
| ∗56·34, p. 402 | P = P ⊍ Q | ∗23·62: Q ⊍ P = P |
| ∗60·38, p. 408 | ι‘x = α | ∗52·1: α = ι‘x |
| ∗62·42, p. 417 | κ = κ − ι‘Λ | ∗22·621: κ ∩ −ι‘Λ = κ |
| ∗97·101, p. 656 | x = y | ∗97·1: y = x |
| ∗97·3, p. 660 | y = x, then x = y in (3) | ∗91·54: x = y |

These came to light when page 656 was read. A program then listed 263 pairs of adjacent lines where an equation with a single letter beside the sign comes or goes, and the list was read once.
Longer equations were not covered. There will be more of this kind, so the 71 is a lower bound for the omissions, while the 28 comes from reading every citation of these numbers.

**Side by side.**

- ∗54·26 (p. 377): ∗13·22 is used with x = z . y = w for z = x . w = y, uncited. In the next line ∗13·16 is cited for turning y ≠ x.
- ∗55·31 (p. 388): ∗13·16 is cited for turning x = z . y = w into z = x . w = y, the very step left out at ∗54·26 and ∗56·17.
- ∗50·2 cites ∗13·16. ∗50·16, ∗50·24, ∗50·4, ∗50·41 and ∗50·44, on pp. 350–353, need it and do not.
- ∗30·41 cites ∗14·13 beside ∗14·142. ∗37·69 (p. 308) has the same step with ∗14·142 alone.
- ∗32·41 and ∗51·57 cite ∗14·13 before a proposition about descriptions is used. ∗72·243, ·43, ·55, ·91 and ∗83·61 use ∗14·15 without it.

## 2. Passing a quantifier (CC-149)

| Transformation | Cited | Uncited |
|---|---|---|
| a factor passes an inner (∃) | 17 | 17 |
| the order of (∃) | 16 | 15 |
| a factor and the order | 8 | 0 |
| two independent factors | 12 | 1 |
| a factor passes an inner (x) | 16 | 4 |
| all steps | 69 | 37 |

The rules are ∗11·55 (once ∗10·35 in its place); ∗11·23, ·24 or ·2; ∗11·6, which does both; ∗11·54; and ∗11·62. The first three lines of that table, by part of the book:

| Part | Cited | Uncited |
|---|---|---|
| (∃), ∗13 | 1 | 0 |
| (∃), ∗14 | 3 | 1 |
| (∃), ∗20, ∗21 | 0 | 8 |
| (∃), ∗22 to ∗43 | 30 | 7 |
| (∃), ∗50 to ∗56 | 2 | 10 |
| (∃), ∗60 to ∗97 | 5 | 6 |

1. **∗11·55 itself is cited at 16 steps, and wanted at 17 others.** Of the 16, 13 come before p. 390, and of the 17, 11.
2. **The practice changes with the subject.** In the calculus of relations (∗33 to ∗43) the reference is usually given. In ∗20 and ∗21 it never is, and in ∗50 to ∗56 seldom.
3. **No passage says that it will be left out.** Of ∗11·54 and of ∗11·55 PM say "This proposition is very often used" (pp. 164–165). They do not say that the reference will be dropped.
4. **The nested form is not a second case.** "(∃x, y)" is by ∗11·03 the same as "(∃x) : (∃y)". A passage between those two alone is a definition, and is not in the register.
5. Three times ∗11·2, which is about (x, y), is cited for (∃x, y), where the number is ∗11·23: ∗14·131, ∗33·24, ∗34·51.

**Side by side.**

| The same step | With the reference | Without it |
|---|---|---|
| ∗37·105 is put in, and a factor passes | ∗37·65, p. 307: ∗37·105 . ∗11·55 | ∗93·36, p. 614: ∗37·105 |
| ∗13·195 removes the outer of two letters | ∗13·22, p. 180: ∗11·55. ∗71·52, p. 458: ∗11·23 | ∗56·14, ∗56·15, ∗56·19, pp. 398–399; ∗55·24, p. 387 |
| ∗10·5 keeps the inner letter only | ∗34·36, p. 273: ∗11·23 | ∗52·23, p. 365; ∗60·7, p. 411 |
| the product of products | ∗42·11, p. 337: ∗40·1 . ∗11·62 | ∗42·13, p. 338: ∗41·1 |
| the sum of sums | ∗42·1, p. 337: ∗11·6 | ∗42·12, p. 338: ∗40·11 |
| two descriptions, or two classes, are eliminated | ∗14·111, p. 184: ∗11·55 | ∗20·13, ∗20·14, p. 201: ∗20·1 |

In the last line ∗14·111 is itself not complete: "(∃c) :. … (∃b)" becomes "(∃b, c)", and ∗11·23 is not cited.

## 3. What this shows and what it does not

**It shows** that PM often leave both references out, that they give them for the same steps elsewhere, sometimes on the same page, and that they announce neither omission.

**It does not show** that they took ∗13·195 to cover both orders, or that they thought the steps too plain to mention, or that they overlooked them. A frequent omission fits all three. A count is not a convention.

**On the decisions.** Jack decided on 26 December 2026 that an uncited ∗13·16 stays substantive "unless an explicit historical convention authorizes its omission", and that an uncited ∗11·55 stays substantive.
We found no such convention in the text. The registers give the frequency, so that anyone who wants to argue from practice has the evidence for and against.

**Derivability is another matter.** That the steps are valid is not in question: ∗13·16 and ∗11·55 are theorems, and where these routes are in Lean the step is carried out with its rule. A register of omissions says nothing about what follows from what.

## 4. How it bears on the routes

- **In the 127 routes that had a class, nothing changes.** Every uncited row that belongs to one of them is at a route already PARTIAL, on the same ground. The script checks this.
- **∗14·111** has been audited since and is PARTIAL, on this ground (`../fidelity-standard/AUDIT.md` §8).
- **∗14·14 and ∗14·144** have been audited since and are PARTIAL, on the ground of their rows here (`../fidelity-standard/AUDIT.md` §9). For ∗14·14 it can still be asked whether ∗13·12 may stand for ∗13·13.
- **∗20·19** is PARTIAL too. Its row, line (5), was added on 27 December: ∗12·1 gives (∃φ) and (∃θ), and the line before has (∃φ, θ). It is the one place we have where ∗11·54 is wanted and not cited. The citations of ∗11·54 were read for this register; places without it were not searched for as such, so there may be more.
- ∗24·37, ∗33·45 and everything after is for whoever classifies those numbers. A row here is evidence and not a class.

## 5. Method and limits

1. **Text.** The Gutenberg transcription (no. 78050), Volume I to p. 666. Every row has been read on the page as well, in an image of the first edition (Wikimedia Commons, Michigan copy): 86 of the 205 at first, and the other 119 on 29 December 2026 in the work on the printed pages (CC-187, `OMISSION-ROWS-READ.csv` in PR #225).
   That reading changed no status and no count. Six rows had quoted the transcription where the page differs, and now follow the page: S077, S088, Q028, Q029, Q071, Q089. We looked at those four pages again ourselves.
2. **What was read.** Every citation of ∗13·1 to ∗13·22, ∗14·13, ·131, ·142, ·15, ·16, ·202, ·205, ∗20·21, ·53, ·54, ∗21·21, ·54, ∗11·2 to ·24, ∗11·54, ·55, ·6 and ·62. A program compared each pair of adjacent lines in all demonstrations: for an equation that comes back turned round, and for a change in the number or order of the quantifiers. Its hits were read.
3. **What can be missing.** The further kind of turning in §1, which was only sampled; steps where the print gives only references, unless they were known from the audit of ∗14, ∗20 and ∗21; steps where a line has no "∃" in print because a defined sign hides it; turnings under ∗20·43 or ∗21·43. So the uncited counts are lower bounds.
4. **What can be wrong.** That a step needs the reference is our judgement, line by line. A step that ∗13·195 or ∗20·1 can do with the other factors taken inside its φ was left out: ∗97·402, for example. So was ∗30·501, where the factor is inside the scope of the inner "(∃c)" already.
5. **Counting.** One row for one equation or one passage. Where one line needs two rules it has two rows, and so has one line with two conjuncts (∗14·144).
6. **The transcription's own slips.** At ∗14·131 it has "∗13·6" and at ∗14·142 "a = (ιx)(φx)". The page (187) has ∗13·16 and ψ. The register follows the page. At ∗93·36 (p. 614) the page has Potid‘R for Potid‘P in two lines, a misprint of PM's own that the transcription corrects; the register has it as printed.
7. **Classes and relations.** For them the rule is ∗20·21 or ∗21·21, and the column says so. PM cite ∗13·195 for them too, by the general analogy of ∗20.

`scripts/check_omission_tables.py` checks the tables: numbering, that "cited" and "uncited" agree with the printed references, agreement with `ROUTE-CLASSES.csv`, and every figure in the tables of §§1 and 2 above.

## 6. Correction of 26 December 2026

The first version of this register (commit 12109cd) had 94 rows, 66 of them uncited, and said that ∗13 has no omission. **That was wrong.** Five rows were missing:

| Row | Place | How it was found |
|---|---|---|
| ∗13·192, line (2) | p. 179 | from W. McGinnis's ledgers, see below |
| ∗13·3, line (5) | p. 180 | the same |
| ∗37·65, ∗13·194 | p. 307 | on reading again |
| ∗37·69, ∗14·142 | p. 308 | the same |
| ∗71·19, ∗13·194 | p. 451 | the same |

At ∗13·192 a citation of ∗13·13 had been passed over, although §5 said that all had been read. ∗13·1, ·101, ·11 and ∗14·142 had not been on the list. After that every citation of the numbers in §5.2 that concern identity was read a second time, and so were those of ∗20·18 to ·25 and ∗21·18 to ·25.

**Credit.** The first two were found in our literature review through Will McGinnis's Lean project (`willmcginnis/principia-mathematica-lean`, commit 2cb3fd4, `data/star13_ledger.json`), which records an uncited ∗13·16 as an extra premiss.
The project was not used for the first version. A comparison made in the review has his ledgers covering 45 of the 60 propositions that then had an uncited row, and agreeing at 41. From ∗24 on his lists include what his helper lemmas use, so that agreement is weaker evidence.
