# Three open points of the restricted calculi (CC-189, restricted-calculus part)

28 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Revised 29 December 2026** after Codex's review of the CC-190 package (§7). **Nothing here has been independently verified.** Draft only, stacked on PR #217. No earlier calculus, theorem or handover is changed.
This is about derivability. Nothing here bears on which calculus is historical. The Lean file is `Research/M2/StrengthLimits.lean`.

"Pushed in": every quantifier moved in as far as ∗9·01 to ∗9·06 let it go (`inner`). "∃" counts the quantifiers that are ∃ once the negations before them are counted.

## 1. What `Prac` can prove (open since PR #212)

Known before: for a valid formula, `Fl` of the pushed-in form is sufficient and `Ap` is necessary. Now:

- **Two more necessary conditions** (`prac_two`). In a theorem of `Prac`, pushed in, an ∃ has at most one level of quantifiers in its scope, and at most one ∃ in the whole formula has any.
- **`Ap` is not sufficient** (`ap_not_enough`). For q = (∃x) : A(x, x) . A(x, x) ∨ (∃z).A(z, z), the formula q ∨ q .⊃. q ∨ q is valid, has `Ap` and is a theorem of `XTrace`. It is not one of `Prac`.
  It meets the condition `Ap`, known before, and **breaks the new bound** of `prac_two`: two of its ∃ have a quantifier in their scope. So it is no example of a formula that meets every necessary condition now known.
- **`Fl` is not necessary** (`prac_not_fl`): an instance of ∗9·1 at the matrix of q is a theorem.

What remains is one kind of formula: valid, `Ap`, and exactly one ∃ with quantifiers in its scope, which form one level.

**A candidate for the rest.** Let M(x) be the matrix of q. M(y) ∨ M(z) .⊃. (∃x).M(x) meets every condition known to be necessary. `Prac` proves both M(y) ⊃ (∃x).M(x) and M(z) ⊃ (∃x).M(x). We
found no way to join them: ∗9·11 is elementary in `Prac`, and each way tried leads through a formula with two such ∃. **We have not shown that it is underivable.**

**For `Prac` against `Trace` and `XTrace`** (CC-155): an exception must be of the remaining kind.
Draft PR #226, stacked on this one, reports that there is none for `Trace`: with a supply of names (`Supply`) and for admissible formulas (`Fine`), every theorem of `Prac` is one of `Trace`. That result is of that PR and is not part of this one.

## 2. No least calculus, without a side condition (open since PR #217)

PR #217 left out functions that do not contain their variable. `no_least_all` and `none_least_all` cover every class of functions. At such a function ∗9·1 gives, pushed in, only ∼P ∨ P
(`Same`), and that form is carried along by every rule.

So: whatever functions ∗9·1 is allowed at, a calculus contained in both `LeftC` and `RightC` proves none of ∗9·21, ∗9·22 and ∗9·3. ∗9·11 stays elementary, as before.

## 3. Three letters at once, under the count of p. 135 (open since PR #217)

- `own_two`: in a theorem of `Own n` at most two ∃ have n further ∃, one inside the other, in their scope.
- `own_three`: so for every n there is a p with n+1 apparent variables, `tower n`, for which ∗1·5 and ∗1·6, with that p for all three letters, are not at stage n. They are at stage n+1. PR #217 had this for n = 0 and ∗1·6 only.
  **This is one family of examples, one for each n.** It does not show that every substitution with n+1 variables in each letter fails at stage n.

Together with `own_linear`: with n+1 variables in one letter and at most n in the others, stage n always suffices. With n+1 in all three, stage n+1 always suffices and stage n does not always.
**Two letters: open.** The bound of two leaves room for it.

**This is about `Own`, and not about PM.** After ∗9·63 (pp. 141 and 142) the authors say that by repeating the proofs any other proposition in the primitives can be replaced at the same time.
They say that repetition suffices. They do not say how many repetitions are needed. `own_three` gives a least number for a calculus whose functions we chose, and that number cannot be read back into the text.
If the passage is taken to mean that no further application is needed, then `Own` does not render it. Either way the theorem is evidence about the limits of `Own`.

## 4. Tried, and what did not work

- *A count of the ∃ that have quantifiers in their scope, as a complete test for `Prac`.* It excludes q ∨ q .⊃. q ∨ q but says nothing on the candidate of §1.
- *Replacing (∃x).M(x) by the disjunction, over the truth-values of (∃z).A(z, z), of elementary cases.* Each case implies (∃x).M(x) in `Prac`. The cases need different x, and joining them is the candidate again.
- *Truth at every valuation that agrees on the elementary parts, as an invariant for underivability.* It is true of ∗9·1 and false of the candidate. We could not show that inference keeps it: a premiss (∃z).ψz can supply an x that depends on the valuation.
- *Two letters with n+1 variables by the route for ∗9·21.* For ∗1·4 the function has the two variables in the parts of nested disjunctions, and the form that `Fn` asks for is reached only by ∗1·5, which is not a definition.

## 5. Still open

1. The candidate of §1, and so the exact strength of `Prac`.
2. Two letters with n+1 variables at stage n.
3. Whether there is a minimal calculus that gives the four propositions. Only a least one is excluded.
4. The exact strength of `Own n`, and whether all its stages together give `GTrace`.
5. A second reading of the inventory of ∗9·1 and ∗9·11. The first one is reported next.

**The inventory of ∗9·1 and ∗9·11 against the pages.** Another Claude thread compared `handover/cc-151/STAR-9-1-USES.csv` with page images (Michigan copy) of
pp. 141, 142, 145 to 156 and 159 to 167. Its record is §5 of `handover/page-readings/CC-186-187-PAGE-REVIEW.md` in draft PR #225. This is one reader and
not an independent verification. The citations agree, with three exceptions, corrected in `STAR-9-1-USES-CORRECTED.csv` here. PR #212 is a frozen checkpoint and keeps its file.
- ∗11·53, p. 164, cites ∗10·21·271 and had no row. So there are **124 rows, not 123**: 123 for ∗9·1 (8 explicit and 115 implicit) and **one for ∗9·11** (∗9·31, line (1)). The 123 rows of the older file were 122 and one. Of the 51 rows of ∗11, 44 have x inside another quantifier.
  The class of the new row is our reading: by ∗9·04 both sides are φx̂ ⊃ (y).ψy, with x outside every quantifier, as at ∗11·54. `Prac` has ∗11·53 (`p11_53`).
- ∗11·32 to ∗11·37 are on p. 162, not p. 161 (nine rows).
- The line of ∗9·5 is numbered (2) on the page. "(1)" is a slip of the transcription.

"As above" at ∗9·501 and both uses of ∗10·1 at ∗11·1 are confirmed. Nothing in the evidence for or against `Prac` changes.

## 6. Review in this order

The definitions `lev`, `hv`, `hi`, `Same`, then `prac_two`, `ap_not_enough`, `few_form_all`, `none_least_all`, `own_two`, `own_three`.
`VERIFIED-DECLARATIONS.csv`: the 31 theorems with their axioms, none beyond propext, Classical.choice and Quot.sound.

## 7. Codex's review of 29 December 2026

Codex read the package CC-190 at commit `dcffd41` of this branch. It did not run Lean. Each finding on this branch was checked against the sources before the text was changed. All of them hold.

| Finding | Checked by | Change |
|---|---|---|
| F4: the example of `ap_not_enough` meets the earlier condition `Ap` only | its proof refutes `Prac` by the second bound of `prac_two` | §1 says so. The wording criticized was the package's |
| F4: `own_three` is a family of examples | the statement has p = `tower n` | §3, the comments in `StrengthLimits.lean`, `CLAUDE-HANDOVER.md` |
| F5: 123 rows for ∗9·1 and one for ∗9·11 | counted by the column "cited" | §5 |
| C9: `Own` is an experiment, not an established rendering of p. 135 | the definitions `TF`, `Fn` and `Own` | §3; `PRAC-ADOPTED.md` §§2, 3 and 6 |

No theorem changed.
