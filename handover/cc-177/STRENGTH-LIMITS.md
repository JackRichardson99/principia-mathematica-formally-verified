# Three open points of the restricted calculi (CC-189, restricted-calculus part)

28 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only, stacked on PR #217. No earlier calculus, theorem or handover is changed.
This is about derivability. Nothing here bears on which calculus is historical. The Lean file is `Research/M2/StrengthLimits.lean`.

"Pushed in": every quantifier moved in as far as ∗9·01 to ∗9·06 let it go (`inner`). "∃" counts the quantifiers that are ∃ once the negations before them are counted.

## 1. What `Prac` can prove (open since PR #212)

Known before: for a valid formula, `Fl` of the pushed-in form is sufficient and `Ap` is necessary. Now:

- **Two more necessary conditions** (`prac_two`). In a theorem of `Prac`, pushed in, an ∃ has at most one level of quantifiers in its scope, and at most one ∃ in the whole formula has any.
- **`Ap` is not sufficient** (`ap_not_enough`). For q = (∃x) : A(x, x) . A(x, x) ∨ (∃z).A(z, z), the formula q ∨ q .⊃. q ∨ q is valid, has `Ap` and is a theorem of `XTrace`. It is not one of `Prac`.
- **`Fl` is not necessary** (`prac_not_fl`): an instance of ∗9·1 at the matrix of q is a theorem.

What remains is one kind of formula: valid, `Ap`, and exactly one ∃ with quantifiers in its scope, which form one level.

**A candidate for the rest.** Let M(x) be the matrix of q. M(y) ∨ M(z) .⊃. (∃x).M(x) meets every condition known to be necessary. `Prac` proves both M(y) ⊃ (∃x).M(x) and M(z) ⊃ (∃x).M(x). We
found no way to join them: ∗9·11 is elementary in `Prac`, and each way tried leads through a formula with two such ∃. **We have not shown that it is underivable.**

**For `Prac` against `Trace` and `XTrace`** (CC-155): an exception must be of the remaining kind.
If it has no ∀ under that ∃ either, then the theorem xtrace_free of PR #209 should give it in `XTrace`. That step is by reading the two statements together and has not been put into Lean.

## 2. No least calculus, without a side condition (open since PR #217)

PR #217 left out functions that do not contain their variable. `no_least_all` and `none_least_all` cover every class of functions. At such a function ∗9·1 gives, pushed in, only ∼P ∨ P
(`Same`), and that form is carried along by every rule.

So: whatever functions ∗9·1 is allowed at, a calculus contained in both `LeftC` and `RightC` proves none of ∗9·21, ∗9·22 and ∗9·3. ∗9·11 stays elementary, as before.

## 3. Three letters at once, under the count of p. 135 (open since PR #217)

- `own_two`: in a theorem of `Own n` at most two ∃ have n further ∃, one inside the other, in their scope.
- `own_three`: so for every n there is a p with n+1 apparent variables for which ∗1·5 and ∗1·6, with p for all three letters, are not at stage n. They are at stage n+1. PR #217 had this for n = 0 and ∗1·6 only.

Together with `own_linear`: one letter with n+1 variables, stage n; three letters, stage n+1. **Two letters: open.** The bound of two leaves room for it.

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
5. The inventory `handover/cc-151/STAR-9-1-USES.csv` against page images of pp. 141 to 167.

## 6. Review in this order

The definitions `lev`, `hv`, `hi`, `Same`, then `prac_two`, `ap_not_enough`, `few_form_all`, `none_least_all`, `own_two`, `own_three`.
`VERIFIED-DECLARATIONS.csv`: the 31 theorems with their axioms, none beyond propext, Classical.choice and Quot.sound.
