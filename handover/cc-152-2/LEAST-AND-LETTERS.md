# Two points left open by the practice calculus (CC-152 and CC-156, second round)

27 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only, stacked on PR #212. No earlier calculus, theorem or handover is
changed. `Hist` stays the *elementary-restriction reconstruction* and `Prac` *a reconstruction of the demonstrated practice*.

**Two things are kept apart.** The Lean theorems say what follows in calculi that we defined. Whether Whitehead and Russell had one of
these calculi in mind is a question about the text, and no theorem answers it.

## 1. Answers

1. **`Prac` is not the least calculus that gives ∗9·21, ∗9·22, ∗9·3 and ∗9·31, and there is no least one of its kind.** Two smaller calculi
   each give all four, and nothing that is contained in both gives ∗9·21, ∗9·22 or ∗9·3 (`none_least`).
2. **P. 135 can be made into a calculus, and its count comes out exactly.** One application of ∗9 adds one apparent variable to one letter.
   k applications are enough for p ⊃ p with k apparent variables, and k−1 are not (`own_exact`).

## 2. No least calculus (CC-152, `PracticeLeast.lean`)

"Of its kind" means: `HistX` with ∗9·1 at some class of functions that contain their variable. ∗9·11 stays elementary, as in ∗9.

| Calculus | ∗9·1 allowed, besides elementary functions, at | The four |
|---|---|---|
| `LeftC` | (∃y). α(x) ∨ β(y), line (3) of ∗9·21, and (∃y). ∼(α(x) ∨ β(y)) ∨ γ, for ∗9·3 | all, `left_four` |
| `RightC` | the same with x and y exchanged: (∃x). α(x) ∨ β(y), as a function of y | all, `right_four` |
| contained in both | any class at all | none but ∗9·31, `no_least` |

- α, β and γ are elementary. Both calculi are in `Prac` (`left_prac`, `right_prac`). `Prac` has a theorem that both lack (`both_small`): theirs have at most two ∃.
- **Why.** The two routes use ∗9·1 for the same two variables in opposite orders. Each leaves a mark on its theorems (`left_look`, `right_look`),
  and an instance of ∗9·1 that bears both marks has at most one free ∃ in its second part (`both_few`). Such instances do not give the three (`few_form`).
- **What this does not say.** If a calculus may simply have the propositions as further axioms, then a least set of theorems exists trivially. It
  is then not given by any condition on ∗9·1.
- **The printed proofs need more than the propositions.** `LeftC` gives ∗9·3, but not by the printed line (5), whose function has more than one quantifier.
  To follow the print line by line, `Prac` or something like it is still needed. `LeftC` answers what suffices, not what was done.

**Correction to PR #212.** §4 of its report calls `Prac` the weakest uniform extension found, and says that a smaller one with the two functions
would not be uniform. `LeftC` is smaller, and is given by a condition on the form of the function. #212 did say that `Prac` was not proved least. No theorem is affected.

## 3. The count of p. 135 (CC-156, `LetterMeasure.lean`)

**What the authors say.** What holds of propositions with n apparent variables is shown to hold of those with n+1 by the same proof, so
that ten variables take ten applications. P. 140: one of the letters p, q, r is replaced by (x).φx or (∃x).φx.

**What they do not say, and we chose.** At which functions ∗9·1 may be used in a later application. We take the functions of the print, with
"elementary" replaced by "truth-function of propositions with at most n apparent variables each" (`TF`, `Fn`). ∗9·11 is likewise
allowed at functions with at most n. The result is `Own n`, which stands for n+1 applications. The primitive propositions ∗1·2 to ∗1·6 and ∗2·1 are assumed for
elementary propositions alone, at every stage; for quantified ones they are proved.

| Claim | Theorem |
|---|---|
| `Own 0`, one application, is `LeftC` | `own_zero` |
| `Own n` gives ∗1·3 to ∗1·6 and ∗2·1 for one letter with n+1 variables and the others with n | `own_linear` |
| and ∗1·2 for a letter with n+1, so ∗9·3 and ∗9·31 for φ with n | `own_taut` |
| and ∗9·21 and ∗9·22 for φ and ψ with n each | `own_921` |
| Its theorems have at most n+1 ∃ one inside the other | `own_chain` |
| p ⊃ p for every p with at most n+1 variables is at stage n; for some p with n+1 it is at no earlier stage | `own_exact` |
| Only valid formulas are proved | `own_valid` |

- **This is not the count of quantifiers in the function.** For φ with n variables an instance of ∗9·21 is at stage n here, and at no stage of `Count` before 2n+1 (`own_count`).
- **One letter at a time matters.** ∗1·6 with one apparent variable in each of its three letters is not at stage 0. It is at stage 1 (`own_joint`). So
  the replacement of all letters at once takes one application more than the replacement of one, by this reconstruction. The text does not discuss this.
- The lower bound rests on our choice of functions. A more generous choice, such as ∗9·1 at every (∃y).φ(x, y), could be faster by one stage. (By hand, not in Lean.)

## 4. Tried, and what did not work

- *`Prac` with at most one quantifier as the least calculus.* It gives the four and is smaller than `Prac`, but `LeftC` and `RightC` are both inside it. (Seen by hand, not stated in Lean.)
- *The number of ∃ as the mark that separates `LeftC` from `RightC`.* It is two in both. The marks had to say in which part of the disjunction each ∃ stands.
- *∗9·1 at truth-functions alone, without the (∃y) of line (3), as the calculus for p. 135.* Its first stage is `HistX`, which lacks ∗9·3, so the step from n to n+1 already fails for n = 0.
- *Assuming ∗1·2 to ∗1·6 anew at each stage.* Not needed: they are proved.
- *∗9·1 at every ∃ before a truth-function.* p ⊃ p with two nested variables would then need one application only, and the count would not be ten for ten. (By hand, not in Lean.)

## 5. Still open

1. What `Own n` proves when several letters have n+1 variables at once, apart from ∗1·6 at n = 0. At stage n+1 all the analogues hold.
2. Whether there is a *minimal* calculus of the kind of §2, one with nothing smaller that gives the four. Only a *least* one is excluded.
3. Functions that do not contain their variable are left out of `no_least`. The result is not shown for them.
4. The exact strength of `Own n`, and whether all its stages together give `GTrace`.
5. The strength of `Prac` between `prac_iff` and `prac_ap`, open since PR #212.
6. **For Jack and Codex:** whether `Fn` is the right reading of "the same proof" on p. 135, and whether any of these calculi is the best reading of the practice.

## 6. Review in this order

1. The definitions `Thr`, `TwoR`, `ThrR`, `LeftC`, `RightC`; `TF`, `Fn`, `Own`. Everything else rests on them.
2. The statements `none_least`, `no_least`; `own_linear`, `own_taut`, `own_exact`, `own_joint`.
3. The marks `Imp`, `Low`, `EL`, `ER`, which carry `no_least`.
4. The three step lemmas `step_bothH`, `step_onlyUH`, `step_onlyEH` and `con_generalO`. They repeat earlier proofs of this repository (CL-074, CL-092) with the functions counted.

## 7. Files

`VERIFIED-DECLARATIONS.csv`: the 79 theorems with their axioms, none beyond propext, Classical.choice and Quot.sound. `STAR-911-USES.csv`: every use
of ∗9·11 in the library, with the new ones. `SHA256SUMS`: hashes.
