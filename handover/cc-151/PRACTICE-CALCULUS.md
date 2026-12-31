# The calculus of PM's printed practice in ∗9 (CC-151 to CC-154, CC-156, CC-157)

26 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only, stacked on PR #203. No earlier calculus, theorem or handover is
changed: `Hist`, `HistX`, `Stage`, `Trace` and the others are as they were. CC-155 and CC-158 are done elsewhere.

**Two things are kept apart.** What the calculi prove is stated as Lean theorems. What Whitehead and Russell meant is
argued from the text and is not proved by any of them. `Hist` stays the *elementary-restriction reconstruction*, and
`Prac` is *a reconstruction of the demonstrated practice*. Neither is claimed to be the one historical calculus.

"Comes out as ∃" is said of a quantifier that is ∃ once the negations before it are counted. "∃" below counts these.

## 1. A correction to PR #203

`handover/cc-135-2/SECOND-ROUND.md` §3 and the header of `Research/M2/HistRepeat.lean` say that PM does not say how repetitions are to be
counted. **That is wrong.** P. 135 does: ∗9 shows that the analogues of ∗1, if they hold for n apparent variables, hold for
n+1, and ten variables need ten applications of the same proof, without mathematical induction. The passage was
read on the page image for this round. PR #203 is a frozen checkpoint, so the correction stands here. Its theorems are not affected. Its
measure, quantifiers in the function of ∗9·1, is a modern choice and not PM's (§6).

## 2. The evidence in the text (CC-153)

`STAR-9-1-USES.csv` has 123 rows: 9 explicit uses, of which one is printed as "As above" (∗9·501), and 114 implicit ones. The explicit ones:

| Page | Place | Function to which ∗9·1 or ∗9·11 is applied | Elementary |
|---|---|---|---|
| 138 | ∗9·2 (2) | ∼φx̂ ∨ φy | yes |
| 139 | ∗9·21 (2) | φz ⊃ ψz .⊃. φŷ ⊃ ψz | yes |
| 139 | **∗9·21 (3)** | (∃y) : φx̂ ⊃ ψx̂ .⊃. φy ⊃ ψz | **no** |
| 139 | ∗9·22 (2) | φy ⊃ ψy .⊃. φy ⊃ ψẑ | yes |
| 139 | **∗9·22 (3)** | (∃z) : φx̂ ⊃ ψx̂ .⊃. φy ⊃ ψz | **no** |
| 140 | ∗9·3 (2) | φx ∨ φŷ .⊃. φx | yes |
| 140 | ∗9·31 (1), by ∗9·11 | φẑ | yes |
| 141 | ∗9·5 (2) | p ⊃ q .⊃: p ∨ φx̂ .⊃. q ∨ φy | yes |
| 141 | ∗9·501, "As above" | p ⊃ q .⊃: p ∨ φy .⊃. q ∨ φx̂ | yes |

- **Line (5) of ∗9·3, p. 140, is a third place.** It cites ∗9·21 for φx̂ .∨. (y).φy, which is not elementary. The earlier
  handovers do not mention it. It was read on the page image.
- In both lines (3) and in ∗9·3 the variable x is in the scope of no other quantifier, once ∗9·06 is undone, as line (5) of ∗9·21 undoes it.
- ∗9·11 is used once, as p. 140 says, and for an elementary function.
- Implicit uses are citations of ∗9·2, ∗9·21, ∗9·22 and of what ∗10 and ∗11 make of them. ∗10 stays within the form of line (3).
- **The first use with x inside another quantifier is in ∗11·1, p. 159:** ∗10·1 for (y).φ(x̂, y). Of the 50 rows of ∗11, 44 are of this kind.

How it was made: citations were extracted from the transcription Gutenberg 78050 by a script and classified by rules that were set by hand, ∗9
row by row. Only pp. 135 and 140 were compared with page images this round, and p. 139 for PR #196. A citation of a theorem that in turn rests on ∗9·1 is
listed only for the propositions named in the table's column "cited". The rows printed "As above" or "Similar proof" are our reading.

## 3. The calculus (CC-151, `Practice.lean`, `PracticeExact.lean`)

- **`Prac`** is `HistX` with ∗9·1 at the functions `Apt`: up to the definitions ∗9·01 to ∗9·08, x is in the scope of no quantifier,
  and each quantifier stands before an elementary matrix. So the quantified parts are the "first-order propositions" of p. 133. ∗9·11 stays elementary.
- **`Line3`** is narrower: ∗9·1 at (∃y).α(x) ∨ β(y) only, α and β elementary, the exact form of the two lines (3).
- `Hist` ⊂ `HistX` ⊂ `Line3` ⊂ `Prac`. Each step is strict (`histX_931`, `print_921`, `line3_strict`).

**Strength.**
- `prac_iff`: where every ∃ stands before an elementary matrix once quantifiers are pushed in (`Fl` of `inner`), `Prac` proves exactly the valid
  formulas, and agrees with `XTrace` and `GTrace`.
- `prac_ap`: every theorem of `Prac` has each ∃ in the scope of no other quantifier, once they are pushed in.
- Between the two conditions the strength is open.

**Choices that are ours.** The scope definitions take any side formula, though the print needs only first-order ones (∗9·31, lines (2) and (4)). `Apt`
allows any number of first-order parts; the print shows three at most, in ∗9·3. "Up to the definitions" is taken from the step between lines (3) and (5).

## 4. How little is enough (CC-152, `PracticeMinimum.lean`)

| Restriction on the function of ∗9·1 | ∗9·21, ∗9·22 | ∗9·3 | ∗9·31 | Theorem |
|---|---|---|---|---|
| No quantifier (`HistX`) | no | no | yes | `not_921`, `not_922`, `histX_931` |
| Any number of ∀, in any place, no ∃ (`AllU`) | no | no | yes | `not_allU` |
| (∃y).α(x) ∨ β(y) (`Line3`) | yes | no | yes | `line3_921`, `line3_922`, `not_line3_93` |
| First-order parts without x (`Prac`) | yes | yes | yes | `p9_3`, `print_931` |
| (∃y).φ(x, y), definitions as printed (`Stage`) | yes | yes | no | `stage_iff`, `not_931_stage` |

- **Depth:** one quantifier is necessary and enough. **Polarity:** it has to be an ∃. **Structure:** the form of line (3) gives ∗9·21 and ∗9·22, not ∗9·3.
- **Prefix shape does not order the candidates:** `Stage` and `Prac` contain neither the other (`prac_stage`). CC-155 (PR #209) proves the same separately.
- `Prac` is the weakest *uniform* extension found that gives all four, where uniform means a condition on the function and not a list of cases.
  **It is not proved to be the least.** A calculus with just the two functions of ∗9·21 and ∗9·3 would be smaller and is not uniform.

## 5. The printed routes (CC-154, `PracticeRoutes.lean`)

| Proposition | As printed | Where a step is supplied |
|---|---|---|
| ∗9·21 | lines (1) to (7), `print_921`, for atoms; in `Line3` | none. For all elementary φ, ψ: `route_921`, with the definitions one at a time |
| ∗9·22 | lines (1) to (7), `print_922`, for atoms; in `Line3` | none. In general: `route_922` |
| ∗9·3 | lines (1) to (5), `print_93`, all elementary φ; in `Prac` | line (5) cites ∗9·21 for a function with a quantifier. The printed steps of ∗9·21 go through, but their line (1) is then ∗2·08 for a quantified proposition. We supply it from the strength of `HistX`, not from the print |
| ∗9·31 | lines (1) to (4), `print_931` | none, with ∗9·03 read with a quantified side formula, as lines (2) and (4) need. ∗9·1 is not used |

Alternative proofs, not the print's: every `p…` in `PracticeTable.lean`, `p9_3` among them, comes from the completeness result `prac_iff`.

## 6. The repeated process (CC-156, `RepeatMeasures.lean`)

**What the authors say.** P. 133: two apparent variables are reached by repeating the process. P. 135: from n variables to n+1, by the same proof again, for
the propositions put for p, q, r. P. 136: the definitions can be repeated for successive types. P. 142: ∗1 to ∗5 hold for any number of
apparent variables by repeating the proofs. They do not say to what functions ∗9·1 applies at each repetition.

**What is a modern choice.** To count quantifiers, or their depth, in the function of ∗9·1:

| Measure | A theorem of stage n has at most | Theorem |
|---|---|---|
| Quantifiers in the functions of ∗9·1 and ∗9·11 (`Rep`, PR #203) | 2n+1 ∃ | `rep_cnt` |
| The same, ∗9·11 kept elementary (`Count`) | n+1 ∃, and this is reached | `count_cnt`, `count_sharp` |
| Depth of quantifiers, ∗9·11 kept elementary (`Depth`) | n+1 ∃ one inside the other, with no bound on their number | `depth_chain`, `depth_count` |

- **PM's measure is not `Count`.** ∗9·21 for φ, ψ with n quantifiers each is at no stage of `Count` before 2n+1 (`letters_921`). For n = 0 this is
  stage 1, line (3) of the print (`letters_first`). So one repetition in PM's sense can take two stages.
- `Prac` is within `Depth` 1 by its definition, and does not contain it (`depth_not_prac`). It is in no stage of `Rep` (`prac_no_rep`).
- All stages of `Count` together contain `XTrace` (`count_all`), so repeating ∗9·1 alone is enough for that. Whether they give `GTrace` is the open question `XTrace` against `GTrace`.
- No measure here is claimed to be the authors'. PM's own, on the letters p, q, r, has not been made into a calculus.

## 7. The propositions of ∗9 to ∗11 (CC-157, `STAR-9-10-11-RECONSTRUCTIONS.csv`)

236 formulas: 130 propositions, with the halves of the equivalences. Each verdict is a Lean theorem. "Yes" holds for all elementary
letters. "No" for `Prac` holds for atoms, since for special letters, as φ(x, y) = χx ∨ ψy, it can be otherwise.

| Theorems of | ∗9 (29) | ∗10 (49) | ∗11 (52) | All (130) |
|---|---|---|---|---|
| `Hist` | 25 | 7 | 0 | 32 |
| `HistX` | 26 | 8 | 0 | 34 |
| `Prac` | **29** | **49** | 7 | **85** |
| `Stage` | 28 | 25 | 4 | 57 |

- **`Prac` proves all of the entries of ∗9 and ∗10.** Of ∗11 it proves ∗11·26, ·53, ·54, ·56, ·57, ·58 and ·61.
- The other 45 of ∗11 have an ∃ under another quantifier. This is not an objection to `Prac` as a reading of ∗9: ∗11 comes after the process has been
  repeated, and p. 142 says so.
- Derivability is not the route. ∗11·26 and ∗11·61 are theorems of `Prac`, but their printed proofs use a function with x inside a quantifier.

## 8. Tried, and what did not work

- *`Prac` by the number of quantifiers.* It is in no finite stage of that measure.
- *A single condition for the strength of `Prac`.* `Ap` is necessary and `Fl` sufficient; neither was shown to be both.
- *"No" for all elementary letters in ∗11.* False: see the counterexample in §7. The claims were narrowed to atoms.
- *Counting ∃ alone against `AllU`.* An instance of ∗9·1 with several ∀ has several ∃. The form of the instance had to be followed as well (`Inst`).
- *∗9·3 in `Line3`.* Excluded by a conjunction with an ∃ in both parts (`line3_nb`).

## 9. Still open

1. The strength of `Prac` between `prac_iff` and `prac_ap`.
2. Whether a uniform extension weaker than `Prac` gives all four propositions.
3. A calculus for PM's own measure, on the letters p, q, r.
4. The strength of each stage of `Count` and `Depth`; the bound of `Depth` is shown to be reached for n = 1 only.
5. Whether `Prac` is the best reading of the practice. That is for Jack and Codex.
6. A comparison of the inventory with the page images of pp. 141 to 167.

## 10. Reproduction and review order

As in `handover/cc-120/REPRODUCTION-INSTRUCTIONS.md`. `scripts/practice_table.py --check` compares the table and its Lean file with the statements.
`VERIFIED-DECLARATIONS.csv` lists 289 theorems. `STAR-911-USES.csv` is the list of PR #203 with two new rows, `free_valid` and `count_all`; CI checks that no older row
is lost. No check was removed or relaxed.

Review first the definitions, since every claim of non-derivability rests on them: `Apt`, `Two`, `Out`, `Flat`, `Fl`, `Ap`, `Count`, `Depth`. Then `prac_iff`, `prac_ap`, `not_allU`,
`not_line3_93`, `print_93`, `letters_921`. Then the class of each row of `STAR-9-1-USES.csv`.
