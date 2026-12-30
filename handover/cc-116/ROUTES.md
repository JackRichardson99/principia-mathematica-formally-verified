# The remaining printed demonstrations of ∗20 and ∗21 (CC-112, CC-116)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only, stacked on PR #186 at `803c297`.
No existing Lean file is changed, and the earlier proofs stay beside the new ones. The theorems
are about the calculus and the reading of classes in `handover/cc-120/CLASSES.md`, not about PM
itself. Text used: Project Gutenberg no. 78050. No page image was seen for this record; for two lines
of ∗20·703 see §4.

This record supersedes the entries "none" in the column "route" of `STAR-20-INVENTORY.csv` and
`STAR-21-INVENTORY.csv` in `handover/cc-120/`, and §7, point 1 of `CLASSES.md` there. Those
files are left as they are.

## 1. Result

| Printed route | ∗20 before | ∗20 now | ∗21 before | ∗21 now |
|---|---|---|---|---|
| followed exactly | 34 | 42 | 30 | 38 |
| … in part, the departure being stated | 8 | 13 | 6 | 10 |
| … not reconstructed | 13 | **0** | 12 | **0** |

Of the 25: 16 exact, 9 in part, none obstructed. One line for each is in
`STAR-20-21-ROUTES.csv`. "Exact" has the meaning of `handover/cc-120/STAR-14.md` §1: the printed
lines occur in the printed order and each citation is used where it stands; tautologies are
one step. It is our judgement, and Lean does not check it.

| Exact | ∗20·41 ·51 ·52 ·56 ·633 ·701 ·702 ·703; ∗21·41 ·56 ·633 ·701 ·702 ·703 ·704 ·705 |
|---|---|
| **In part** | ∗20·4 ·55 ·57 ·58 ·59; ∗21·4 ·55 ·57 ·58 |

One theorem serves both numbers, for a list of one argument type or of two.

## 2. The departures

| No. | Departure |
|---|---|
| ·4 | ∗20·3 is cited for a class of classes, so one type up. Its proof is repeated there (`up3`), ∗20·7 taking the place of ∗12·1. PM say on p. 209 that this may be done. The exchange of "(∃φ)" with the quantifier of the class is ∗11·23, not cited (`isCls_swap`). |
| ·55, ·57, ·58 | ∗20·54 gives ẑ(φz) the whole line for its scope. The next line has it inside, which needs ∗12·1 and is not remarked on (`iota_line`). ∗20·54 has "β = α" where these have "α = β": ∗20·21, not cited. |
| ·57 | ∗13·183 is cited for classes. Its analogue there is ∗20·25. |
| ·59 | The class is taken out of the description and put back. This is ∗11·23, twice, not cited. |

∗11·07, cited for ·633, is a primitive proposition in PM (p. 159). Here it is derived
(`cite11_07`), so no primitive was added.

## 3. What was learned

1. **∗20·59 needs no reducibility.** Its route uses ∗13·16 for predicative functions and nothing
   else (`p20_59`). The earlier proof `g_59` used `Leib`. Whether ∗13·16 there is strictly weaker
   than `Leib` is not shown.
2. **∗20·51 and ·52 do not use ∗12·1 at ψ**, as the earlier inventory has it. ψ!ẑ is predicative,
   so ∗20·5 and ∗20·3 are free of it. ∗12·1 enters at "x = b" only, through ∗14·17.
3. **∗20·57 and ·58 are proved by PM with more than they need.** The route wants ∗12·1 at φ and
   ∗13·101 for classes. `g_57` needs `Leib` only, `g_58` needs ∗12·1 only.
4. **∗20·55 has two readings of "x ∈ α"**: written out (`p20_55`, `p20_56`), and as "α!x" with α
   of the larger scope, as `m_55` and `m_56` state it (`p20_55'`, `p20_56'`). Both are done.
5. **∗20·703.** Lines (1), (2), (3) and the two between are separate theorems (`p20_703_1`, `p20_703a`,
   `p20_703b`, `p20_703c`, `p20_703_3`). Since the two arguments may be classes or relations, this is
   also the proof that PM leave out for ∗21·703, ·704 and ·705.

`Star20PrintedE.lean` §5 checks that the formulas are those of the earlier theorems, for all but
∗20·633, whose statement is written the same.

## 4. Two lines of ∗20·703 (p. 208)

| Line | Printed | Taken here as |
|---|---|---|
| (2) | … ≡_{φ,ψ} . g!{φ!ẑ, ψ!ẑ} | g!{ẑ(φ!z), ẑ(ψ!z)}, as in line (3) and the proposition |
| before (2) | (∃χ,θ) … ≡_{φ,ψ} … with φ, ψ in it | φ, ψ as free letters; the generalization is made in line (3) |

The left column agrees with the page, according to a reading of the scan made in another thread of
this project (draft PR #187, `handover/page-readings/SEVEN-READINGS.md`), one reader only. So these
are PM's print and not slips of the transcription, and the right column is our reconstruction.
∗20·703 is called exact with these two lines so read. Line (2) as printed does not follow from
the line before it by ∗20·1, which gives the classes and not the functions on the right.

## 5. Files and checks

`Star20PrintedC.lean` (·4 to ·52), `Star20PrintedD.lean` (·55 to ·59), `Star20PrintedE.lean` (·633 to
·705): 77 theorems, listed with their axioms in `VERIFIED-DECLARATIONS.csv`. None uses more than
`propext`, `Classical.choice` and `Quot.sound`.

The commands are those of `handover/cc-120/REPRODUCTION-INSTRUCTIONS.md`. `check_cc012.py`,
`check_handover_names.py` and the check of hashes in the workflow now cover this directory too. No
check was removed or relaxed.

## 6. Open

Necessity of the premisses, where `MINIMAL-DEPENDENCIES.csv` says "not shown", is not touched here.
