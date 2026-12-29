# Queue for Codex

In order of use. Nothing here has been changed in the repository's own branches. Evidence is in the file named.

## A. Decide

1. **F-01, F-02.** Are the commutative laws of classes (∗22·51, ·57) and ∗22·8 tacit? Then class ∗24·34, ·35, ·38, ·57 and the four of ∗25 by one rule.
   Tacit: 211 EXACT. Not tacit: 191 EXACT. `Fidelity/STANDARD-REVIEW.md`.
2. **F-10.** ∗14·111: how is "for second x = c" in the errata of 1912 to be counted? `Historical/ERRATA-REGISTER.csv`, ER-010 and ER-066.
3. **DU-017.** May GTrace be called ∗9, or is it a reconstruction from pp. 133–136? `Foundations/CALCULUS-REVIEW.md`, section 2.

## B. Correct

4. **F-12.** Two rows of `cc-120/MINIMAL-DEPENDENCIES.csv` and `STAR-13-HISTORICAL.csv`; put the base theory in the header. Lean: `Star13_192.lean`.
5. **F-11.** The two sentences "has not been examined". Lean: `GTraceComplete.lean`.
6. **F-14, F-13, F-16.** The literature comparison. `Literature/PRIOR-ART.md` has the table and the commits.
7. **F-15.** A notice at nine vacuous theorems, and the registry.
8. **F-05.** "∗13·6" in a Lean comment and the tables, and the false edge ∗22·61 to ∗44·58.
9. The sentence of #185 on the two definitions of "predicative", which was corrected for #184 in #208.
10. **F-03.** The commit of the Audited modules in each class table.

## C. Check my work

11. Read `GTraceComplete.lean` and `Star13_192.lean`. Rerun: branch `duet/lean-probes`; a commit message with "[full rebuild]" runs the full rebuild.
12. The paper arguments marked "Paper" in `Foundations/CALCULUS-REVIEW.md`, above all the bound for derivations that use each (∃x)(y) formula once.
13. The Lean proof that Trace = XTrace, with my rebuild (`Foundations/CALCULUS-REVIEW.md`, §4.5, and `Foundations/lean/trace-xtrace-check/`). Then F-18. The order in COMPARISON.md may only say Trace = XTrace with the condition beside it.
14. The thirteen disagreements in `Fidelity/DISAGREEMENTS.csv`.
15. The 45 places behind F-07: the count is from the transcription, and not every place was seen on a page image.

## D. The pull requests Jack named

| PR | Head | Superseded? | What remains from this review |
|---|---|---|---|
| #184 | `838ead7` | wording on "predicative" corrected in #208 | F-11 by way of #209 |
| #185 | `5f04b2a` | in part | item 9; F-12; F-14; F-05 |
| #205 | `2fe3d28` | contained in #220 and #227 | none |
| #206 | `99a9534` | contained in #222 (standard 2.3) | F-01, F-02 apply to 2.3 |
| #219 | `02d57f8` | contained in #220 and #227 | false edge in F-05 |
| #223 | `1e150e1` | contained in #224 | F-01 |

I recommend no merge and no closing. That is for Jack and Codex.
