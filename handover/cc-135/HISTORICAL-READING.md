# ∗9·1 and ∗9·11: the evidence of the 1910 text

Provisional, pending review by Codex. Pages 134, 136, 139 and 140 were read by Claude on images of the first edition,
Vol. I (Wikimedia Commons, the Michigan copy), and agree with the transcription (Project Gutenberg 78050) in the
passages below. Pages 142 and 144 were read in the transcription only.

## For the restriction

1. P. 134: "In what follows the single letters p and q will represent *elementary* propositions, and so
   will" φx, ψx, etc. This stands before ∗9·1, and nothing at ∗9·1 withdraws it.
2. P. 136: ∗9·1 and ∗9·11 are introduced as the two propositions that effect the passage from elementary
   to first-order propositions.
3. P. 136: where a wider reading is meant, the text says so. ∗9·07 and ∗9·08 are to apply also when φ and ψ are not
   both elementary. No such remark is made about ∗9·1 or ∗9·11.

## Against it

1. **P. 139, line (3) of the proof of ∗9·21** applies ∗9·1 to line (2), which begins with (∃y). The
   function of x to which it is applied therefore contains an apparent variable. Line (3) of ∗9·22 does the same with (∃z).
   The proofs cannot be repaired within the restriction (`not_921`, `not_922`).
2. P. 136: the definitions "can be repeated for successive types", and p. 142 extends the results
   to more apparent variables by repeating the proofs. Such a repetition uses ∗9·1 at functions already quantified.

So the printed text states a restriction and does not keep to it in its second proof. This record
does not decide which of the two the authors would have given up. `Hist` follows the statement, as
CC-129 asks. `Stage` is the least change that admits line (3).

**Another author's claims, not checked by us.** The Lean project willmcginnis/principia-mathematica-lean (commit `2cb3fd4`,
its files STAR9_FOUNDATION and STAR9_READINGS) is reported to say the same of line (3) of ∗9·21, and to derive ∗9·31 without an
exchange rule by ∗9·1 at a function that already contains an apparent variable. It credits the flaw in the
printed ∗9·31 to Landini (2000), which we have not read. The literature thread of this project read parts of that
source and did not build it. Nothing here is taken from it: the reading of line (3) was made on the page
image before the report arrived, and `trace_931`, of the same kind, is in PR #188.

## ∗9·11 (CC-130)

| Use | Function | Elementary? |
|---|---|---|
| P. 140, ∗9·31, line (1) | φ, giving φx ∨ φy .⊃. (∃z).φz | yes, by the convention of p. 134 |

P. 136 and p. 140 both say that this is the only use. In ∗9 to ∗11 no other citation of it was found in the
transcription. So the print has no use of ∗9·11 at a non-elementary function. A later appeal to ∗9·31 at
a quantified φ, as when ∗2 to ∗5 are applied to such propositions, would need one, or some equivalent.

What the printed ∗9·31 does stretch is ∗9·03: lines (2) and (4) use it with (∃z).φz in the place of p,
which p. 134 says is elementary.

In Lean (`STAR-911-USES.csv`):

- The rule of `Trace` requires an elementary function (`Fits911`), and so do its variants and that of `GTraceP`. All
  their uses are elementary.
- The rule of `GTrace` and its copies in `GTraceS` and `GTraceL` are the only generalized forms. The rows marked
  "transitive" are the propositions of ∗9 to ∗11 whose proof in Lean reaches one: ∗9·3, ∗9·31, ten of ∗10, twelve of ∗11, each
  at quantified letters. (The row for ∗10·5 is a second proof along the printed lines; the first does not need it.)
- For elementary letters all of these are proved without it. The remaining question is the one of
  `handover/cc-124/OPEN-AND-FAILED.md`, §1.
