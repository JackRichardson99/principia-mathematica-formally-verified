# Identity on page 105

**Volume I · Cambridge, 1910 · Part I, Section A**

Whitehead and Russell prove identity by making a detour through a repeated disjunction. Write A for p ∨ p. Taut contracts A to p. Add takes p back to A. Syllogism composes these implications. The order matters because the syllogism on p. 104 takes the implication *out of* A first.

## Reading the scan

[Scan index](https://en.wikisource.org/wiki/Index:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu) · [Transcription](https://en.wikisource.org/wiki/Russell_%26_Whitehead%27s_Principia_Mathematica/Part_1/Section_A)

The table gives printed pages and DjVu image numbers for this witness. The review covers the passages needed for this proof.

| Printed | Image | Evidence used |
|---|---|---|
| 95–97 | 117–119 | Opening of ∗1, elementary propositions and scope of assertion. |
| 98 | [120](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/120) | ∗1·01 expands p ⊃ q as ¬p ∨ q. |
| 99–100 | [121](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/121)–122 | ∗1·11 concerns assertions of functions with a common real variable. Page 100 illustrates the inference and gives Taut and Add. |
| 101 | 123 | ∗1·6 (Sum) extends both sides of an implication by the same left disjunct. |
| 102–103 | 124–125 | Summary. Recognizing an instance differs from using a new premise. Parenthesized definitions authorize a change of notation. |
| 104 | [126](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/126) | ∗2·05 uses Sum with ¬p for p. Reading by ∗1·01 gives (q ⊃ r) ⊃ ((p ⊃ q) ⊃ (p ⊃ r)). |
| 105 | [127](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/127) | ∗2·07 substitutes p for q in Add. ∗2·08 prints both applications of ∗1·11 despite the preceding convention allowing omission. |

## Reconstruction of ∗2·08

The printed conclusion is **⊢. p ⊃ p**. Parentheses below replace scope dots. The final inference carries no printed line number.

| Line | Normalized assertion | Printed justification | Solution |
|---|---|---|---|
| 1 | (A ⊃ p) ⊃ ((p ⊃ A) ⊃ (p ⊃ p)) | ∗2·05 with q ↦ A, r ↦ p | l1 |
| 2 | A ⊃ p | Taut, ∗1·2 | l2 |
| 3 | (p ⊃ A) ⊃ (p ⊃ p) | 1 and 2 by ∗1·11 | l3 |
| 4 | p ⊃ A | ∗2·07 | l4 |
| Conclusion | p ⊃ p | 3 and 4 by ∗1·11 | final mp |

**Finding.** The direct citations agree with the three ledger rows. Neither ∗2·06 nor a separate assumption of identity is needed for this reconstruction. This establishes sufficiency only.

## What the encoding assumes

[Calculus.lean](Calculus.lean) admits the five primitive proposition schemata ∗1·2–∗1·6 and detachment. This proof of ∗2·08 uses only three of them: Taut, Add and Sum. (When this note was first written the calculus had only those three; Perm and Assoc were added later for the rest of ∗2.) Both premises share one environment. This models the use of ∗1·11 here and leaves the general theory of real variables and ∗1·72 open.

[Solution.lean](Solution.lean) proves simultaneous substitution admissible by induction. The source variables p, q, r occupy slots 0, 1, 2. Only these three slots occur in line 1. Substituting the same formula for all three fails the expected type. A second test tries to detach Taut from itself, whose formula has the wrong shape for the required premise.

The modern interpretation uses excluded middle to recover a disjunction from a function. No semantic theorem, classical principle or M1a control is used to derive identity. The comparator checks theorem types against [Challenge.lean](Challenge.lean). Both standalone modules begin with the same calculus, checked against Calculus.lean by verify.sh, so independent human scrutiny of that file remains essential.

**Review status** · AI-assisted reconstruction and targeted image inspection by ChatGPT at Jack Richardson’s direction. Independent source and encoding review pending. See the project research notes for run-specific evidence.
