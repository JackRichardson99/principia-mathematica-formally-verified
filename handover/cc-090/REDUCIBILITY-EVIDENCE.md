# How PM uses ∗12·1 and ∗12·11 (CC-070, CC-071)

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Source: Project Gutenberg transcription of the 1910 edition. Page images of the pages
below have **not** been inspected, except those Codex reported (pp. viii, 173–174).
Table: `REDUCIBILITY-USES.csv` (29 rows).

## 1. The question

∗12·1 is printed with a letter: ⊢ : (∃f) : φx .≡ₓ. f!x. Is φ a place where any
expression may be put, or only a variable for functions already given?

## 2. Three grades of evidence

**(a) A printed instance at a compound expression.** One was found.

> ∗14·17, p. 188: ⊢ . ∗12·1 .⊃ ⊢ : (∃χ) : χ!x .≡ₓ. x = b

Here the function is "x̂ = b". It is no function letter. By ∗13·01 it even contains an
apparent variable. ∗14·171 (p. 189) cites ∗12·1 for the same purpose.

**(b) Applications by way of ∗20·3 and ∗21·3.** The proof of ⊢ : x ∈ ẑ(ψz) .≡. ψx cites
∗12·1 (p. 203), that of its analogue for relations ∗12·11 (p. 214). Whoever uses them
at a given ψ has used the axiom at ψ. PM does so at compound conditions throughout:

| | Condition | |
|---|---|---|
| ∗33·13 | (∃y).xRy | an individual is bound |
| ∗34·1 | (∃y).xRy.ySz | two arguments |
| ∗37·1 | (∃y).y∈β.xRy | |
| ∗40·1, ∗40·11 | α∈κ .⊃_α. x∈α ; (∃α).α∈κ.x∈α | a **class** is bound, so the condition is not of the first order |

∗20·3 or ∗21·3 is cited on 65 lines of the volume.

**(c) Conjecture.** That the authors *meant* "any expression in x". It fits (a), (b), and
the words introducing the axiom, "Let fu be a function, of any order, of an argument
u" (p. 174). It is still an inference.

## 3. What the evidence does not show

- In the axiom itself, and in the explicit citations of ∗13 and ∗20–∗21, PM writes a
  function letter: 15 rows of the table.
- A reader of the letter form can answer that putting an expression for φ is ordinary
  substitution, which PM allows without a rule. Then the two forms differ only in a
  system that has no such substitution. Ours is of that kind: there, a letter can be
  replaced only by a letter. **So the difference is one between formalizations, and
  the evidence tells us which formalization fits PM's use.**

## 4. Consequence

With strict comprehension the letter form does not carry PM's own uses:
∗13·101 at f(x̂, c) fails (`letters_not_subs`), and so does ∗14·15 there
(`letters_not_15`). The expression form carries them (`expressions_subs`). This supports
the provisional preference for expressions. It does not prove it.

## 5. The table's columns

`evidence_class`: *printed instance* (the instance is displayed), *printed citation*
(cited, function a letter), *implicit* (through ∗20·3 or ∗21·3), *remark*. The table lists
every explicit citation we found and a selection of the implicit ones.
