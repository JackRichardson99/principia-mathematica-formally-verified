# ∗24: pages, definitions, types and premisses

27 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex. Results are in `ROUTES.md`.

## 1. The pages

∗24 is on pp. 229–240 of the first edition (1910). I read pp. 231–240 once, on the scan of the Michigan copy, beside the transcription at Project Gutenberg (no. 78050). The summary on pp. 229–230 was read in the transcription only.

| | |
|---|---|
| Definitions | 3: ∗24·01 ·02 ·03 |
| Propositions | 70: ∗24·1 to ·63 |
| Printed demonstrations | 44 |
| A bracket of references only | 26 |

**I found no misprint in the statements.** The transcription has slips that the page has not: "= V" for "= Λ" in ·21 and ·311, ⊃ for ⊂ in ·55 ·58 ·6, ∗24·411 for ∗24·41 in ·42, and others. The column "page_note" of the inventory lists them.

PM say of the order of proof that "∗24·52 depends on ∗24·1, which depends on ∗22·351, which depends on ∗10·251" and so on ∗10·1, so that ∃!V rests on there being something (p. 239). In Lean it comes by the same way.

## 2. Definitions

| PM | Lean | |
|---|---|---|
| ∗24·01 V = x̂(x = x) | `Vc`, by `idM` | `star24_01`, by "rfl" for one argument |
| ∗24·02 Λ = −V | `Lc` | `star24_02`, by "rfl" |
| ∗24·03 ∃!α .=. (∃x) . x ∈ α | `Kls.ex` | `star24_03`, by "rfl" |

"Any other property possessed by everything would do as well as 'x = x'" (p. 229).

A class is given by a function that determines it (`Kls`), as in ∗20 and ∗22: a letter α stands for ẑ(φz), with φ of any order. V and Λ are ambiguous as to type (p. 229); in Lean they have the arguments "as" for a parameter.

## 3. Readings that are ours

- **For any list of arguments.** All but ∗24·37 are proved for any list "as", so for relations too. For two arguments "x = x" is read "x = x . y = y", as in ∗25·01. This is only a means; ∗25 is not claimed here.
- **"(α)" in ∗24·11 and ·12** is over predicative functions, as everywhere in ∗20 and ∗22. The lines before the last ∗10·11 hold for any α (`p24_11_3`, `p24_12_2`), and those are used afterwards.
- **"α = Λ", "α ∼∈ κ" under "(α)"** in ∗24·63: α is a variable class of the type of the members of κ. The scope of each class is the smallest that will do.
- **"Similarly"** in ∗24·48 ·491 ·494 is the same proof with the letters changed.
- **"p ≡ q ≡ r"** in ∗24·4 is "p ≡ q . q ≡ r".
- **∗24·141** ends on the page with "α = V", and is stated with "V = α". The equation is turned round by T4.1.

## 4. Premisses

"Cal" has: the calculus closed under its rules, real variables enough of each type, ∗20·3, ∗13·101 through membership, ∗13·15, and ∗12·1 at α ∩ β, α ∪ β, −α, V, x̂(x ∈ α) and ẑ(∼φz) only.
Where a route needs ∗12·1 at a letter, the theorem has "RdC" for that letter. ∗24·37 also has ∗13·16, which comes from strict comprehension (`p24_37_strict`) or from ∗12·1 (`p24_37_red`).

`star24_not_free` is for x̂(y!x) with y of order 2 or more and x an individual, with any comprehension of this repository and no reducibility for functions with arguments. What stands for the other letters is in the 27 parts of its statement: mostly V, Λ, the same class or any class. In two it is a class made from others: at ∗24·47, tested at β, γ is α ∪ w, and at ∗24·492, γ is V − w. (Corrected on 29 December 2026; the two were not mentioned before. That 23 propositions fail is not affected.)

## 5. Not shown

- What the 47 need when comprehension is dropped as well.
- For the 23, whether ∗12·1 is needed at *every* letter where the route uses it. The column "shown_needed_at" says at which it is.
- No negative tests of wrong forms were written for ∗24, beyond the 23.
