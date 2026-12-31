# ∗32: pages, definitions, scopes, types and premisses

30 December 2026 · Claude (AI-assisted) · provisional. Results are in `ROUTES.md`.

## 1. The pages

∗32 is on pp. 255–259 of the first edition (1910). I read all five once, on the scan of the Michigan copy, beside the transcription at Project Gutenberg (no. 78050).

| | |
|---|---|
| Introduction | pp. 255–256, with ∗32·13 ·131 ·16 set out in advance as numbered lines, and ·12 ·121 ·18 ·181 ·182 ·23 ·231 in the text |
| Definitions | 4: ∗32·01 ·02 (p. 256), ·03 ·04 (p. 257). All four are given before that too, ·01 ·02 on p. 255 and ·03 ·04 on p. 256 |
| Propositions | 38: ∗32·1 to ·14 (p. 257), ·15 to ·24 (p. 258), ·241 to ·42 (p. 259) |
| Printed demonstrations | 5: ∗32·14 ·19 ·24 ·3 ·41 |
| "Similar proof", or a note that the proof is similar | 7: ∗32·15 (to ·14), ·241 (to ·24), ·31 to ·35 (to ·3) |
| References only | 26 |

**The page and the transcription.**

| Where | Page | Transcription |
|---|---|---|
| note after ∗32·35 | "similar to that of ∗32·2" | ∗32·3. This is PM's own correction, worked in without a mark |
| ∗32·31 ·33 | S⃖ʻx in the last place | R⃖ʻx, an error of the transcription |
| ∗32·3 | "Note that we do not have" | "Notice that we do not have" |

The "Additional errata to Volume I" in Vol. II (1912), read on the image, have one entry for these pages: "p. 259, in note to ∗32·35, for '∗32·2' read '∗32·3'".

**A slip that PM do not correct.** In the demonstration of ∗32·24 the 4th and 5th lines have "αR⃖x" and "α(gsʻR)x". The left side has "α(sgʻR̆)y", and in the 3rd line x is an apparent variable. So both must have y, by ∗32·101. The page and the transcription agree. The emendation is ours, it touches these two lines only, and the statement is not affected.

## 2. Definitions

| PM | Lean | |
|---|---|---|
| ∗32·01 R⃗ = α̂ŷ{α = x̂(xRy)} | `Kls.arr` | `star32_01`, by "rfl" |
| ∗32·02 R⃖ = β̂x̂{β = ŷ(xRy)} | `Kls.arl` | `star32_02`, by "rfl" |
| ∗32·03 sg = ÂR̂(A = R⃗) | `sgW` with `SG` | `star32_03` |
| ∗32·04 gs = ÂR̂(A = R⃖) | `gsW` with `SG` | `star32_04` |

- **R⃗ and R⃖ are made in one way**, from a function of two terms: "xRy" for R⃗, and "xRy" as a function of y and x for R⃖. `sect` makes the relation. So are sg and gs (`SG`). The proofs are given once, for any such function, and each proposition is then stated for the one or the other. That R⃗, R⃖ are those of the definitions is checked by "rfl" (`dis32_P`).
- **"αR⃗y"** (`ofR`) is ∗21·02 with ∗21·08, F being a function of a class and a term: (∃F) : α = x̂(xRy) .≡_{α,y}. F!(α,y) : F!(α,y). **"A sg R"** (`isSg`) is the same with a function of two relations.
- **R⃗ʻy, R⃖ʻx, sgʻR, gsʻR and {sgʻR}ʻy** are descriptions, by ∗30·01 with ∗14·01. There is no term for them in Lean, only the propositions in which they stand: `RrD R y h` for "[R⃗ʻy] . h(R⃗ʻy)", `RefE` for "E! R⃗ʻy", `SgD`, `SgE`, `SgY` for the others (`dis32_11`).

## 3. Scopes

- A description has the smallest scope everywhere. "R⃗ʻy ⊂ S⃗ʻy" is x ∈ R⃗ʻy .⊃ₓ. x ∈ S⃗ʻy, by ∗22·01, and "R⃗ʻy ∩ S⃗ʻy" is x̂(x ∈ R⃗ʻy . x ∈ S⃗ʻy), by ∗22·02 (`dis32_3`).
- "R⃗ʻy = S⃗ʻy" (`RefEq`), "sgʻR̆ = gsʻR" (`SgEq`) and "Rʻy = Sʻy" have two descriptions, each with the equation for its scope. The left one is eliminated first.
- In {sgʻR}ʻy the inner description has "α(sgʻR)y" for its scope (`xDD`).

## 4. Types

- **R** is given by a significant function of any order that determines it (`Rl G a b`), as in ∗21 to ∗31. In xRy, x has the type a and y the type b, which may differ.
- **α** in αR⃗y is a class of terms of the type a, **A** in "A sg R" a relation of such classes to terms of the type b. Both are given by functions of any order.
- sg is ambiguous in type, as every such sign in PM. In ∗32·24 the sg on the left is for relations of the types b, a and the gs on the right for a, b.

## 5. Premisses

| | |
|---|---|
| Cal | as for ∗31, at each type that a class or relation of the proposition has |
| "Conv11" | ∗12·11 at "yRx", for any R. Strict comprehension gives it |
| "Arr11" | ∗12·1 at "xRy" as a function of x, and ∗12·11 at "α = x̂(xRy)" as a function of α and y |
| "Sg11" | ∗12·11 at "A = R⃗" (or "A = R⃖") as a function of A and R |
| "RdC" | ∗12·1 or ∗12·11 at the letter named |
| ∗13·16 | at the type of x, in ∗32·4 ·41 only |
| ∗13·101 | at "xRy" as a function of x, in ∗32·4 only |

**What comprehension by order gives** (`Star32Premisses.lean` §1). "α = x̂(xRy)" and "A = R⃗" are of too high an order as they stand, since "=" is ∗13·01 and has an apparent variable for functions. They are equivalent to expressions without "=" that are low enough.
"xRy" as a function of x still contains y. Comprehension by order gives it if **y is of no higher order than x**; for R⃖ it is the other way about. Where that fails, the proofs here take ∗12·1 instead (`arr11_order`, `sg11_order`, `arr11_red`, `sg11_red`). The condition is sufficient. That nothing less will do is not shown.

## 6. Readings that are ours

- **"p ≡ q ≡ r"** in ∗32·132 ·133 ·16 is "p ≡ q . q ≡ r", as at ∗30·33.
- **Propositions of ∗14, ∗20, ∗21 and ∗30 for classes and relations** are proved for them in `Star32Kit.lean` (`g14_21`, `g20_59`, `g21_3`, `g21_3b`, `g30_3`, `g30_4`). PM quote them by the number of the original (p. 206).
- **"x, y ∈ R⃗ʻz"** in ∗32·4 is x ∈ R⃗ʻz . y ∈ R⃗ʻz.
- **"(1) . (2) . ⊃⊢. Prop"** and the like are ∗1 to ∗5.
