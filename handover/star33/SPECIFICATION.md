# ∗33: pages, definitions, scopes, types and premisses

30 December 2026 · Claude (AI-assisted) · provisional. Results are in `ROUTES.md`.

## 1. The pages

∗33 is on pp. 260–268 of the first edition (1910). I read all nine once, on the scan of the Michigan copy, beside the transcription at Project Gutenberg (no. 78050), and compared them with the "Additional errata to Volume I" in Vol. II (1912), also on the image.

| | |
|---|---|
| Introduction | pp. 260–262, with ·13 ·131 ·132 ·14 ·16 ·24 ·4 ·43 ·431 ·5 ·51 set out in advance on p. 262, and ·12 ·121 ·122, ·2 ·21 ·22, ·41 ·42 in words |
| Definitions | 4: ∗33·01 to ·04, given on p. 260 and again on p. 262 |
| Propositions | 69: ∗33·1 to ·124 (p. 262), ·125 to ·182 (p. 263), ·2 to ·25 (p. 264), ·251 to ·28 (p. 265), ·29 to ·352 (p. 266), ·4 to ·45 (p. 267), ·46 to ·62 (p. 268) |
| Printed demonstrations | 28: ∗33·14 ·15 ·16 ·18 ·181 ·2 ·22 ·24 ·25 ·26 ·263 ·27 ·28 ·3 ·32 ·34 ·35 ·352 ·4 ·42 ·43 ·431 ·432 ·44 ·45 (on p. 268) ·47 ·5 ·6 |
| "Similar proof" | 8: ∗33·182 ·21 ·251 ·252 ·261 ·264 ·271 ·41 |
| "Proof as in …" | 5: ∗33·31 ·33 ·351 ·46 ·48 |
| References only | 15 |
| Nothing printed | 13: ∗33·101 ·102 ·103 ·111 ·112 ·121 ·122 ·131 ·132 ·151 ·152 ·61 ·62 |

**The page and the transcription.**

| Where | Page | Transcription |
|---|---|---|
| ∗33·16, 3rd line | ∗20·34 | ∗22·34, PM's own correction, worked in without a mark |
| ∗33·26, 2nd line | ∗21·34 | ∗23·34, the same |
| ∗33·02 on p. 262 | β = ŷ{(∃x) . xRy} | β̂ = …, an error of the transcription |
| ∗33·263, 2nd line | ∗10·28·27 | the dots are given as asterisks |
| ∗33·45, 6th line | ᗡʻR ∪ ᗡʻS, twice | ⊂ for the second ∪ |
| ∗33·61 ·62 | α = ᗡʻR, α = CʻR | "α =" is left out |

**The errata of 1912 have two entries for these pages:** p. 263, ∗33·16, and p. 265, ∗33·26, as above.

**Slips that PM do not correct:** ∗32·123 at ∗33·125; ∗21·33 twice at ∗33·25; ∗23·1 for an inclusion of classes at ∗33·263; the missing dots in ∗33·28 ·29 ·32. `ROUTES.md` §3 has what I read in their place. The page and the transcription agree in all of them.

## 2. Definitions

| PM | Lean | |
|---|---|---|
| ∗33·01 D = α̂R̂[α = x̂{(∃y) . xRy}] | `DOM` with `mD` | `star33_01` |
| ∗33·02 ᗡ = β̂R̂[β = ŷ{(∃x) . xRy}] | `DOM` with `mI` | `star33_02` |
| ∗33·03 C = γ̂R̂[γ = x̂{(∃y) : xRy .∨. yRx}] | `DOM` with `mC` | `star33_03` |
| ∗33·04 F = x̂R̂{(∃y) : xRy .∨. yRx} | `EF` | `star33_04` |

- **D, ᗡ and C are made in one way**, from a function of two terms (`Mk`): "xRy", "xRy" as a function of y and x, and "xRy .∨. yRx". The proofs common to them are given once.
- **"αDR"** (`isD`) is ∗21·02 with ∗21·08, for a function of a class and a relation. **"xFR"** (`xF`) is the same for a function of a term and a relation.
- **DʻR, ᗡʻR, CʻR** are descriptions, by ∗30·01 with ∗14·01. There is no term for them in Lean, only the propositions in which they stand: `DoD W R h` for "[DʻR] . h(DʻR)", `DoE W R` for "E! DʻR" (`dis33_11`).
- **D⃖ʻα** is ∗32·02 at D, a class of relations; `inL` is "R ∈ D⃖ʻα".

## 3. Scopes

- A description has the smallest scope everywhere. "x ∈ DʻR" (`xIn`) is [DʻR] . x ∈ DʻR.
- "DʻR ⊂ DʻS" is x ∈ DʻR .⊃ₓ. x ∈ DʻS, by ∗22·01. "DʻR ∪ DʻS" is ẑ(z ∈ DʻR .∨. z ∈ DʻS), by ∗22·03, and "DʻR ∩ DʻS" the like, by ∗22·02 (`cupX`, `capX`, `dis33_C`).
- "DʻR = ᗡʻR" has two descriptions, each with the equation for its scope, the left one eliminated first.
- **"Rʻy = Sʻy" in ∗33·45 is as PM say on p. 268:** the scope of both is the equation, "and Rʻy is to have the larger scope" (`ddF`).
- In "x̂{∃! R⃖ʻx}" the description stands within the class, x being the variable of the class (`exR`), and so in ∗33·42 (`exU`).

## 4. Types

- **R** is given by a significant function of any order that determines it (`Rl G a b`). In xRy, x has the type a and y the type b.
- **D and ᗡ are for any two types.** **C and F ask for a homogeneous R**, as PM say on pp. 260 and 262. So ∗33·16, for one, is about relations of terms of one type.
- **α, β, γ** are classes given by functions of any order. In ∗33·431 "(β)" is a quantifier for predicative functions, by ∗20·07.
- D, ᗡ, C and F are ambiguous in type. In ∗33·44 the D of DʻR and that of DʻR̆ are of different types, if x and y are.

## 5. Premisses

| | |
|---|---|
| Cal | as for ∗31 and ∗32, at each type that a class or relation of the proposition has |
| "D11", "DF11" | ∗12·11 at the function by which D, ᗡ, C (or F) is defined |
| "D1" | ∗12·1 at "(∃y) . xRy" as a function of x, for an R that has a predicative function |
| "DL11" | ∗12·11 where ∗32·02 puts a function at D, and ∗12·1 at "αDR" as a function of R; ∗33·6 ·61 ·62 only |
| "Conv11", "Arr11" | as in ∗31 and ∗32 |
| "RdC" | ∗12·1 or ∗12·11 at the letter named |
| ∗13·16, ∗13·101 | in ∗33·45 ·46 only |

**What comprehension by order gives** (`Star33Premisses.lean` §1). "α = x̂{(∃y) . xRy}" is of too high an order as it stands, since "=" is ∗13·01. It is equivalent to an expression without "=" that is low enough (`domL_eq`). So D, ᗡ, C and F are had whatever the orders of x and y.
"(∃y) . xRy" as a function of x has a bound y. Comprehension by order gives it if **y is of no higher order than x**; for ᗡ it is the other way about, and for C there is no condition.

## 6. Readings that are ours

- **"p ≡ q ≡ r ≡ s"** in ∗33·24 ·241 is "p ≡ q . q ≡ r . r ≡ s", and **"α = β = γ = δ"** in ∗33·272 ·28 ·29 is "α = β . β = γ . γ = δ".
- **"x, y ∈ CʻR"** is x ∈ CʻR . y ∈ CʻR.
- **∗22·33 ·34 at descriptions** are ∗20·3 at the class itself. That ∗12·1 may be had for it is shown by ∗20·57 (`ROUTES.md` §3).
- **∗33·103** has no printed proof. That it goes as ∗33·1 is our conjecture (`ROUTES.md` §2).
- **∗30·41 at ∗33·47 ·48** is for relations whose values are classes, and is proved for them (`l3041`).
- **"(1) . (2) . ⊃⊢. Prop"** and the like are ∗1 to ∗5.
