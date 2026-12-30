# ∗31: pages, definitions, scopes, types and premisses

30 December 2026 · Claude (AI-assisted) · provisional. Results are in `ROUTES.md`.

## 1. The pages

∗31 is on pp. 251–254 of the first edition (1910). I read all four once, on the scan of the Michigan copy, beside the transcription at Project Gutenberg (no. 78050). There is one difference in a reference, at ∗31·16: the page has "∗21·35" in the 2nd and in the 4th line, and the transcription has ∗23·35 in the 2nd and ∗21·35 in the 4th. PM's correction of 1912, below, has ∗23·35 in both. The transcription has thus taken in half of it. I found no other difference that matters.

| | |
|---|---|
| Introduction | pp. 251–252, with ∗31·13 ·32 ·33 ·11 ·131 set out in advance |
| Definitions | 2: ∗31·01 ·02 (p. 252) |
| Propositions | 25: ∗31·1 to ·15 (p. 252), ·16 to ·33 (p. 253), ·34 to ·52 (p. 254) |
| Printed demonstrations | 10: ∗31·101 ·12 ·14 ·16 ·21 ·23 ·32 ·33 ·34 ·51 |
| "Similar proof" | 3: ∗31·15 (to ·14), ·22 (to ·21), ·24 (to ·23) |
| References only | 12 |

The "Additional errata to Volume I" in Vol. II (1912), read on the image, have one entry for these pages: "p. 253, 2nd and 4th lines of Dem. of ∗31·16, for '∗21·35' read '∗23·35'."

## 2. Definitions

| PM | Lean | |
|---|---|---|
| ∗31·01 Cnv = Q̂P̂{xQy .≡ₓ,ᵧ. yPx} | `CnvF`, `CnvR` | `star31_01`, by "rfl" |
| ∗31·02 P̆ = x̂ŷ(yPx) | `Kls.cnv` | `star31_02`, by "rfl" |

"Q Cnv P" (`Kls.isCnv`) is ∗21·02 and ∗21·08 at Cnv: (∃F) : xQy .≡ₓ,ᵧ. yPx .≡_{Q,P}. F!(Q,P) : F!(Q,P). F is a function of two relations.

**CnvʻP** is a description of a relation, by ∗30·01 with ∗14·01 (∗21·072). There is no term for it in Lean, only the propositions in which it stands: `CnvD P h` for "[CnvʻP] . h(CnvʻP)", and `CnvE P` for "E! CnvʻP". Lean checks these by "rfl" (`dis31_12`).

## 3. Scopes

- The scope of CnvʻP is the smallest everywhere. In "CnvʻP ∩̇ CnvʻQ" it is "x(CnvʻP)y" (`cnvM`), so that the relation is x̂ŷ{x(CnvʻP)y . x(CnvʻQ)y}, by ∗23·02 (`dis31_14`). In "Cnvʻ(P ∩̇ Q) = …" it is that equation.
- **CnvʻCnvʻP** is Cnvʻ(CnvʻP), by ∗30·02. The outer Cnvʻ is eliminated first and CnvʻP after it (`Cnv2D`).
- Q and P in "xQy .≡ₓ,ᵧ. yPx" have the smallest scope.

## 4. Types

- **P** is given by a significant function of any order that determines it (`Rl G a b`), as in ∗21, ∗23, ∗25 and ∗30. In xPy, x has the type a and y the type b. They may differ, and P̆ is then of the type b, a.
- **f in ∗31·51 ·52** is a function of relations of one type. (P) . fP̆ and (P) . fP then have variables of different types if a and b differ. `RelFn` is the function together with what is asked of it:
  - two formulas, fR with R a predicative variable of the type a, b and fR̆ with R one of the type b, a, each well typed ("tv", "tw"), and fR well formed for every R ("ok");
  - the two correspondences: the first formula, opened at a letter R, is fR ("open_v"), and the second, opened at a letter R of the type b, a, is fR̆ ("open_w");
  - fR .≡. fS for equal relations R and S, which is ∗21·18 ("ext").

  So ∗31·51 ·52 are proved for functions that come with these. `ofF` gives them for every function of predicative functions, by ∗21·01, and `RelFn.not` for ∼f.

## 5. Premisses

| | |
|---|---|
| Cal | as for ∗25: with ∗21·3, ∗13·101 through "xRy", ∗13·15, and ∗12·11 at the functions R ∩̇ S and so on only |
| "Conv11" | ∗12·11 at "yPx", for any P. Strict comprehension gives it |
| "Cnv11" | that, and ∗12·11 at "xQy .≡ₓ,ᵧ. yPx" as a function of Q and P. Comprehension by order gives it, and ∗12·11 |
| "RdC" | ∗12·11 at the letter named |
| ∗13·16 | at the type of y, in ∗31·17 only |

## 6. Readings that are ours

- **"p ≡ q ≡ r"** in ∗31·132 is "p ≡ q . q ≡ r", as at ∗30·33.
- **Propositions of ∗14 and ∗30 for relations** are proved for relations in §2 of `Star31.lean` (`r14_21`, `r14_122`, `r30_3`, `r30_31`, `r30_4`). PM quote them by the number of the original (p. 206).
- **The order of the variables.** Lean has x before y as PM do. In a line about "yPx" for all x and y, x is of the type b.
- **The letters x and y exchanged** in a line that is asserted (`swapped`), as from "x(P ∩̇ Q)y .≡. xPy . xQy" to "y(P ∩̇ Q)x .≡. yPx . yQx", are only other names for real variables. That is not the exchange of ∗11·2.
- **"(1) . (2) . ⊃⊢. Prop"** and the like are ∗1 to ∗5.
