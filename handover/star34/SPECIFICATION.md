# ∗34: pages, definitions, scopes, types and premisses

30 December 2026 · Claude (AI-assisted) · provisional. Results are in `ROUTES.md`.

## 1. The pages

∗34 is on pp. 269–277 of the first edition (1910). I read all nine on the scan of the Michigan copy, some places twice, beside the transcription at Project Gutenberg (no. 78050), and compared them with the "Additional errata to Volume I" in Vol. II (1912).

| | |
|---|---|
| Introduction | p. 269, with ·2 ·21 ·25 ·26 ·34 ·36 ·41 set out in advance |
| Definitions | 4: ∗34·01 ·02 ·03 (p. 270), and ∗34·22 (p. 270), which has the number of a proposition |
| Propositions | 53: ∗34·1 to ·21 (p. 270), ·23 to ·29 (p. 271), ·3 to ·32 (p. 272), ·33 to ·361 (p. 273), ·37 to ·5 (p. 274), ·51 to ·63 (p. 275), ·7 to ·8 (p. 276), ·81 to ·85 (p. 277) |
| Printed demonstrations | 32 |
| "Similar proof", "Proof as in …" | 6: ∗34·203 ·24 ·26 ·28 ·351 ·703 |
| References only | 15 |
| Nothing printed | none |

**The page and the transcription.**

| Where | Page | Transcription |
|---|---|---|
| ∗34·2, 3rd line | ∗31·11 | ∗34·11 |
| ∗34·23, 1st line | ∗34·1 | the asterisk is left out |
| ∗34·34, the statement and line (2) | P \| Q; R \| S, P \| Q | P Q; R S, P Q: the bars are lost. On the page they are there, broken in the type |
| ∗34·6, 4th line | (∃z) . xRz . zSy : (∃z) . xSz . zSy | (∃z) . xRz . zRy : …, PM's own correction, worked in without a mark |
| ∗34·7 ·701 | Cnvʻ | the ʻ is left out |

**The errata of 1912 have one entry for these pages:** p. 275, ∗34·6, "for first S read R". It changes a letter and no reference.

**The errata in Volume I itself (1910)** have none, but one bears on them: p. 218, "for 'Λ' read 'Λ̇' [owing to brittleness of the type, the same error is liable to occur elsewhere]". It supports the dots that we supply in ∗34·301 ·302 ·32, and names none of these places.

**A second reading,** on the same images and by another Claude, was made before this record was opened. It agrees on all 57 statements, all printed references and all the slips below, and corrected the page of ∗34·5. A second copy of the volume has not been seen.

**Slips that PM do not correct:** S⃗ʻx for S⃗ʻz in ∗34·12; Λ for Λ̇ in ∗34·301 and, twice, in ∗34·32, and in the second line of ∗34·302; ∗10·41 at ∗34·34; ᗡʻP for ᗡʻQ in line (2) of ∗34·36; ∗33·161 for ∗33·16 at ∗34·37. `ROUTES.md` §3 has what I read in their place. The page and the transcription agree in all of them. Two stops are irregular on the page, and nothing depends on them: "(2) . (3)⊃" in ∗34·4, and ":⊃⊢" at the end of ∗34·63.

## 2. Definitions

| PM | Lean | |
|---|---|---|
| ∗34·01 R \| S = x̂ẑ{(∃y) . xRy . ySz} | `R.prod S` | `star34_01` |
| ∗34·02 R² = R \| R | `R.sq` | `star34_02` |
| ∗34·03 R³ = R² \| R | `R.cu` | `star34_02` |
| ∗34·22 P \| Q \| R = (P \| Q) \| R | `prod3` | `star34_22` |

- **R | S is a relation and no description.** It is an abstract, x̂ẑ{…}, for any R and S, by ∗21. That "x(R | S)z" says what it should is ∗21·3, with ∗12·11 at the letters R and S (∗34·1).
- **Where a factor is a description, the product still is none.** (CnvʻR̆) | S, in ∗34·202, is by ∗34·01 x̂ẑ{(∃y) . x(CnvʻR̆)y . ySz}, with the description inside (`prK`).
- **Cnvʻ(R | S)** is a description, by ∗30·01 (`CnvD`, `dis34_2`).

## 3. Scopes

- A description has the smallest scope everywhere. "Cnvʻ(R | S) = S̆ | R̆" is [Cnvʻ(R | S)] . Cnvʻ(R | S) = S̆ | R̆.
- "R⃖ʻx ∩ S⃗ʻz", "ᗡʻP ∩ DʻQ" and "DʻP ∪ ᗡʻQ" are classes in which the descriptions stand, by ∗22·02 ·03.
- "PʻQʻz" is Pʻ(Qʻz), one description within another, the inner one with the smaller scope (`EDs2`).
- "Rʻz = PʻQʻz" has the equation for the scope of both, the left one eliminated first. In ∗34·42 "(z)" has the whole equation for its scope, and the hypothesis is the whole of "(z) . Rʻz = PʻQʻz".
- In "R⃖ʻx = R⃖ʻy" each description has the equation for its scope (`eqL`).

## 4. Types

- **The middle variable.** In R | S the converse domain of R and the domain of S are of one type: "only significant when ᗡʻR and DʻS belong to the same type" (p. 269). x, y and z may be of three different types. Each proposition is stated with as many types as its words allow: four for ·21 ·29 ·361, three for most of the rest.
- **R² and R³** ask for x and y of one type: all of ·5 to ·63, ·73 and ·8 to ·85. So do ·302 ·38, with CʻP and CʻQ. ∗34·37 has only Cʻ(P | Q), and asks that x and z be of one type.
- **S | S̆ and S̆ | S** (·7 to ·703) are homogeneous for any S. So is R | R̆ in ·33.
- R, S, P, Q are given by significant functions of any order that determine them. The bound y is a variable of a predicative type.
- ∗34·42 is about R and P | Q for terms x and z of any two types.

## 5. Premisses

| | |
|---|---|
| Cal | as for ∗31 to ∗33, at each type that a class or relation of the proposition has |
| "Prod11" | ∗12·11 at "(∃y) . xRy . ySz", as a function of x and z, for R and S that have predicative functions |
| "Conv11", "Cnv11", "Arr11", "D11", "D1" | as in ∗31 to ∗33 |
| "RdC" | ∗12·1 or ∗12·11 at the letter named |
| ∗13·16, ∗13·101 | in ∗34·4 ·41 ·42 only |

**What comprehension by order gives** (`Star34Premisses.lean` §1). "(∃y) . xRy . ySz" has a bound y. Comprehension by order gives it, for R and S that have predicative functions, if **y is of no higher order than the higher of x and z** (`prod11_order`). For R² the three are of one type, and there is no condition.

## 6. Readings that are ours

- **"α = β = γ"** in ∗34·8 is "α = β . β = γ", and "p ≡ q ≡ r" in the lines is "p ≡ q . q ≡ r".
- **∗22·33 at descriptions** (·11 ·3) is ∗20·3 at the class itself, as was accepted for ∗33. That ∗12·1 may be had for it is shown by ∗20·57.
- **∗34·1 and ∗21·43 at (CnvʻR̆) | S** (·202 ·203) are taken at the relation that ∗34·01 makes of it, and at no description, so that ∗21·57 is not asked for (`ROUTES.md` §3).
- **∗11·2 at ∗34·51** is cited for an exchange of (∃w) and (∃z), where ∗11·23 has it for "∃". It gives it through (∗11·03) and (∗10·01) (`ROUTES.md` §3). So it was read at ∗33·24.
- **"R ⊍ S²"** and the like: ² binds closer than | and ⊍.
- **"(1) . (2) . ⊃⊢. Prop"** and the like are ∗1 to ∗5.
