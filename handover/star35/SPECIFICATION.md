# ∗35: pages, definitions, scopes, types and premisses

30 December 2026 · Claude (AI-assisted) · provisional. Results are in `ROUTES.md`.

## 1. The pages

∗35 is on pp. 278–290 of the first edition (1910). I read all thirteen on the scan of the Michigan copy (another Claude read them again, on the same images, and corrected four points of the records), beside the transcription at Project Gutenberg (no. 78050), and compared them with the "Additional errata to Volume I" in Vol. II (1912).

| | |
|---|---|
| Introduction | pp. 278–280, with ∗35·01 ·04 and sixteen propositions set out in advance (·21 ·31 ·354 ·412 ·452 ·48 ·52 ·61 ·64 ·65 ·66 ·7 ·71 ·82 ·85 ·86) |
| Definitions | 8: ∗35·01 ·02 ·03 ·04 ·05 (p. 280); ·24 ·25 (p. 281) and ·27 (p. 282), which have the numbers of propositions |
| Propositions | 97: ∗35·1 to ·12 (p. 280), ·13 to ·23 (p. 281), ·26 to ·412 (p. 282), ·413 to ·461 (p. 283), ·462 to ·53 (p. 284), ·61 to ·68 (p. 285), ·7 to ·76 (p. 286), ·81 to ·831 (p. 287), ·832 to ·882 (p. 288), ·89 to ·92 (p. 289), ·93 to ·942 (p. 290) |
| Printed demonstrations | 38 |
| "Similar proof", "Proof as in …", "Proof similar to that of …" | 29; nine of them name no number |
| References only | 24 |
| Nothing printed | 6: ∗35·101 ·102 ·103 ·472 ·473 ·474 |

**The page and the transcription.**

| Where | Page | Transcription |
|---|---|---|
| ∗35·01, in the introduction, p. 278 | α↿R | the hook is turned, ↾ |
| ∗35·26 | {(α↿R) \| S}↾β | a bracket too many |
| ∗35·89, in the statement | = (β↑γ) | = (α↑γ), PM's own correction, worked in without a mark |

**The errata of 1912 have one entry for these pages:** p. 289, ∗35·89, "α↑γ" for "β↑γ". It changes a letter and no reference. The errata in Volume I itself have none.
**A slip that PM do not correct:** the second "Dʻ" in line (1) of ∗35·9, for ᗡʻ. The page and the transcription agree in it.
∗35·832 has no "⊢" on the page.

**Two remarks in the introduction that bear on the routes.** P. 278, after ∗35·01: "with similar definitions for R↾α and α↿R↾β". It speaks of definitions, not of proofs. P. 280, after ∗35·82: "Owing to this proposition, the properties of α↑β can be deduced from the already proved properties of α↿R↾β, by putting R = V̇." No route that PM print after it is put so, and it cannot serve ∗35·103, which ∗35·82 cites. No class rests on either.

## 2. Definitions

| PM | Lean | |
|---|---|---|
| ∗35·01 α↿R = x̂ŷ(x ∈ α . xRy) | `α ↿ R` | `star35_01` |
| ∗35·02 R↾β = x̂ŷ(xRy . y ∈ β) | `R ↾ β` | `star35_01` |
| ∗35·03 α↿R↾β = x̂ŷ(x ∈ α . xRy . y ∈ β) | `bim α R β` | `star35_01` |
| ∗35·04 α↑β = x̂ŷ(x ∈ α . y ∈ β) | `α ⇑ β` | `star35_01` |
| ∗35·05 Rʻx↑β = (Rʻx)↑β | none | a rule about brackets: "The last definition serves merely for the avoidance of brackets". Used at ·881, where "DʻR↑β" is (DʻR)↑β (`upD`), and not cited there |
| ∗35·24 α↿R \| S = (α↿R) \| S | `limP α R S` | `star35_24` |
| ∗35·25 S \| R↾β = (S \| R)↾β | `limQ S R β` | `star35_24` |
| ∗35·27 α↿R \| S↾β = (α↿R \| S)↾β | `limPQ α R S β` | `star35_24` |

- **The four relations are no descriptions.** Each is an abstract, by ∗21, for any α, R and β. That "x(α↿R)y" says what it should is ∗21·3 (∗35·1).
- **"α↿R↾β" is a third relation,** and not (α↿R)↾β; that they are the same is ∗35·21.
- "x ∈ α . xRy . y ∈ β" is taken as (x ∈ α . xRy) . y ∈ β.

## 3. Scopes

- A description has the smallest scope everywhere. In "Dʻ(α↿R) = α ∩ DʻR" and "Cnvʻ(α↿R) = R̆↾α" it is the equation.
- "α ∩ DʻR", "(α ∩ DʻR)↿R", "R↾DʻS", "ᗡʻR↿S", "DʻR↑β" and "α↑ᗡʻR" are a class and relations in which the description stands, by ∗22·02 and ∗35·01 ·02 ·04.
- In "φ{(R↾β)ʻy} .≡. y ∈ β . φ(Rʻy)" (·7) the scopes are the two φ's. At ·71 "Rʻy = Sʻy" has the equation for the scope of both, the left one eliminated first.
- At ·93 to ·942 "φ(DʻR)" is [DʻR] . φ(DʻR), within (R) or (∃R). In "∼φ(DʻR)" the scope within or without "∼" makes a difference, and ∗14·32 is wanted for it.

## 4. Types

- x and y may be of two different types, and z of a third. Each proposition is stated with as many types as its words allow.
- **One type for all terms** at ·68 ·892 ·895, for the square, and at ·9 to ·942. Those with Cʻ ask for it. ·93 ·94 (Dʻ) and ·931 ·941 (ᗡʻ) are proved for R between terms of one type, since α↑α is such.
- ∗33·241 is taken for x and y of any two types at ·641 ·642 ·75, as PM do.
- R, S, P and α, β, γ are given by significant functions of any order that determine them.

## 5. Premisses

| | |
|---|---|
| Cal | as for ∗31 to ∗34, at each type that a class or relation of the proposition has |
| "Cyl11" | ∗12·11 at "x ∈ α" and at "y ∈ β", each as a function of x and y |
| "Prod11", "Conv11", "Cnv11", "D11", "D1" | as in ∗31 to ∗34 |
| "RdC" | ∗12·1 or ∗12·11 at the letter named |
| ∗13·16, ∗13·101 | in ∗35·71 only |

**∗12·11 at the four relations is got from "Cyl11".** A product of functions that have predicative functions has one, by ∗23 (`Star35Kit.lean`). So R need have none for α↿R to have one, unless the proposition asks it of R. And comprehension by order gives "Cyl11" on no condition (`cyl11_order`): x̂(x ∈ α) has a predicative function g!x̂ by ∗20, and "g!x, for every y" is of no higher order than x and y together.

## 6. Readings that are ours

- **"α = β = γ"** is "α = β . β = γ", as for ∗34. So ·16 ·17 ·18 ·21 ·26 ·75 ·76 ·9.
- **"R | α↿S"** at ·354 is R | (α↿S), as its third line has it. ∗35·24 is about "α↿R | S".
- **"R ∩̇ α↿S"** (·16), "R ∩̇ S↾β" (·17), "α↿R ⊍ α′↿R" and the like: ↿ and ↾ bind closer than ∩̇, ⊍ and =.
- **"∗35·891 α/β"** at ·892 is ∗35·891 with α for β.
- **∗22·33 at descriptions** (·35 ·61 ·471) is ∗20·3 at the class itself, as was accepted for ∗33.
- **∗10·1 at ·93** is taken for a relation, α↑α, which has a predicative function by "Cyl11". PM quote propositions of ∗10 so for classes and relations.
- **"(1) . (2) . ⊃⊢. Prop"** and the like are ∗1 to ∗5.
