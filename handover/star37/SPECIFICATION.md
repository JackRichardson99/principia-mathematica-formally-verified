# ∗37: pages, definitions, scopes, types and premisses

30 December 2026 · Claude (AI-assisted) · provisional. Results are in `ROUTES.md`.

## 1. The pages

∗37 is on pp. 293–310 of the first edition (1910). I read all of them on the scan of the Michigan copy, beside the transcription at Project Gutenberg (no. 78050), and looked for entries in the errata of Volume I and in the "Additional errata to Volume I" in Vol. II (1912). Another Claude read them again, on the same images, and corrected two page numbers and three notes. So the two readings are not independent. On p. 305 the scan is damaged at "∗5·32" and "∗37·1" in the proof of ∗37·6; what is left fits those numbers.

| | |
|---|---|
| Summary | pp. 293–296, with definitions and some twenty propositions set out in advance |
| Definitions | 6: ∗37·01 to ·05 (p. 296), ·371 (p. 303). ·03 and ·371 only say how a sign is read |
| Propositions | 132: ∗37·1 to ·82 (pp. 296–310) |
| Printed demonstrations | 50 |
| References only | 65 |
| "Proof as in ∗n" or "Similar proof" | 17 |

**The page and the transcription.** These are faults of the transcription only; the records follow the page.

| Where | Page | Transcription |
|---|---|---|
| ∗37·2, last line | x ∈ P“α | αP“α |
| ∗37·202 | α | a Latin a |
| ∗37·24, fourth line | (∃y, β) | (∃x, β) |
| ∗37·29 | R̆“Λ | R̆ʻΛ |
| ∗37·311 ·341 | the brackets of (Q̆)_∈ and {Cnvʻ(P \| Q)}_∈ | wanting or misplaced |
| ∗37·501, last lines | R̆“R“β | R“R“β |
| ∗37·66, third line | (∃γ) | (∃y) |
| ∗37·76, first line | α | a Latin a |

**On the page, and ours to judge:** see `ROUTES.md`, §3, "Misprints in demonstrations".

**The sentence on p. 308,** before ∗37·7: "It will be observed that the hypothesis E!! R⃗“β or E!! R⃖“β is always verified, in virtue of ∗32·12·121. Hence the following applications of ∗37·6 ff.:" See `ROUTES.md`, §3.

## 2. The definitions

| PM | Lean | |
|---|---|---|
| ∗37·01 R“β = x̂{(∃y) . y ∈ β . xRy} | `R “ β` | `star37_01`, `dis37_01` |
| ∗37·02 R_∈ = α̂β̂(α = R“β) | `rE`, `reF` | `reF_at` |
| ∗37·03 R̆_∈ = CnvʻR_∈ | a rule about brackets: "R̆_∈" is Cnvʻ(R_∈), and (R̆)_∈ is written with brackets | none |
| ∗37·04 R“ʻκ = R_∈“κ | `im` at `rE` | `dis37_04` |
| ∗37·05 E!! R“β .=: y ∈ β .⊃ᵧ. E! Rʻy | `EE` | `dis37_05` |
| ∗37·371 R_∈² = (R_∈)² | a rule about brackets | none |

"“" is PM's sign for the plural, and "“ʻ" for the triple, printed with three commas. **R“β is no description:** it is an abstract, by (∗37·01), for any R and β. "R_∈ʻβ" is one.

## 3. Scopes

- A description has the smallest scope everywhere, that is, the smallest proposition in which it stands. In "RʻSʻz = P“Qʻz" it is the equation, for Qʻz too (∗37·355), since "P“Qʻz" is no proposition.
- "ψ(Rʻy)" in ∗37·63 ·64 has the description within ψ, with ψ for its scope.
- "α ∩ R⃖ʻx" and "R⃗“ᗡʻR" are classes in which a description stands, by the definition of the class.

## 4. Types

- **R has terms of any two types** where the words allow, and β the type of its relata.
- ∗37·25 to ·28 and ·43 to ·441 likewise. ∗37·36 to ·39, with R², ∗37·41 and ∗37·413, with R⥏α, and ∗37·47, are about relations between terms of one type.
- ∗37·73 ·731 give β to the referents and to the relata of R, so that these are of one type. The Λ’s of ·731 are not all of one type, as PM remark on p. 309.
- **Classes for terms:** `Kd` says of each type whether its terms are individuals, functions and the like, or classes. The proofs from ∗37·6 on hold for both.
- R, P, Q and α, β, κ are given by significant functions of any order that determine them.

## 5. Premisses

| | |
|---|---|
| Cal | as for ∗31 to ∗36, at each type that a class or relation of the proposition has |
| "Img11" | ∗12·1 at (∃y) . y ∈ β . xRy, as a function of x: that R“β exists |
| "Cyl11", "Prod11", "Conv11", "Cnv11", "Arr11", "Sg11", "D11", "D1" | as in ∗31 to ∗36 |
| "RdC" | ∗12·1 or ∗12·11 at the letter named |
| "Red12" | ∗12·1 and ∗12·11 at every function of the types concerned: used for the 66 propositions of `star37_redK1` to `star37_redK4`, whose arguments may be terms or classes |

## 6. Readings that are ours

- **"Similar proof"** goes to the nearest demonstration before it.
- **"(α↿R)↾β"** at ∗37·411 ·412 is within the scope of "Dʻ": PM print "Dʻ(α↿R)↾β" and "DʻR↾(α ∩ β)" there without the outer brackets, and mean the domain of the whole.
- **The model's references at an "as in" route** are changed as the analogy asks; `LOCAL-FIDELITY.csv` says how.
- **"Hp"** in a line is the hypothesis of the proposition.
- **"(1) . (2) . ⊃⊢. Prop"** is ∗1 to ∗5.
