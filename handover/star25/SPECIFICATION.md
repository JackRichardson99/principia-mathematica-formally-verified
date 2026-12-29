# ∗25: pages, definitions, types and premisses (CC-181)

28 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex. Results are in `ROUTES.md`.

## 1. The pages

∗25 is on pp. 241–243 of the first edition (1910). I read them once, on the scan of the Michigan copy, beside the transcription at Project Gutenberg (no. 78050).

| | |
|---|---|
| Definitions | 3: ∗25·01 ·02 ·03 (p. 241) |
| Propositions | 70: ∗25·1 to ·12 (p. 241), ·13 to ·44 (p. 242), ·45 to ·63 (p. 243) |
| Printed demonstrations, references | none |

PM say (p. 241): "This number contains the analogues, for relations, of the definitions and propositions of ∗24. Proofs will not be given, as they proceed precisely as in ∗24." They give "the analogues of all propositions in ∗24, with the same numeration (except for the integral part)", and
"All the remarks made in ∗24 apply, *mutatis mutandis*". The numbers do agree, one for one.

### Two misprints

| | The page has | PM's own correction | Proved |
|---|---|---|---|
| ∗25·37, p. 242 | xRy . **zRw** .⊃ₓ,ᵧ,z,w: x ≠ z .∨. y ≠ w | "for 'zRw' read 'zSw'" | as corrected |
| ∗25·412, p. 242 | Q ⋐ P . **R** ⋐ Q .⊃. (P ∸ Q) ⊍ (Q ∸ S) = P ∸ S | "for 'R' read 'S'" | as corrected |

The corrections are in the "Additional errata to Volume I", printed in the front matter of Vol. II (1912; Wikimedia Commons, scan of Vol. II, leaf 14), which I read on the image. The errata in Vol. I itself have nothing for ∗25. The transcription prints the corrected readings without saying so.
The same list confirms our earlier emendation of ∗23·81. It does not list ∗22·84, ∗22·85 or ∗23·45.

## 2. Definitions

| PM | Lean | |
|---|---|---|
| ∗25·01 V̇ = x̂ŷ(x = x . y = y) | `Vc` at two arguments | `star25_01`, by "rfl" |
| ∗25·02 Λ̇ = ∸V̇ | `Lc` | `star25_02`, by "rfl" |
| ∗25·03 ∃̇!R .=. (∃x,y) . xRy | `Kls.ex` | `star25_03`, by "rfl" |

`star25_ops` says that R ⋐ S, R ∩̇ S, R ⊍ S, ∸R, R ∸ S, R = S and xRy are the signs that were defined for ∗21 and ∗23. No definition is implemented by an equivalence, so nothing has to be documented on that account.

## 3. Types

- **A relation** R is given by a significant function ψ(x,y), of any order, that determines it (`Rl G a b`), as in ∗21 and ∗23. x has the type a, and y the type b. They may differ, and must be predicative.
- **V̇ and Λ̇ are ambiguous as to type,** in both places. In Lean they have a and b for parameters.
- **P, Q, R, S in one proposition** have the same a and b. ∗25·3 and so on have no sense otherwise.
- **"(R)"** in ∗25·11 and ·12 is over predicative functions of x and y.
- **κ** in ∗25·63 is a class of relations.

## 4. Premisses

"Cal" is as for ∗24, at two arguments: the calculus closed under its rules, real variables enough of each type, ∗21·3, ∗13·101 through "xRy", ∗13·15, and ∗12·11 at R ∩̇ S, R ⊍ S, ∸R, V̇, x̂ŷ(xRy) and x̂ŷ ∼φ(x,y) only. Strict comprehension gives it (`cal_2_strict`), and so do ∗12·1 and ∗12·11 at
expressions (`cal_2`). "RdC" is ∗12·11 at one letter.

∗25·37 has besides: ∗13·16 for x and for y, and ∗13·101 at xSy in each place (`Subs2`). From names of functions, "φ!(x,y)", it comes by ∗21·01 (`subs2_of_names`).

## 5. Readings that are ours

- **"R ∼∈ κ", "Λ̇ ∈ κ"** in ∗25·63: the scope of each relation is the smallest that will do.
- **"p ≡ q ≡ r"** in ∗25·4 is "p ≡ q . q ≡ r", as in ∗24·4.
- **⊃ₓ,ᵧ,z,w** in ∗25·37 is over x, y, z, w, in this order.
