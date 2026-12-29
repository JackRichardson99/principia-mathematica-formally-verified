# ∗23, the calculus of relations: inventory (CC-159)

26 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Start with `ROUTES.md` for the results. The full table is
`STAR-23-INVENTORY.csv`.

## 1. What is on the pages

∗23 is on pp. 226–228 of the first edition (1910). I read the three pages once, on the scan of the Michigan copy at Wikimedia Commons, and
compared them with the transcription at Project Gutenberg (no. 78050).

| | |
|---|---|
| Definitions | 7: ∗23·01 ·02 ·03 ·04 ·05 ·53 ·71 |
| Propositions | 72: ∗23·1 to ·95, with the same numbers as in ∗22 |
| Printed demonstrations | **none** |
| Printed references | **none** |

All that is said of the proofs is on p. 226:

> The definitions and propositions of this number are to be exact analogues of those of ∗22. … Proofs will be omitted in the
> present number, as they are precisely analogous to those of analogous propositions in ∗22.

So the "demonstration" of ∗23·N is that of ∗22·N, read for two variables. The table gives the citations of ∗22·N beside those that take their place.

## 2. Conventions

- **Capital letters.** "In this number, as always in future, capital Latin letters stand for expressions of the form x̂ŷφ!(x, y), or, where they are
  not being used as apparent variables, for x̂ŷφ(x, y)" (p. 226). So a variable relation under a quantifier is predicative (∗23·6 ·94 ·95), and a real one
  need not be.
- **Letters.** R, S, T for α, β, γ. In ∗23·49 ·72 ·73 ·74, P, Q, R, S for α, β, γ, δ.
- **Signs.** ⋐, ∩̇, ⊍, ∸ for ⊂, ∩, ∪, −. "Similar remarks apply to these definitions as to those of ∗22" (p. 226).
- **Two variables.** "(x)" of ∗22 becomes "(x, y)", as PM say for ∗21 (p. 212): propositions of ∗11 for those of ∗10, and ∗12·11 for ∗12·1.

## 3. Where the statements differ from those of ∗22

I put the letters and signs of ∗23 into all 79 statements of ∗22 by a program and compared the results with the pages. Four differ.

| | ∗22 | ∗23, as printed | |
|---|---|---|---|
| ·45 | ≡ | R ⋐ S . R ⋐ T .**⊃**. R ⋐ S ∩̇ T | Weaker, and true. Proved as printed; `p23_45_lines` gives ≡ as well |
| ·81 | α ⊂ β .≡. −β ⊂ −α | R ⋐ S .≡. **∸R ⋐ ∸S** | **Misprint.** The two sides of the second ⋐ are exchanged |
| ·84, ·85 | ∨ between classes, a misprint | ⊍ | Right in ∗23. This supports the emendation made in ∗22 |

**∗23·81 as printed is false, not merely unproved.** It is not derivable with any comprehension and reducibility studied here (`star23_81_printed`), and its denial
is derivable for one R and one S (`star23_81_refuted`). ∗22·81 has the right form.

## 4. Uncertainties of the text

| | |
|---|---|
| ∗23·81 | Read by me alone, on one copy, at high magnification. The transcription has the right form without a note. The errata of Vol. I, as the transcription gives them, do not mention it. **A second reader is wanted.** The errata of the later volumes and the second edition were not seen: the host of the scan is not reachable from here |
| ∗23·45 | ⊃ on the page (227) and in the transcription, and not in the errata of Volume II. Whether PM meant ≡ cannot be told. ∗23·74 and ∗25·47 need the converse (`ROUTES.md` §10) |
| ∗23·02 | The transcription lacks the first R. The page has it |
| ∗23·86 | No stop after the number on the page. Harmless |

∗23·36 ·37 ·38 state that R ∩̇ S, R ⊍ S and ∸R are members of Rel.
