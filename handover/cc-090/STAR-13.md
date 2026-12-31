# ∗13 in the historical calculus (CC-079, CC-080)

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `HistoricalStar13.lean`, `HistoricalRoutes.lean`. Table: `STAR-13-HISTORICAL.csv`.

## 1. The classification stands

Twenty-five propositions, derived again in `HTrace` for any closed theory.

| Class | Propositions | Needs | Lean |
|---|---|---|---|
| **six** | ·1 ·15 ·17 ·18 ·19 ·3 | nothing beyond the rules | `six` |
| **seven** | ·11 ·16 ·171 ·172 ·181 ·182 ·183 | ∗13·16; each gives it back | `seven`, `seven_back` |
| **twelve** | ·101 ·12 ·13 ·14 ·191 ·192 ·193 ·194 ·195 ·196 ·21 ·22 | ∗13·101 at the condition concerned, and ∗13·16; each gives ∗13·101 back (·191, ·192 and ·21 with ∗13·16) | `twelve`, `twelve_two`, `twelve_back`, `two_back` |

∗13·101 at a function of lowest order counts with the six; the class "twelve" concerns
the others.

## 2. What changes is what supplies the premisses

| Premiss | Supplied by | Not supplied by |
|---|---|---|
| ∗13·16 | strict comprehension (`strict_symm`); or ∗12·1 for expressions, without comprehension (`expressions_symm`) | the letter form alone (`letters_not_symm`) |
| ∗13·101 at every expression | ∗12·1 for expressions (`expressions_subs`) | strict comprehension with ∗12·1 at letters: fails at f(x̂, c) (`letters_not_subs`) |
| ∗13·101 at function letters | ∗12·1 at letters (`letters_subs`) | |

∗12·1 remains more than is needed: ∗13·101 at all expressions, with comprehension,
does not give it back (`subs_not_reducibility`).

## 3. Three demonstrations (CC-080)

Kept apart: the printed route, another route, and what the proposition needs.

**∗13·192** (p. 179)
- *Printed* (`printed_192`): ∗13·15, ∗13·13, and at line (2) a step from b = c to c = b.
  That step is ∗13·16, and it is **not cited**.
- *Other* (`other_192`): take the hypothesis at c. Then c = b comes directly, without
  ∗13·16.
- *Needs*: ∗13·101 at ψ, in the class "twelve". ∗13·16 belongs to the route.

**∗13·21, ∗13·22** (pp. 179–180)
- *Printed* (`printed_21`, `printed_22`): ∗11·62 or ∗11·55; then ∗13·191 or ∗13·195 at an
  expression in z that itself contains "(w)" or "(∃w)"; then the same at φ(x, w).
- *Extra dependency*: the first application is at an expression that is no matrix
  (`printed_step_not_matrix`), even when φ is predicative. PM's ∗13·191 rests there on
  ∗12·1.
- *That is not a mathematical need*: ∗13·101 at φ(z, w) for each w gives it at the
  longer expressions (`inner_steps`).
- *Other*: for a predicative φ strict comprehension suffices, without ∗12·1
  (`star13_21_strict`).
