# ∗30: pages, definitions, scopes, types and premisses

29 December 2026 · Claude (AI-assisted) · provisional. Second edition, after Codex's review. Results are in `ROUTES.md`.

## 1. The pages

∗30 is on pp. 245–250 of the first edition (1910). I read them once, on the scan of the Michigan copy, beside the transcription at Project Gutenberg (no. 78050).

| | |
|---|---|
| Introduction | pp. 245–248, with some propositions set out in advance |
| Definitions | 2: ∗30·01 ·02 (p. 248; also pp. 245, 246) |
| Propositions | 31: ∗30·1 to ·18 (p. 248), ·19 to ·4 (p. 249), ·41 to ·52 (p. 250) |
| Printed demonstrations | 5: ∗30·341 ·37 ·41 ·5 ·501 |
| References only | 26 |

No misprint was found in a statement. The "Additional errata to Volume I" in Vol. II (1912), read on the image, have nothing for pp. 245–250. One reference in the demonstration of ∗30·41, "∗14·13", may be meant for ∗14·131. That is a conjecture of ours (`ROUTES.md` §3).
The transcription has "∃!" for "E!" in several places of the introduction and at ∗30·12 to ·18, "E!x" once on p. 247, and a stray dot in ∗30·341. The page has none of these.

## 2. Definitions

| PM | Lean | |
|---|---|---|
| ∗30·01 Rʻy = (ιx)(xRy) | `Dsc`, `EDs` | `star30_01`, by "rfl" |
| ∗30·02 RʻSʻy = Rʻ(Sʻy) | `Dsc2`, `EDs2` | `star30_02`, by "rfl" |

There is no term "Rʻy" in Lean, as there is none for "(ιx)(φx)" in ∗14. PM say that such a symbol has no meaning by itself. What is defined is each proposition in which it stands, with its scope, and ∗14·01 ·02 put in the definientia. No definition is implemented by an equivalence.

## 3. Scopes

- **[Rʻy]** is written out in ∗30·1 to ·17, and is followed.
- Elsewhere the scope is the smallest, by the convention of ∗14.
- **RʻSʻy.** "Sʻy is to be treated as an ordinary symbol until Rʻ(Sʻy) has been eliminated" (p. 248). So xP(Qʻz) comes first, with Qʻz of the smallest scope (`xPQ`), and PʻQʻz is the x of which it holds.
- **Rʻy = Sʻz** has two descriptions. The first has the larger scope; ∗30·16 says that it makes no difference.
- **Rʻy = Rʻy** in ∗30·22 and in line (1) of ∗30·37 has two occurrences, and each is eliminated. **This departs from PM's own proof of ∗14·28** (p. 193), which has one elimination for both occurrences, and from our earlier `route_28`, which follows it. `two_28` proves the form with two, and needs ∗10·24 besides. For that reason ∗30·22 and ·37 are PARTIAL (`ROUTES.md` §3).

## 4. Types

- **R** is given by a significant function of any order that determines it (`Rl G a b`), as in ∗21, ∗23 and ∗25. In xRy, x has the type a and y the type b. They may differ, and must be predicative.
- **P and Q** in ∗30·5 to ·52: P is of x and c, Q is of c and z, so that PʻQʻz has sense.
- **R and S** in ∗30·16 ·17 may be of different types; in the others, where they are compared, not.

## 5. Premisses

| | |
|---|---|
| the calculus | closed under its rules, real variables enough of each type |
| ∗13·16 | at the type named |
| ∗13·101 at χ | x = y .⊃: χx .⊃. χy for that function. At xRy in x and in y it is `Subs2` |
| Cal | as for ∗25: with ∗21·3, ∗13·101 through "xRy", ∗13·15, and ∗12·11 at the functions R ∩̇ S and so on only |
| ∗12·11 at R | "RdC"; asked for by ∗21·43 |

`Star30Premisses.lean` gives ∗13·101 at xRy from strict comprehension (`subs_x_strict`, `subs_y_strict`) and from ∗12·1 (`subs2_red`).

## 6. Readings that are ours

- **"p ≡ q ≡ r"** in ∗30·33 is "p ≡ q . q ≡ r".
- **"∗13·12" in ∗30·37** is at the function "Rʻy = Rʻŵ" of w (`fnEq`). Its case of ∗13·101 is derived from the one at xRw (`fnEq_subs`).
- **The letters** a in ∗30·4 and b in ∗30·19 ·51 are x in Lean.
- **"(1) . (2) . (3) . ⊃⊢. Prop"** and the like are ∗1 to ∗5.
