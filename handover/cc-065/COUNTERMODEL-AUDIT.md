# Audit of the countermodels (CC-055)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**This is a second derivation by the same author, not independent verification.**
Lean: `ModelAudit.lean` and the modules named below.

## 1. Two routes

| Separation | First route | Second route | Shares |
|---|---|---|---|
| A does not prove ∗12·1 | `A_not_unary`: two indiscernible individuals | `A_not_unary_high`: ℕ, finite supports | `sat`, `r_sound` |
| A does not prove ∗12·11 | `A_not_binary`: the same | `A_not_binary_high` | the same |
| B does not prove ∗12·11 | `B_not_binary`: finite unions of rectangles | `B_not_binary'`: generic relation | the same |
| ∗12·11 gives ∗12·1 | `unary_from_binary`: diagonal | `lower_exact`: idle argument | the calculus |
| A with ∗13·101 does not prove ∗12·1 | `star13_101_not_reducibility`: Ramsey's world | **none** | |
| comprehension needed for ∗13·16 | `star13_16_needs_comprehension` | `reducibility_not_symmetry`, a stronger statement; similar model | |

Both routes rest on the same definition of truth (`sat`) and the same soundness
theorem (`r_sound`). An error there would affect both. **Those two are what an
independent reviewer should read first.**

## 2. Checks, model by model

| Model | Inhabited | Closed under comprehension | Further axioms verified | Refuted |
|---|---|---|---|---|
| `Mon`, two individuals | `mon_assign` | `mon_base`, 1 and 2 places | — | ∗12·1, ∗12·11 |
| `Rect` | `mon_assign` | `mon_base` | `rect_red` | ∗12·11 |
| `Ram` | `mon_assign` | `mon_base` | `ram_subst` (∗13·101) | ∗12·1 |
| `SymK K` | `symK_default` | `symK_comp`, all arities | — | reducibility, all arities and types reaching individuals |
| `HypK k` | `hyp_default` | `hyp_comp`, all arities | `hyp_red`, arities ≤ k, all types | k+1 individuals |
| `Lone j` | `lone_default` | `lone_comp`, predicative witnesses | `lone_red`, all arities ≠ j | arity j |
| `Line` | `line_default` | strict comprehension | — | comprehension at (∃y).R!(x̂,y) |
| `OneConst` | `oneConst_default` | 2 places only | ∗12·11 | ∗12·1 |
| `UpAll` | `upAll_default` | not closed, by design | `uniform_red`, all arities | ∗13·16 |

- **Non-vacuity.** `inhabited`: when every domain has its default member, every
  context has an assignment. `models_inhabited` applies this to five models. The
  context conditions `WFC` and `Rich` hold together at `GR` (`GR_ok`).
- **No hypothesis left.** `closed_separations` states eight principal separations
  for the one context `GR`, with every side condition discharged, and beside each
  the theory that does prove the statement.
- **Typing.** `Holds` ranges over assignments giving each name a value *of its own
  type* in the domain (`RMod`); derivable formulas are typed (`trace_ok`).
- **Quantifiers.** A bound variable of type a ranges over the domain S a, not over
  all functions. `sat_open` proves that instantiation agrees with assignment.
- **The restriction is real.** `symK_domain`: the order-1 domain of `SymK` contains
  every finite and every cofinite set and not the set of even numbers.

## 3. Limits

In every model a function is a set of values, so coextensive functions are
interchangeable. None of the models can show that extensionality is underivable.
No model has been checked outside Lean.
