# Countermodels (added by CC-091 to CC-120)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-090/COUNTERMODEL-INVENTORY.md`, whose models are used again. All
by one author; none is independent external verification.

## 1. New structures

| Structure | What it is | Shows | Lean |
|---|---|---|---|
| `Ahead` | two things; x = y holds one way only | "x = y . y = x .⊃. χx ⊃ χy" does not give ∗13·16 | `three_not_symm` |
| `Blind` | functions that nothing predicative tells apart | with neither comprehension nor reducibility identical functions may differ in extension (∗20·14 fails) | `identity_not_extensional` |
| `MS` | objects of a given structure, with codes for functions of the types it lacks | *no* separation: conservativity of comprehension for all types | `objects_comp`, `order_conservative_all` |

## 2. Old structures, new uses

| Structure | New use | Lean |
|---|---|---|
| `Tagged` | six formulas on the scope of descriptions, for every theory | `neg_exists`, `neg_reflexive`, `neg_existence_only`, `neg_imp`, `neg_not_not`, `neg_nested` |
| `Tagged` | the scope of a class symbol matters | `class_scope_matters` |
| `Tagged` | functions of propositions need not be extensional | `extP_not_derivable` |
| the models for each arity | ∗20·2, ∗21·2, ∗20·3, ∗21·3 are not free of reducibility | `reflexivity_not_free`, `membership_not_free` |
| the same, and pairs, read at the top only | the hierarchy without the hereditary clause | `n_expression_chain`, `n_arity_survives`, `n_readings_part` |

## 3. Are the hypotheses met?

| Condition | How |
|---|---|
| an assignment with the names required exists | constructed inside each theorem of §2 |
| the axioms hold in the structure | proved, not assumed (`up_mutual` for `Ahead`; the `Tagged` theory in general) |
| the formula is typed in the fragment | shown, or part of the statement |
| `WFC G` and `Rich G` | `GR_ok`, jointly |

Negative results are about derivability in the calculi defined here. They are not statements
that PM could not prove the formula in question.
