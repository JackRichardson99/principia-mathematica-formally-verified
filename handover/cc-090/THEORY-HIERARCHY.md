# The theories in the historical calculus (CC-073 to CC-077)

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Hierarchy.lean`, `Historical.lean`, `Laundering.lean`, `OrderConservative.lean`.
Names as in `HISTORICAL-CALCULUS.md`. Conditions: a well-formed context, and names of
the types mentioned.

## 1. A0, A, B, C, D (CC-073)

**Expressions** (`expression_chain`): A0 < A < B < C = D. D has no reducibility at three
arguments.

| Step | Proper because of | Lean |
|---|---|---|
| A0 < A | the symmetry of identity | `expression_chain`; for A in either reading `strict_symm`, `order_symm` |
| A < B | ∗12·1 at a function of order 2 | `expression_chain` |
| B < C | ∗12·11; strict comprehension | `expression_chain`, `E_B_not_binary` |
| C = D | an idle argument | `E_C_eq_D` (strict), `order_C_eq_D` (order), `descend` |
| D | no three-place axiom | `E_D_not_ternary` |

**Function letters** (`letter_chain`): A0 < A < B and A < C. B and C are incomparable.
D is above both, and has no three-place axiom.

**C = D needs comprehension.** With comprehension off, ∗12·11 for expressions does not
give ∗12·1 (`C_ne_D_without_comprehension`): the idle argument must be removed again,
and f(x̂, c) named.

| "∗12·11 gives ∗12·1" | |
|---|---|
| M3, bound variables of all orders | yes (CC-032) |
| historical, letters | no |
| historical, expressions, comprehension on | **yes** |
| historical, expressions, comprehension off | no |

## 2. Between the two readings of comprehension

Strict lies within order for every r and ks (`hmat_order`). Properly for A, B and D
(`PREDICATIVITY-EQUIVALENCE.md`), and so for C.

## 3. Arity (CC-074)

**Survives entirely.** No set of arities up to k, in either form and with either
reading, gives reducibility at k+1 individuals (`arity_survives`). The proof carries
each historical theory into M3 with reducibility up to k (`hist_upto`) and uses the
old model there.

**Does not survive as stated.** The descent from k+1 to k: for letters it fails; for
expressions it needs comprehension (§1).

## 4. Functions of functions (CC-075)

**Survives.** For arguments of any types that reach individuals, a function above the
predicative order has no predicative equivalent provable without reducibility
(`higher_types_survive`). A well-formed instance: functions of order 3 of predicative
functions of individuals (`functions_of_functions`). Functions whose arguments are built
from propositions alone remain uncovered.

## 5. Comprehension and reducibility (CC-076)

| Form of ∗12·1 | Reducibility gives comprehension? | Comprehension gives reducibility? |
|---|---|---|
| letters, any arities | no: not even ∗13·16 (`letters_not_symm`) | no (`higher_types_survive`) |
| expressions, arity k | at k: **yes**, by definition. At every other arity from 1: no (`tilt_independent`) | no |
| literal reading ("any matrix") | — | **yes**, for function letters at **every** number of arguments (`RedN`), in a well-formed context (`red_is_literal`). With enough names of every type as well, it has the same theorems as order comprehension with `RedN` (`literal_is_reducibility`, CC-047) |

So "independent" is right for letters; for expressions it is right between different
arities only.

## 6. Conservativity (CC-077)

*Is comprehension with unrestricted apparent variables conservative over the fragment
with predicative ones, without reducibility?*

| | Answer | Lean |
|---|---|---|
| The logic alone, for each of the historical sets of axioms | conservative | `logic_conservative` |
| Strict comprehension | **not conservative** | `strict_not_conservative` |
| Order comprehension; apparent variables of any order whose arguments are predicative | **conservative** | `order_conservative` |
| Both with those same variables | strict: no; order: yes | `readings_differ` |
| Order comprehension; arguments themselves not predicative | **open** | — |

*Why strict fails.* A name g of order 2 can stand for (∃χ).ψ!(χ, x̂). Then "g(x)" is a
matrix, and with an idle argument φ of functional type it has a predicative witness:
(∃F) : F!(φ, x) .≡. (∃χ).ψ!(χ, x). The fragment cannot say "there is such a g".

*Why order does not.* There a function g of too high an order is as good as F(ζ, x̂),
with F predicative and ζ idle, of a type that raises the order. So "(∃g)" can be
translated by "(∃F)(∃ζ)". This is a semantic proof by way of completeness; it does not
exhibit a translation of derivations.

*What is missing for the open case.* The coding makes g : (a₁, …, aₙ) from F and ζ while
the aᵢ stay as they are. If an argument type aᵢ is not predicative, functions *of* such
functions must be coded as well, and the codes ⟨F, ζ⟩ of one g are not unique. A
translation would have to restrict them to functions respecting the coding.
