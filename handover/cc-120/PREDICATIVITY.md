# Hereditary predicativity and the hierarchy (CC-092 to CC-096)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Research/M3/Coding.lean`, `Unrestricted.lean`, `NonHereditary.lean`. Conditions
throughout: a well-formed context, and names enough of every type (`WFC`, `Rich`).

## 1. The two restrictions on apparent variables (CC-092)

| | A function may be an apparent variable if | Lean |
|---|---|---|
| hereditary | its order is next above its arguments, and so for each argument, down to individuals | `Predicative`, `HTrace`, `Hist` |
| top only | its order is next above its arguments, whatever they are | `TopPred`, `NTrace`, `NHist` |

Both keep the same switches: comprehension off, strict or by order; reducibility for
letters or expressions; any set of arities.

**A limit found on the way.** Comprehension and ∗12·1 have the form (∃f) : φx .≡ₓ. f!x.
They bind x as well as f. So a function can only be asserted to exist if its
*arguments* may be apparent variables (`instance_binds`). Example: let Φ be a predicative
function of functions of individuals of order 2. Under the top-only rule Φ may be
bound, but that a Φ with given values exists cannot be written (`no_instance`).

Hence the hereditary condition is not arbitrary: it is the largest part of the
top-only condition in which the arguments of a bindable function are bindable again
(`hereditary_largest`, `hereditary_closed`).

**Textual evidence, both ways** (transcription; page images to be confirmed).

| Page | Words | Favours |
|---|---|---|
| 172 | "The variables occurring in the present work, from this point onwards, will all be either individuals or matrices of some order in the above hierarchy." | hereditary: arguments are variables too |
| 173 | "the only functions which will be so used will be predicative functions" | neither: speaks of the bound function |
| 174 | "an argument u, which may itself be either an individual or a function of any order" | top only, for ∗12·1 |
| 175 | "to use no variables except matrices and individuals, so long as variable propositions are not required" | hereditary |

The sentence on p. 174 and the form of ∗12·1 pull apart: the text allows u of any
order, the symbol binds u. We draw no conclusion about what PM's authors intended.

## 2. Comparison (CC-093)

| Relation | Status | Lean |
|---|---|---|
| hereditary system within top-only, all switches | proved | `hist_embed`, `hist_nhist` |
| same theorems in the hereditary language: strict comprehension | proved | `nonhereditary_conservative` (1) |
| the same: order comprehension | proved | `nonhereditary_conservative` (2) |
| the same: reducibility for expressions at every number of arguments | proved | `nonhereditary_conservative` (3) |
| the same: with ∗12·1 and ∗12·11 only | **open** | — |
| top-only proves more in its own language | proved | `wider_language` |

So in the three cases proved, which restriction one adopts changes what can be said
and not what can be proved about what both can say.

*Why the last case is open.* The coding turns an argument of non-predicative type into
several arguments. Reducibility at one argument becomes reducibility at more, which
PM does not assume.

## 3. Strict comprehension (CC-094)

CC-077 found that strict comprehension with apparent variables of all orders is *not*
conservative over the historical part (`strict_not_conservative`). Which part of the
extension is to blame?

| Extension of the historical strict system | Conservative? | Lean |
|---|---|---|
| arguments of any type, bound functions predicative at the top | yes | `nonhereditary_conservative` |
| functions of all types and orders; witnesses for *matrices* | yes | `matrix_conservative_all` |
| functions of all types and orders; at the higher orders witnesses for *any* expression (`MatComp`, clause "higher") | **no** | `strict_not_conservative` |

*Correction of emphasis.* CC-090 put the failure down to wider apparent variables. It
is due to comprehension for expressions that are no matrices, at the higher orders:
a name for such an expression then counts as a matrix. With matrices only, apparent
variables of every type do no harm.

Strict and order comprehension differ without the hereditary clause as with it
(`n_strict_order`), and at three individuals they still differ under ∗12·1 and ∗12·11
for expressions (`n_readings_part`).

## 4. CC-077 resolved (CC-095)

**Comprehension in the order reading, for functions of all types and with apparent
variables of all types, is conservative over the historical order system**
(`order_conservative_all`). No reducibility is assumed. The restriction to variables
with predicative arguments, in `order_conservative`, is removed.

*Method.* A function Ψ of a function g, where g is of too high an order, becomes a
function of the F and ζ that code g (g(x̂) as F(ζ, x̂)); and so through all types. CC-090
expected that functions of coded functions would have to respect the coding, since one
g has many codes. That was a mistake: no axiom of the calculus compares functions, so
each code may count as an object of its own. Names in the formula have no code; as
they are finitely many, each function of such an argument carries one entry for each.

*What is not shown.* The proof goes by structures and completeness. It gives no
translation of derivations and no bound on their length. With extensionality added
the argument would not apply as it stands.

## 5. The hierarchy (CC-096)

| Statement | Hereditary | Top only |
|---|---|---|
| expressions: A0 < A < B < C = D | `expression_chain` | `n_expression_chain` |
| reducibility up to k arguments does not give k+1 | `arity_survives` | `n_arity_survives` |
| C = D rests on descent from k+1 to k | `descend` | `n_descend` |
| strict and order part at three individuals | `expressions_separate` | `n_readings_part` |

No entry depends on the hereditary clause. For function letters the hereditary chain
(`letter_chain`: B and C incomparable) has the positive halves by embedding, and
D has no three-place axiom by `n_arity_survives`; that C does not give B for letters
is not re-proved here.
