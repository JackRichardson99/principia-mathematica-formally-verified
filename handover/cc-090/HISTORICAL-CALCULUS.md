# The provisional historical calculus (CC-067, CC-068, CC-070, CC-072)

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `BoundTypes.lean`, `Structures.lean`, `Historical.lean`, `Laundering.lean`,
`OrderConservative.lean`. A reconstruction for study. It is not claimed to be PM's own
system. No earlier calculus is changed or removed.

## 1. Definition

One logic, `HTrace`: the rules of M3, with every apparent variable an individual or a
predicative function (`PBound`). Three switches choose the axioms, in `Hist G c r ks`.

| Switch | Values | Adopted provisionally |
|---|---|---|
| c, comprehension | `off`; `strict` (predicative witnesses for matrices only, `HMat`); `order` (for expressions of the lowest order, `HComp`) | `strict` |
| r, form of ∗12·1 and ∗12·11 | `letters` (at a function variable, `HRed`); `expressions` (at an admissible expression, `ERed`) | `expressions` |
| ks, arities | [1] is ∗12·1, [2] is ∗12·11 | no other arity is assumed |

A0 = no axiom. A = comprehension. B, C, D = A with ∗12·1, with ∗12·11, with both.

## 2. Which expressions may stand in ∗12·1 and ∗12·11 (CC-070)

(∃f) : φx .≡ₓ. f!x, with φx̂ an expression p, is admitted when:

| Condition | Statement in `ERed` or proof |
|---|---|
| number of arguments | exactly k: 1 for ∗12·1, 2 for ∗12·11 |
| argument types | individuals or predicative functions (`PredicativeA`), of any type |
| significance | p has a type with those arguments and no other loose variable (`RTyped`) |
| order of p | **any**; that is the point of the axiom |
| apparent variables of p | predicative (`PBound`); quantified expressions are allowed |
| real variables of p | allowed as parameters, of any order |
| the witness f | predicative, bound outside p; p cannot contain it (indices are shifted) |
| capture | excluded: substitution is capture-avoiding (`rapply`) |
| change of real variables | instances are closed under it (`ered_ren`, `ered_typed`) |
| typical ambiguity | a schema: one instance for each choice of types; no quantifier over orders |

The function-letter form is the case p = φ(x̂) (`HRed`). It is kept beside the other.

**Consequence.** The expression form contains comprehension at the same number of
arguments, for expressions of every order. With r = `expressions` the switch c matters
only at other arities (`tilt_independent`).

## 3. Is "hereditarily predicative" PM's restriction? (CC-072)

**The text** (pp. 172–173, transcription; Codex has seen the page images).

- "second-order functions of an individual x are always derived by generalization from
  a matrix f!(φ!ẑ, ψ!ẑ, … x, y, z, …), where the functions f, φ, ψ, … are predicative. It
  is possible, therefore, without loss of generality, to use no apparent variables
  except such as are predicative."
- "the only functions which will be so used will be predicative functions".

**Reading.** The restriction speaks of the variable. That its *arguments* are
predicative too is stated only for the matrix from which second-order functions of
individuals are derived. PM gives no rule for higher types that says "and so on down".
So the hereditary clause in `Predicative` is **our addition**, though a natural one:
every function in PM's own examples satisfies it.

| Fact | Lean |
|---|---|
| The two conditions differ: a type predicative at the top need not be so below | `top_not_hereditary` |
| For the *logic* the addition is harmless: with the same axioms, wider apparent variables prove nothing new about formulas without them | `conservative`, `logic_conservative` |
| For the *axioms* it can matter. In the strict reading, comprehension at wider types does prove new theorems of the fragment | `strict_not_conservative`, `readings_differ` |

So the question for the historian is not which variables may be bound, but over which
expressions comprehension and ∗12·1 are taken.

## 4. "This restriction involves no loss of generality"

- **Of the logic: confirmed** for this calculus (`logic_conservative`).
- **Of what functions there are:** with expression-based ∗12·1 and ∗12·11, nothing is lost
  at one and two arguments. Without reducibility something is lost in the strict
  reading (`strict_not_conservative`), and not in the order reading at the types covered
  by `order_conservative`.

## 5. Matrix of interpretations

| Question | Printed evidence | Readings kept | Adopted | What turns on it |
|---|---|---|---|---|
| "predicative" | p. 172 "when it is a matrix"; Introduction: lowest order; Preface p. viii: ∗12 governs | strict, literal, order | strict | comprehension at three or more arguments; everything where reducibility is absent |
| apparent variables | p. 173 | predicative (hereditary); top only; all orders | hereditary | nothing in the logic; the strict comprehension axioms |
| ∗12·1, ∗12·11 | p. 174 "Let fu be a function, of any order"; ∗14·17 | letters, expressions | expressions | ∗13·101 at f(x̂, c); C = D; symmetry without comprehension |
| more than two arguments | p. 174: "not indispensable for our purpose, and are therefore not made in this work" | none, all | none | the two readings of "predicative" part at three |
| comprehension | no principle stated | off, strict, order | strict | the symmetry of identity without ∗12·1 |
