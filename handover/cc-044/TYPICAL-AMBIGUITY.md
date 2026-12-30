# Typical ambiguity (CC-030)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Research/M3/TypicalAmbiguity.lean`.

## Five things kept apart

| | Notion | Here |
|---|---|---|
| 1 | an expression at a type and an order | a formula in a context |
| 2 | a family of expressions indexed by types | a function from instances to formulas, in the metatheory |
| 3 | a theorem schema | a family with a derivation of each member |
| 4 | a primitive schema | a family of axioms, such as ∗12·1 |
| 5 | quantification over functions | a quantifier at **one** fixed ramified type |

2, 3 and 4 never become 5. `no_quantifying_over_orders`: a quantifier over
functions of order n has no instance at a function of another order.

## PM's own principle, p. 172

> if we prove any proposition on the assumption that one of our variables is an
> individual, and another is a function of order n, the proof will still hold if,
> in place of an individual, we take a function of order m, and in place of our
> function of order n we take a function of order n + m, with corresponding
> changes for any other variables that may be involved. This results from the
> assumption that our primitive propositions are to apply to variables of any
> order.

`ambiguity` proves this for each of the theories A to D. Put a type τ for
individuals and add the order of τ to every order: theorems stay theorems. The
reason PM gives is the reason in the proof: each schema is closed under the
change (`comp_raise`, `red_raise`, `red2_raise`). Example: ∗12·1 for individuals
becomes ∗12·1 for functions of order 1 (`raise_example`).

The converse, from functions back to individuals, is not claimed.

## Schemata

`STrace` writes a derivation once, with variables for types and orders and a
condition on admissible instances. `instantiate` gives a derivation of every
admissible instance, and `styped_at` keeps it typed. The instances of the two
written schemata are exactly the axioms `Red` and `Red2` (`s121_red`,
`s1211_red`). `schematic_leibniz` is a worked example.

## The typing entries of ∗9 and ∗10

Printed as statements about type, they become theorems about the typing relation.

| Entry | Result | Lean |
|---|---|---|
| ∗9·6 | (x).φx, ∼(x).φx, (∃x).φx, ∼(∃x).φx have one order | `star9_6` |
| ∗9·61 | φx̂ ∨ ψx̂ is a function, of the greater order (theory A) | `star9_61` |
| ∗9·62, ∗9·63 | the same with one or two bound variables (theory A) | `star9_62`, `star9_63` |
| ∗10·121 | holds for the argument of a function | `star10_121`, `star10_121_converse` |
| ∗10·13 | from φx and ψx infer φx . ψx, at every type and order | `star10_13`, `star10_13_functions` |

**A discrepancy to review.** The converse half of ∗10·121 fails in *function*
position: φ̂c is significant for φ of order 1 and of order 2
(`star10_121_converse_fails`). A place whose argument is a function letter of
unassigned order determines no single type here.
