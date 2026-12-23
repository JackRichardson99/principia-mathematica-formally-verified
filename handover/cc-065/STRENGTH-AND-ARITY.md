# Comprehension, reducibility and arity (CC-051 to CC-054)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Minimal.lean`, `Symmetry.lean`, `HigherArity.lean`, `Lowering.lean`.

## 1. The minimal baseline A0 (CC-051)

A0 is `RTrace G None'`: the rules, and neither comprehension nor reducibility.

- **Proved in A0:** ∗13·1, ·15, ·17, ·18, ·19, ·3 and ∗13·101 for a predicative
  function (`a0_star13`, `star13_1`, `star13_3`); every first-order formula true in
  all models (`fo_complete`).
- **Not proved in A0:** ∗13·16 (`star13_16_needs_comprehension`) and with it
  ∗13·11, ·171, ·172, ·181, ·182, ·183 (`first_class_not_A0`).

**The two principles are independent.** `reducibility_alone`: ∗12·1 without
comprehension gives ∗13·101, ·13, ·14, ·195, ·196. But reducibility at every
arity and type gives neither ∗13·16 (`reducibility_not_symmetry`) nor
comprehension (`reducibility_not_comprehension`). In the other direction
comprehension at every arity does not give reducibility (`A_not_redN`).

## 2. What ∗12·1 from ∗12·11 uses (CC-052)

`lower_exact` derives ∗12·1 for one name y of order n from three closed formulas:

| | Used | Kind |
|---|---|---|
| D1 | the function of (x, z) that is φz, x idle | one instance of *two-place* comprehension, order n |
| D2 | ∗12·11 at a name for it | one instance of the axiom |
| D3 | the function w(c₀, ẑ) | one instance of *one-place* comprehension, predicative |

- **Fresh names:** four; z, w, v for functions and c₀ for the idle argument.
- **Domain assumption:** a name of the idle argument's type, that is, a non-empty
  domain. The order of that type must not exceed the order of φ's arguments.
- **Not used:** the diagonal w(x, x) of the earlier proof `unary_from_binary`.
- **Neither comprehension can be dropped:** `binary_needs_comp2`,
  `unary_needs_comp1`.

Each is shown necessary *as a schema*. That these single instances are the least
possible is not claimed.

## 3. Functions of functions (CC-053)

**A does not prove ∗12·1 there either.** For argument types that reach individuals
and any order above the predicative one, comprehension at all arities does not
prove reducibility (`A_not_redN`, `A_not_unary_high`, `A_not_binary_high`). This
answers question 5 of CC-044. At the predicative order it is a theorem of A
(`reducibility_at_predicative`). The one case left out is a function all of whose
arguments are built from propositions alone (`Reach` fails).

The model: individuals are the natural numbers. A function of order at most K
belongs to the domain when some finite set of individuals supports it: every
permutation that fixes them leaves it unchanged.

## 4. More than two arguments (CC-054)

PM p. 174: for relations of more than two terms "similar assumptions would be
needed for three, four, ... variables".

| Direction | Result | Lean |
|---|---|---|
| k+1 arguments ⇒ k arguments | holds in M3, with comprehension and enough names | `lower` |
| all arities ≤ k ⇒ k+1 | **fails** for every k, with comprehension at all arities | `arity_strict` |
| ∗12·1 and ∗12·11 ⇒ three arguments | fails | `D_not_ternary` |

So in M3 the hierarchy is strict, and here that is proved, not presumed: each
arity is stronger than all before it together. In the fragment with predicative
binders the first line fails for function letters
(`PREDICATIVITY-AND-VARIABLES.md` §6).

**The model** for k: a relation of k+1 individuals generic enough that finite
partial isomorphisms extend to automorphisms (`homogeneous`). Functions of order 1
may depend only on instances of it with a term in a fixed finite set. A function
of k arguments cannot tell the difference; the relation itself is excluded.
