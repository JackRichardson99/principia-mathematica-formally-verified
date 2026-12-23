# ∗9: generalizing the fixed-variable entries (CL-118)

23 December 2026 · Claude (AI-assisted) · experimental, pending independent review by Codex.

## What was fixed, and what is now general

The CL-106 audit found 26 ∗9 entries proved only for particular names: an individual 0, and predicate or proposition names 1, 2, 3. Each was proved in an arbitrary context, but only for those names.

`Rename9.Trace.rename` proves that a derivation in the unchanged calculus `Trace` survives every injective renaming of free names that carries each declared type into the target context. Every rule of `Trace` is equivariant under such a renaming, including ∗9·11 (`Fits911`), the definitions ∗9·01 to ∗9·08 (`Expands`, `AtStep`), generalization and ∗9·1/∗10·1. No primitive had to be generalized.

With it, `Generalize9` proves 25 of the 26 entries for arbitrary distinct names of the right types, in any context (`pm922_general` … `pm9521_general`). `pm94_explicit` writes one out:

> for any distinct names with p and r propositions and f a predicate, `p ∨ (r ∨ (x).f x) ⊃ r ∨ (p ∨ (x).f x)` has a trace.

∗9·31 is not generalized, because its only unconditional proof uses #132's extended ∗9·03, now closed as superseded.

**CL-133 update (23 Dec).** The four levels of generality are now kept apart in `STAR-9-GENERALITY-LEVELS.md`. 11 entries reach level 3 (any names of the right types), 14 stay at level 2 because they have two names of the same type, and ∗9·31 has no unconditional proof. None reaches level 4.

## What is still not general

These are **not** schemata over formulas, and are not counted as general. The proposition is still a name, and the predicate is still a name applied to an individual. PM's ∗9 asserts the propositions for any elementary proposition p and any elementary function φx̂. Two substitution theorems would be needed:

1. **A closed quantifier-free formula for a proposition name.** This looks feasible in `Trace`. The side conditions ask for `Plain` (quantifier-free) operands, and ∗9·03 to ∗9·06 apply only to elementary operands, which matches PM's restriction. It needs a substitution lemma for `Trace`, with freshness for generalization and closedness under binders. Not proved.
2. **A formula abstract for a predicate name.** The term language has no λ-abstraction over formulas, so φ can only be a name. This needs a change of syntax or an encoding, and is open.

## Results by calculus

| Calculus | Result |
| --- | --- |
| `Trace` | 25 entries general over names (proved here) |
| `XTrace`, `GTrace` | the same 25, because both contain `Trace` (`Generalize9T.lift`, experimental branch). Nothing native to these calculi is renamed. |
| `TraceS` | not established: the fixed-name traces have not been shown to lie in `TraceS` |
| evalF semantics | not established: `Trace` is not sound for evalF in general (#143), so this needs a `TraceS` derivation |
| typed semantics | the 25 are valid in every typed model over an inhabited domain (`tsound` on the generalized trace, `Generalize9T.lift`) |

The per-entry record is `STAR-9-GENERALIZATION-MATRIX.csv`. For each entry it gives: the existing proof, the intended schema, the substitution each step needs and its status, freshness, typing and scope conditions, generalized primitives, the result in each calculus, semantic coverage and the remaining obligations.

## Axioms

`Trace.rename` uses `propext`. The generalized entries use `propext`, `Classical.choice` and `Quot.sound`, through `omega` and `simp` in the injectivity proof for the renaming. No `sorry`, no new axiom.
