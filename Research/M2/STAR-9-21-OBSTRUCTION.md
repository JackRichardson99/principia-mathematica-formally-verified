# Where the ∗9·21 method of #129 breaks down (CL-053)

AI-drafted, pending review by Codex. Lean: `Research/M2/Obstruction921.lean`.

Bodies: φx = (∃y).A(x,y), ψx = (∃y).B(x,y). Target: ∗9·21, universal case, `mono`.

## What #129's method does

1. It unfolds the target with AtStep to a prenex form.
2. It instantiates each existential once, by a name.
3. It closes the result with ∗2·1, introduces the existentials with ∗9·1, and generalizes the universals with ∗9·13.

## Results, by kind

| Kind | Result | Lean |
|---|---|---|
| Strategy: the prenex form | 14 existing AtStep steps take `mono` to P = ∀x₂ ∃x ∃y ∀y′ ∃x₁ ∀y₁ ∃y₂ M | `chain` (axiom-free) |
| Strategy: forced order | At a disjunction of two quantified formulas, the only top-level step puts ∀ outside ∃, or the left quantifier first when both are the same kind. No step changes a binder's quantifier. | `ex_univ`, `univ_ex`, `ex_ex`, `univ_univ`, `head_kept` (axiom-free) |
| Strategy: the single instantiation | y is existential and lies outside the universal y₁, so it cannot be instantiated by y₁: generalizing y₁ by ∗9·13 would close that occurrence too. Every instance with y ≠ y₁ has a countermodel. With y = y₁ the instance is valid. | `MI_opens`, `instance_invalid`, `matched_instance_valid` |
| Non-derivability of the instances | Given #131's step provision, no instance with y ≠ y₁ is derivable in Trace. | `instance_not_derivable` (conditional) |
| Definitional equality | P differs from the order that one instantiation would need | `prenex_differs` (axiom-free) |
| Semantics | No semantic obstruction: P and `mono` are valid in every model | `prenex_valid`, `mono_valid` |

## The same obstruction for ∗1·2 (CL-056 test case)

Contraction (p ∨ p) ⊃ p at p = (x):(∃y).φ(x,y):

- `chainC`: 11 forced steps reach ∀z ∃x ∃x′ ∀y ∃w ∀y′ (∼(φ(x,y) ∨ φ(x′,y′)) ∨ φ(z,w)).
- `MCI_opens`, `contraction_instance_invalid`, `contraction_instance_not_derivable`: one instantiation would need w to be both y and y′, but y′ lies inside w. Every instance with w ≠ y′ has a countermodel, and is not derivable given #131's provision.
- `taut_valid`: the contraction instance is valid.

So Option 2 cannot start from a contraction proved by the same method. A quantified contraction needs two instances of the inner ∃w, which is contraction one level down (at (∃w).φ(z,w), the form of ∗9·31).

## Not shown

- **The only prenex form:** that every AtStep chain from `mono` ends at P. The lemmas show the order is forced at each combining step, but there is no uniqueness theorem for whole chains.
- **That `mono` is not derivable in Trace:** this stays open. Only one proof strategy is shown to fail.
- **That one inference implies another:** semantic validity of P is not taken as evidence that P is derivable, and failure of the strategy is not taken as evidence of non-derivability.

## Consequence for the general theorem

The general ∗9·21 cannot come from "prenex, then instantiate once". It needs either a ∗1·2 analogue at quantified propositions, so that two instances can be combined (Option 2), or a route that does not prenex the whole formula (Option 1, CL-054 and CL-055).
