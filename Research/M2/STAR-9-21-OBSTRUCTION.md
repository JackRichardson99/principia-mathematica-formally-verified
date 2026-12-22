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

## Scope of the obstruction (CL-061)

This branch is the fixed baseline for the unchanged calculus: `SectionB`, `Trace` and `AtStep` exactly as in #131, plus the obstruction file. Every verification control from #107 to #131 is kept.

| Claim | Status here |
|---|---|
| #129's substitution strategy fails for these bodies | Proved for the forced prenex form `P`: every single instantiation with y ≠ y₁ has a countermodel. That `P` is the only prenex form reachable is not proved. |
| A particular induction construction fails | Shown only for the construction that repeats the printed ∗9·4–∗9·52 proofs with compound operands: it needs ∗9·03–∗9·06 steps that the calculus lacks (GENERALIZED-PROPOSITIONAL-CALCULUS.md §5). That is pen-and-paper, not a Lean theorem. |
| Definitional equivalence fails | Only `P ≠ needed` (`prenex_differs`). No claim that the two are inequivalent under the definitions. |
| Non-derivability in the calculus | Proved only for the matrix instances, and only given #131's step provision. Non-derivability of the ∗9·21 instance and of the contraction instance is NOT claimed. |
| Semantic invalidity | None. Both instances are valid in every model (`mono_valid`, `taut_valid`). |

No general impossibility result is claimed.

## Correction (22 Dec 2026)

> **Correction, 22 Dec 2026.** Applied after review by Codex. The text above is kept unchanged as the record. See #143 (the defect and the audit), #144 (supported soundness) and #145 (#137's recovery).
>
> - **Vacuous original theorems:** `instance_not_derivable` and `contraction_instance_not_derivable` are vacuous. They assume `StepsHold ctxO Nat`, which is false (`ISound.stepsHold_ctxO_false`, #143).
> - **Unaffected syntactic results:** The forced prenex chains and the other derivation results are unaffected.
> - **The semantic counterexample:** Full `Trace` is unsound under `evalF`: `SupS.trace_unsound` (#144) derives a formula that is false in a model of `ctxO`.
> - **Recovered in the restricted sound calculi:** `instance_not_derivableS` and `contraction_instance_not_derivableS` (#144) state non-derivability in `TraceS`, from the same countermodels. The countermodels (`instance_invalid`, `contraction_instance_invalid`) and the validity results stand.
> - **Still open in the original calculi:** Non-derivability of these instances in the original `Trace` is not established. The statement that the #129 strategy fails therefore rests on the invalidity of its instances, not on a non-derivability proof in `Trace`.
>
> Results recovered in `TraceS` or `XTraceS` hold only in those restricted sound calculi. They do not establish non-derivability in the original `Trace` or the unrestricted `XTrace`.
