# Existential import of the M2 definitional expansions (CL-025)

Provisional, pending Codex's review. This is modern semantics for the `SectionB.Expands` steps d01–d08, which SectionB.lean reads as PM's definitions ∗9·01–∗9·08, under the interpretation `Soundness.evalF` from #118. A binder of type `a` ranges over the values that realize `a`, and that range may be empty. Nothing here is a claim about what Whitehead and Russell assumed. No primary source was consulted.

Lean: `Research/M2/ExistentialImport.lean`, stacked on #122. It has 21 theorems and five small definitions for the controls, with no `sorry`. Their axiom lines are listed at the end.

## Results

| Step | Shape (definiendum ↔ definiens) | Empty range allowed? | Exact condition at an environment | Lean |
| --- | --- | --- | --- | --- |
| d01 | ¬∀x p ↔ ∃x ¬p | yes | none | `d01_iff` |
| d02 | ¬∃x p ↔ ∀x ¬p | yes | none | `d02_iff` (axiom-free) |
| d03 | (∀x p) ∨ r ↔ ∀x (p ∨ r) | yes | none | `d03_iff` |
| d04 | r ∨ (∀x p) ↔ ∀x (r ∨ p) | yes | none | `d04_iff` |
| d05 | (∃x p) ∨ r ↔ ∃x (p ∨ r) | no | x's type realized, **or** r false | `d05_exact` |
| d06 | r ∨ (∃x p) ↔ ∃x (r ∨ p) | no | x's type realized, **or** r false | `d06_exact` |
| d07 | (∀x p) ∨ (∃y r) ↔ ∀x ∃y (p ∨ r) | no | y's type realized, **or** x's type not realized, **or** ∀x p false | `d07_exact` |
| d08 | (∃y r) ∨ (∀x p) ↔ ∀x ∃y (r ∨ p) | no | same as d07 | `d08_exact` |

- **One direction is free.** `definiens_implies`: for every step, the definiens implies the definiendum with no witness. Only definiendum → definiens can fail.
- **The conditions are the weakest possible.** Each `_exact` theorem is an "if and only if" at a fixed assignment and environment. Its right-hand side is both necessary and sufficient.
- **#122's hypothesis is stronger than needed.** #122 assumes the existential's type is realized. `hypothesis_not_necessary` gives a d05 instance with no individuals, where the separate disjunct is false, and the step still holds. For d07 and d08 the exact condition also allows an unrealized universal type, or a false universal disjunct.

## Counterexamples

All control formulas are well typed and closed in a context with one proposition name (`controls_ready`).

- `d05_empty`, `d06_empty`: with no individuals, a true separate disjunct makes the definiendum true and the definiens false.
- `d07_empty`, `d08_empty`: with no individuals and the universal ranging over propositions (always realized), the definiendum is true and the definiens false.
- `d05_unrealized_type`: even with individuals, d05 fails at a binder of type `ind → ind`. M2's semantics gives no value of that type (`no_function`), while `Typed` allows binders of any type. This is a property of M2's `Realizes`, not of PM.

## Where witnesses come from in M2

- `witnessed_iff`: exactly six types are realized. These are `ind`, but only if the domain is nonempty, plus `prop`, `ind → prop`, `ind → ind → prop`, `prop → prop → prop` and `prop → prop`. Every other type has no value, whatever the domain.
- `witnessed_of_models`: a model of a context that declares a name of type `a` supplies a value of `a`. M2 makes no global nonempty-domain assumption (#118 allows an empty domain). The individual witness follows from the architecture whenever the context declares an individual name, as many Section B traces do through hypotheses such as `G 0 = some .ind`. Otherwise it must be supplied explicitly.

## Open questions (historical, not settled here)

1. Do PM's ∗9 definitions presuppose that individuals exist, and where in the text, if anywhere, is that stated? This needs the scans (see CL-008, CL-009, CL-020).
2. Should M2's semantics adopt a nonempty domain globally, or keep explicit, per-step conditions?
3. Should `Typed` exclude binder types that M2's semantics cannot realize, or should `Realizes` be extended to all simple types?

## Axioms

The 14 theorems that use classical case analysis depend on propext, Classical.choice and Quot.sound, the comparator's permitted set: `definiens_implies`, `d01_iff`, `d03_iff`, `d04_iff`, `d05_exact` to `d08_exact`, and the counterexamples `d05_empty`, `d06_empty`, `d05_unrealized_type`, `d07_empty`, `d08_empty` and `hypothesis_not_necessary`. The rest are axiom-free: `witnessed_iff`, `witnessed_of_models`, `d02_iff`, `no_individual`, `no_function`, `q0_ready` and `controls_ready`. CI checks every line.
