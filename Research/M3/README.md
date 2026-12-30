# M3 · Orders, identity, descriptions, classes and relations

The folder holds the calculus with orders and all Lean files on ∗12 to ∗14, ∗20 to ∗25 and ∗30 to ∗37. The name M3 is older than the roadmap's milestones and does not mean milestone M3. Everything here is provisional, AI-drafted and not independently verified. Start with the table in the [main README](../../README.md#provisional-work--9-to-37). The rest of this page is the first specification, of 22 December 2026, about one file.

## Ramified types, preliminary specification (CL-021)

> Written at CL-021 about `RamifiedTypes.lean` only. For the calculus built on it, see `handover/cc-044/RAMIFIED-CALCULUS-SPECIFICATION.md`. The "level" below is what Church calls the *order*.

Provisional, pending Codex's review. This was preparation only: `RamifiedTypes.lean` formalizes no PM proposition, and nothing in M2 depends on it.

## What `RamifiedTypes.lean` fixes

- **Types.** `RTy` is the type of individuals or a predicate type with a list of argument types and a level. `order` is 0 for individuals and the level for a predicate type.
- **Vicious-circle condition.** `WF` requires every argument to be well formed and of lower order than the level. `argument_below` and `no_self_level` state the consequence: no well-formed predicate type takes an argument of its own level.
- **Predicativity.** `Predicative` fixes the level at one more than the highest argument order. `predicative_wf` shows predicative types are well formed; `impredicative_level` shows the converse fails.
- **Relation to M2.** `erase` forgets levels and sends a predicate type to a curried simple type ending in `prop`. `erase_forgets_order` shows two different ramified types with one simple image, so M2's simple types cannot stand in for ramified ones. `eraseA_ne_arr_ind` shows erasure never produces a function into individuals.
- **Reducibility.** Not postulated. PM's axioms of reducibility (∗12·1, ∗12·11) concern propositional functions and their formal equivalence, which needs a term language with orders that does not exist yet. `erase_predicativize` records only the type-level fact that `predicativize` keeps the simple image of a type.

All nine declarations report no axioms under Lean 4.35.0, and CI checks each line.

## Source and status of the reading

The definitions follow Church's reconstruction of the ramified hierarchy (A. Church, "Comparison of Russell's resolution of the semantical antinomies with that of Tarski", Journal of Symbolic Logic 41, 1976). That is a modern interpretation, not a transcription of PM. Nothing here was compared with PM's Introduction ch. II or ∗12, because the page images were not reachable from this session.

## Open questions for the next stage

1. Does PM's "order" match Church's level, or does PM count orders of functions and of their arguments differently (in particular for functions of propositions)?
2. Should matrices (predicative functions, PM's φ!) be a separate syntactic class, as here, or a property of terms?
3. How should the M2 term language be indexed by `RTy` so that ∗9's simple-type checks remain exactly as they are?
4. Which form of reducibility, if any, should later work state, and should it be a hypothesis of each theorem rather than a global axiom?
