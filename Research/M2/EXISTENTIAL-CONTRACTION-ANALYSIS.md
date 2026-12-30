# GTrace against XTrace: existential contraction (CL-119)

23 December 2026 · Claude (AI-assisted) · experimental, pending independent review by Codex. **The question is still open.** Nothing here proves that `XTrace` fails to derive anything, and the absence of a counterexample is not read as equivalence.

## The question, exactly

`gtrace_iff_xc` (#149): `GTrace` derives exactly what `XTrace` derives once contraction `(∃x)W ∨ (∃x)W . ⊃ . (∃x)W` is added at admissible existentials. `plain_conservative` settles elementary bodies. The open case is a non-elementary body. The smallest candidate is CR, with W = (y).A(x, y), a theorem of `GTrace` (`CR_generalized`).

## Admissibility and elimination

| Form | Status |
| --- | --- |
| Contraction as a rule at elementary bodies | admissible: generalized ∗9·11 adds nothing there (`plain_conservative`) |
| Contraction at bodies of quantifier depth 0 (level 0) | conservative (`level0_conservative`, CL-105) |
| Contraction at depth 1, the CR shape | **open** |
| Elimination of contraction from `GTrace` derivations | not attempted beyond level 0; no cut-elimination theorem exists for these calculi |

## What `XTrace` can already do with quantified formulas

`S911.transportC`: every ∗1·2-free schema of Section A holds in `XTrace` at quantified formulas that are ready and admissible. So `XTrace` has, for quantified P, all 119 ∗1·2-free schemata and the rule ∗3·03 (CL-116). It lacks only what needs ∗1·2, and CR is exactly an instance of ∗1·2 at P = (∃x)(y)A(x, y).

## Candidates and routes that fail, and why

1. **The drinker proposition (CL-103).** It is derivable in `XTrace` through a cut, so it does not separate the calculi. It also shows that counting Herbrand instances is not an invariant of `XTrace`.
2. **A cut through excluded middle for P, in the style of `DR_extended`.** Excluded middle for P is ∗1·2-free (`em_free`) and has a one-instance prenex form. But the remaining step (∼p ∨ p) ⊃ ((p ∨ p) ⊃ p) is not ∗1·2-free: M3 refutes it at p = 2 (`em_cut_needs_taut`, checked). So no ∗1·2-free propositional step turns excluded middle into CR. A derivation of CR would have to use the quantifier rules on P itself.
3. **Prenex search by hand (informal).** In every prenex order of CR, the existential whose body is (w).A(z, w) needs two instances, z = x₁ and z = x₂. ∗9·11 gives two instances only for elementary bodies. This is the same situation as the drinker, which a cut did resolve. So it is evidence of difficulty, not of non-derivability.
4. **The constant lifting of M3 (checked).** Elementary formulas classical, every quantified formula the third value 2. It refutes CR at 2, but it is not a model of `XTrace`: it gives every ∗9·11 instance whose instances are true the non-designated value (`const_lift_refutes_911`).
5. **Instance-based liftings (informal, from CL-103).** Any lifting that computes an existential's value from its instances' values collapses to classical values, because ∗9·1 forces the existential up to each instance. A separating interpretation must depend on more than instance values, for example on the prenex structure. None has been built.

## Separating interpretations still to try

- A value for quantified formulas computed from a fixed prenex normal form and its Herbrand complexity. It would need invariance under the definitional steps (`AtStep`, `XAtStep`), which permute prenex orders.
- A game or realizability semantics in which an existential witness may be used once. This is the linear reading of contraction, and it would have to validate ∗9·11's two instances at elementary bodies only.
- A finite-fragment search. Bound the quantifier depth and the domain size, then search for an interpretation by SAT, as the 4- and 5-valued searches of CL-094 did for Section A.

## Restricted completeness and finite fragments

- Depth 0: `XTrace` and `GTrace` agree (`level0_conservative`, `plain_conservative`).
- Depth 1 and above: open. `uniform_iff_some_level` gives the stratification `GTrace = ⋃ₙ GTraceL n`. The first open level is n = 1.

## Checked in Lean

`ContractionAnalysis911.lean`: `em_cut_needs_taut` (uses `propext`), `em_free` (uses no axiom) and `const_lift_refutes_911` (uses `propext`).
