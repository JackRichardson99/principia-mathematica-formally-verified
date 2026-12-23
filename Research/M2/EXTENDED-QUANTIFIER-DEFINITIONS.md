# Experimental: ∗9·03–∗9·06 for compound operands (CL-062)

Investigation only, authorized by Jack and Codex on 22 Dec 2026. Not part of the authoritative calculus. AI-drafted, pending review by Codex.

## What is added

`Research/M2/ExtendedScope.lean` defines `XAtStep`, which has the original `AtStep` as one constructor (`base`) and four new cases:

| Case | Rewrite | Original counterpart |
|---|---|---|
| `ext03` | (a).p ∨ r ⇒ (a).(p ∨ ↑r) | d03 requires r elementary |
| `ext04` | r ∨ (a).p ⇒ (a).(↑r ∨ p) | d04 requires r elementary |
| `ext05` | (∃a).p ∨ r ⇒ (∃a).(p ∨ ↑r) | d05 requires r elementary |
| `ext06` | r ∨ (∃a).p ⇒ (∃a).(↑r ∨ p) | d06 requires r elementary |

↑r is `shift r`, the operand moved under the new binder. `XAtStep` also has the same congruence rules as `AtStep`. `XTrace` is the original `Trace` (constructor `base`), closed under `XAtStep` context steps, detachment and ∗9·13.

## Conditions

- **Formula class:** any Ready M2 formula. The operand r may contain quantifiers, free names and bound indices.
- **Occurrence, freshness and capture:** these are handled by the lift. r is shifted under the new binder, so no index of r can be captured. No freshness side condition is needed, because no name is introduced. Without the lift the case is false (`unlifted03_wrong`).
- **Types:** the bound type a is any type. The typing of r is unchanged by the lift.
- **Scope:** a step moves one quantifier one level outward, from a disjunct to the whole disjunction. A quantified formula keeps its outer quantifier (`xhead_kept`). There is no step from ∀∃ to ∃∀ (`no_swap`). No unrestricted quantifier interchange is added: the order of quantifiers within each disjunct is kept.
- **Existence:** ext05 and ext06 are true only when a value of the bound type exists, exactly as for d05 and d06 (`ext05_iff`, and `ext05_empty` over an empty domain). ext03 and ext04 hold over every domain.

## Relation to existing cases

- **Special cases:** d03–d06 are ext03–ext06 with r elementary. bothUniv is ext03 with r universal, bothExist is ext05 with r existential, and #132's univExist is ext03 with r existential.
- **∗9·07 and ∗9·08:** each is derivable as two extended steps, for any operands (`d07_via`, `d08_via` in General921X.lean).
- **Original constructors:** none of SectionB's constructors, statements or verification steps is changed.

## Why this is the smallest test of the argument

The ∗9·21 example in CL-064 needs a step that pulls a quantifier out of either disjunct while the other disjunct is still compound. It uses ext03, ext04, ext05 and ext06. A smaller set, for example only the left-hand cases, cannot place the right disjunct's quantifiers first, which the example needs.
