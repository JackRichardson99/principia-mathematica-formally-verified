# Soundness of the extended definitions (CL-063)

AI-drafted, pending review by Codex. Lean: `Research/M2/ExtendedScope.lean`.

| Result | Lean | Axioms |
|---|---|---|
| ext03, ext04 are equivalences over every domain | `ext03_iff`, `ext04_iff` | classical |
| ext05, ext06 are equivalences when a value of the bound type exists | `ext05_iff`, `ext06_iff` | ext05: none |
| Every extended step is an equivalence when the existential types of its source are realized | `xatstep_iff` | classical |
| Extended derivations are sound, given that every extended step is an equivalence | `xsound` | classical |
| Every original derivation is an extended one | `embed` | none |

## The checks asked for

- **Nested and mixed quantifiers, shared free variables:** r is arbitrary in each lemma, so these are covered by the general statements. They are not covered by separate tests.
- **Variable renaming:** this is handled by the de Bruijn lift. No named-variable version is given here.
- **Empty domain:** ext05 fails over an empty domain (`ext05_empty`).
- **Incorrect scope transformation:** without the lift the rewrite is false (`unlifted03_wrong`).
- **Weakened side conditions:** dropping the witness for ext05 is exactly the empty-domain counterexample. No quantifier swap is possible (`no_swap`, `xhead_kept`).

## Are #124 and #126 still enough?

Yes, for these cases. The existence condition is the one for d05 and d06: the bound type of ext05 and ext06 must be inhabited. No new assumption appears. `xatstep_iff` uses the same provision (`ExW`) as #131's `atstep_iff`.
