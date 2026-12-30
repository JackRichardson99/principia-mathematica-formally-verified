# A controlled advance into ∗10 (CL-122)

23 December 2026 · Claude (AI-assisted) · experimental, isolated from the baseline, pending independent review by Codex. No ∗10 proposition is declared formalized.

| Proposition | Reading used | Result | Calculus | Depends on |
| --- | --- | --- | --- | --- |
| ∗10·24 | φy . ⊃ . (∃x).φx | `pm1024`, at every body | `Trace` (unchanged) | ∗9·1 only |
| ∗10·25 | (x).φx . ⊃ . (∃x).φx | `pm1025`, at every admissible body, given one individual name | `XTrace` | ∗10·1 (`pm101_general`: the extended ∗9·05 step and ∗2·1 at a quantified formula), ∗9·1, Syll at quantified formulas (`S911.syll`, ∗1·6 in `XTrace`) |
| ∗10·25 in `GTrace` | same | `pm1025_in_G` | `GTrace` | as above, through `C_sub_E` |

All three are axiom-free (`Star10Advance.lean`).

## Dependencies on unresolved ∗9 results

- No result here uses a fixed-variable ∗9 entry. Each is proved at every admissible body directly, so none depends on the open formula-for-predicate substitution (CL-118).
- ∗10·25 depends on the extended scope (`XTrace`, through ∗10·1). It does not use generalized ∗9·11, so it does not depend on the open question of CL-119.
- ∗10·25 assumes an individual name in the context. PM's ∗10·25 likewise presupposes that something exists. In the typed semantics, the individual assumption is the one recorded as open in CL-120.

## Not checked

The readings of ∗10·24 and ∗10·25 are the standard ones. They have not been compared with the 1910 page images. That comparison comes before any claim of fidelity, as STAR-10-READINESS.md already says for ∗10·27.
