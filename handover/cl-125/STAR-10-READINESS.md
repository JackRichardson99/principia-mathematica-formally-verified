# ∗10 readiness (CL-125)

Provisional, pending review by Codex. This updates `STAR-10-READINESS.md` of #156 with CL-118 and CL-122. No ∗10 proposition is declared formalized, and no ∗10 reading has been checked against the 1910 page images.

| Need or proposition | Status | Where |
| --- | --- | --- |
| Section A at quantified formulas | `GTrace` (`liftA`); the 119 ∗1·2-free schemata in `XTrace` (`liftC`) | #156 |
| ∗10·1 | at every admissible body, `XTrace` | `pm101_general` (#156) |
| ∗10·11 | the rule `generalize` | `Trace` |
| ∗10·12 | `XTrace` | `pm1012_general` (#156) |
| ∗10·121, ∗10·122 | typing metatheory | `pm914_*`, `pm915_*` |
| ∗10·24 | **new**: at every body, unchanged `Trace` | `Star10A.pm1024` (#166) |
| ∗10·25 | **new**: at every admissible body, `XTrace`, given one individual | `Star10A.pm1025` (#166) |
| ∗10·27 | as ∗9·21, `XTrace` | `pm1027_general` (#156) |
| ∗10·01 as an equivalence | not done: needs replacement of equivalents under a binder | — |
| Using fixed-variable ∗9 results | partly: over names, yes (CL-118, `Trace.rename`); over formulas, no | #162 |
| Quantifying over functions (∗10·5 onward) | outside the current treatment (`good_excludes_function_binders`) | #156 |

## Dependencies on unresolved ∗9 results

None of the ∗10 results uses a fixed-variable ∗9 entry or generalized ∗9·11. ∗10·25 and ∗10·1 depend on the extended scope (`XTrace`).

## Next steps

1. Replacement of equivalents under binders, then ∗10·01.
2. Formula substitution for proposition names in `Trace` (CL-118 obligation 1).
3. Check ∗10's statements against the page images.
