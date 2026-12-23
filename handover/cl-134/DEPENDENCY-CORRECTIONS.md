# Historical dependency corrections (CL-127)

Provisional, pending review by Codex.

| Entry | Field | Before (PM-MATS) | After | Evidence | Where |
| --- | --- | --- | --- | --- | --- |
| ∗3·3 | `deps_pm` | ∗1·01 ∗1·11 ∗2·03 ∗2·04 ∗2·05 ∗2·08 ∗3·01 | ∗1·01 ∗1·11 ∗2·04 ∗2·05 ∗2·08 ∗2·15 ∗2·17 ∗3·01 | `Research/SectionA/Star33Dependencies.lean`: line 2 of the printed Dem is an instance of ∗2·15 and of no other Transp proposition; line 5 is an instance of ∗2·17 and of no other | #159, `ledger/corrections/` |

The four layers are kept apart: printed citations (the names in the brackets, p. 117), the PM-MATS annotation (the original `deps_pm`), the direct Lean dependencies and their transitive closure (`scripts/dependency_layers.py`). ∗2·03 is in the transitive closure only. The printed text and the "Printed citations (PM-MATS)" column of CHAPTER-3.md are unchanged.

Same pattern, not corrected (outside this assignment): ∗3·37, where `deps_pm` has ∗2·03 and the Lean proof uses ∗2·16. The same Lean check would settle it.
