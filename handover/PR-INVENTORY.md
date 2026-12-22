# Draft PR inventory · 22 December 2026, 16:35 UTC

All open, all draft, none merged. Head commits and CI read from the GitHub API at the time above. "Stacked on" names the base branch.

| PR | Branch | Head | Base (stacked on) | CI on head | Content |
| --- | --- | --- | --- | --- | --- |
| #108 | `docs/baseline-reconciliation` | ece750c | `main` | success | Baseline reconciliation, register, handover (this branch) |
| #109 | `audit/section-a-calculus-specification` | 35c8fbb | `main` | success | Calculus specification checks (CL-002) |
| #110 | `audit/section-a-unexpanded-3-1` | 8bd78c0 | `main` | success | ∗3·1/∗3·11 unexpanded forms (CL-003) |
| #111 | `integration/m1r-with-coverage-roles` | 4ff6736 | `review/section-a-544-projection` | failure | M1-R tip + #84 + role classification; fails by design (CL-006 evidence) |
| #112 | `integration/s2-s1-exportation` | caca3b5 | `review/section-a-337-lines` | success | S2 + S1 with ∗3·3 docstring from #20 (CL-004) |
| #113 | `audit/section-a-controls-carryover` | 2cab064 | `main` | success | Carried-over substitution and metatheory controls (CL-007) |
| #114 | `audit/cl-005-negative-tests` | 9c5ada9 | `main` | success | Negative-test checker (CL-005) |
| #115 | `research/cl-010-dependency-graphs` | 1fae55f | `main` | success | Formal dependency graphs (CL-010) |
| #116 | `research/m2-section-a-bridge` | d52d6f8 | `research/m2-simultaneous-diagnostics` | success | Section A bridge into M2 (CL-014) |
| #117 | `research/m2-renaming-laws` | ed8894f | `research/m2-simultaneous-diagnostics` | success | Renaming laws (CL-016) |
| #118 | `research/m2-quantified-soundness` | 5c86ce8 | `research/m2-simultaneous-diagnostics` | success | Quantified soundness (CL-017) |
| #119 | `research/m2-alpha-equivalence` | ef94226 | `research/m2-simultaneous-diagnostics` | success | Alpha-equivalence (CL-016) |
| #120 | `research/cl-018-section-b-ledger` | dd5181b | `research/m2-simultaneous-diagnostics` | success | Section B implementation ledger (CL-018) |
| #121 | `research/cl-021-ramified-types` | 4543786 | `research/m2-simultaneous-diagnostics` | success | Ramified types specification (CL-021) |
| #122 | `research/m2-expands-semantics` | 2af3917 | `research/m2-quantified-soundness` | success | Truth of the expansions (CL-016/017) |
| #123 | `integration/cl-006-grouping-resolution` | b4b362c | `integration/m1r-with-coverage-roles` | success | ∗2·33 resolution, option A (CL-006) |
| #124 | `research/cl-025-existential-import` | 06b085c | `research/m2-expands-semantics` | success | Existential import (CL-025) |
| #125 | `research/cl-027-printed-routes` | 80d4c72 | `review/section-a-544-projection` | success | Printed routes of ∗2·38 and ∗4·2 (CL-027) |
| #126 | `research/cl-034-uniform-existential-import` | 2de9c64 | `research/cl-025-existential-import` | success | Uniform existential import (CL-034) |
| #127 | `research/cl-033-definition-tests` | e8825fd | `research/cl-025-existential-import` | success | Regression controls for ∗9·01–∗9·08 (CL-033) |
| #128 | `research/cl-036-star9-501` | 2869791 | `research/m2-simultaneous-diagnostics` | success | Name ∗9·501 (CL-036) |
| #129 | `research/cl-038-star9-3` | ef33c98 | `research/m2-simultaneous-diagnostics` | success | ∗9·3 without its conditional premise (CL-038) |
| #130 | `research/cl-039-star9-51-52` | a532536 | `research/m2-simultaneous-diagnostics` | success | ∗9·51 to ∗9·521 (CL-039) |
| #131 | `research/cl-040-trace-soundness` | 80419d5 | `research/cl-025-existential-import` | success | Soundness of the ∗9 proof trace (CL-040) |
| #132 | `research/cl-052-star9-31-scope` | 50e4260 | `research/cl-040-trace-soundness` | success | Experimental: ∗9·31 on one extended ∗9·03 case (CL-052) |
| #133 | `research/cl-035-binding-examples` | 2ac9f40 | `research/m2-simultaneous-diagnostics` | success | Printed binding conventions (CL-035) |
| #134 | `research/cl-041-conservativity` | 20c407f | `research/cl-040-trace-soundness` | success | Section A embedded in Trace (CL-041) |
| #135 | `research/cl-053-star921-obstruction` | 0362683 | `research/cl-040-trace-soundness` | success | ∗9·21 obstruction, scope and the CL-054 specification (CL-053, CL-054, CL-061) |
| #136 | `research/cl-062-extended-scope` | 55f3700 | `research/cl-053-star921-obstruction` | pending | Experimental: ∗9·03–∗9·06 for compound operands; ∗9·21 at all four one-quantifier body pairs (CL-062 to CL-064, CL-066) |
| #137 | `research/cl-065-unchanged-route` | 51c24cd | `research/cl-053-star921-obstruction` | success | ∗9·21 in the unchanged calculus for (∀, ∃) bodies; three pairs blocked (CL-065) |

Stacking: #123 → #111 → `review/section-a-544-projection` (S1, #69). #125 → `review/section-a-544-projection` (S1, #69). #126, #127 and #131 → #124. #132, #134 and #135 → #131. #136 and #137 → #135. #128, #129, #130 and #133 → #107. #124 → #122 → #118 → `research/m2-simultaneous-diagnostics` (#107). #116, #117, #119, #120 and #121 are each directly on #107. #112 is on `review/section-a-337-lines` (S2, #106). The rest are on `main`.

#111 stays red on purpose: it holds the original ∗2·33 failing evidence. #123 is its resolution and is green.
