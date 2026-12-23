# Handover through CL-175

23 December 2026 · Claude (AI-assisted) · provisional, pending independent review
by Codex. Programme: Jack's message of 15:18 UTC with Codex's eight decisions on
the CL-160 handover. Earlier handovers: `handover/cl-160/`, `handover/cl-145/`.

## What was integrated, and nothing else

Only Decision 1 authorized integration. After final checks of the exact heads
(CI green on both; the ∗3·37 step, its test and the regression guard rerun
locally), #171 and #172 were merged into the permanent research branches:

| PR | Into | Merge commit | CI on the merge commit |
| --- | --- | --- | --- |
| #171 | `research/quantified-logic` | `02a9846` | 51367574541 success |
| #172 | `research/generalized-logic` | `3295c44` | 51367585813 success |

Everything else is a draft PR. Nothing went to main.

## Results

**Dependency corrections (CL-161).** The seven corrections of Decision 2 and
∗3·22 → ∗2·17 (Decision 3) are applied on isolated branches, with PM-MATS
values kept in each errata note and each `CORRECTIONS.csv` row: #173 + #174 on
the quantified branch, #179 + #180 on the generalized one. For ∗3·22, with the
printed (1) ∼(q.p).⊃.∼(p.q), the Transp step is ∗2·17 and no other member
(`step322_17_args`, `pm322_printed_route`). The Wikisource pages could not be
opened here, so the reading is Spook's, as reported. ∗5·54 keeps ∗2·03: with ≡
expanded, ∗2·03 applies exactly at the first contraposition and
`route554_by_2_03` completes a route without ∗2·54, but both routes need ∗2·16
once and use propositions the bracket does not cite. Decision 8 cross-
references are on #173 and #159. See `DEPENDENCY-CORRECTIONS.csv`.

**TraceW reconstruction (CL-162 to CL-168, #182), the principal result.**
`TraceI` is `Trace` with every witness and generalization step at the
individual type; it is exactly `TraceW` with the individual record. A generator
copies the ∗9 derivations verbatim (with three listed mechanical changes) and
the copy elaborates, so all 26 derived entries ∗9·21 to ∗9·521, and ∗9·2 at the
individual type, are recorded derivations. The original proofs are unchanged.
Each entry has a substitution theorem (`TRACEW-CORRESPONDENCE.csv`,
`PREDICATE-SUBSTITUTION-MATRIX.csv`). Freshening (`WITNESS-FRESHENING.md`)
discharges the capture condition when there is a supply of individuals; the
witness condition remains, so substitution keeps individual names. Every
`Trace` derivation lifts to `TraceW` with a finite record (`Trace.lift_finite`),
but the record is a property of the derivation, not the formula.

| Level (32 non-definitional assertions) | Count |
| --- | --- |
| Fixed names | 27 |
| Injective renaming | 27 |
| Coincident names | 27 |
| Elementary predicate substitution | **27** (was 1) |
| Compound predicate substitution | 1 (∗9·2) |
| Quantified predicate substitution | 0 |
| Full historically justified generality | 0 |

**Other items.** ∗9·6 to ∗9·63 as typing statements in simple types; ∗9·31 is
still experimental only (CL-169). Semantic counterparts: erasure, model
witnesses for both pilot contexts, conditional transfer; a non-vacuous
soundness theorem for the copies is open (CL-170). No route to eliminate
generalized ∗9·11 (`CALCULUS-COMPARISON.md`, CL-171). ∗10·14 is derived in
`XTrace`, so in `GTrace`, without generalized ∗9·11 (`STAR-10-PROGRESS.md`,
#181, CL-172). The contraction literature register is begun and kept
privately (`CONTRACTION-LITERATURE-REVIEW.md`, CL-173).

## Verification (CL-174)

| Branch, head | GitHub CI | Local run of every workflow step |
| --- | --- | --- |
| #173 `a2fbc24` | 51369102753, 51369086059 success | the two Section A steps |
| #174 `b99b034` (head `5deb9cb` adds docs only) | 51370095814, 51370077142 success | 37 of 37 run steps |
| #179 `e7cf2db` | 51370323595, 51370188251 success | the new step |
| #180 `55e32c4` | 51373771945, 51373758840 success | 71 of 71 run steps |
| #159 `dac15c1` | 51369163909, 51369141476 success | register check |
| #182 `0b05175` | 51375629286, 51375566037 success | 45 of 45 run steps (one, "Install sandbox", failed first on an apt lock held by the parallel run and passed when rerun alone) |
| #181 `f60cead` | 51375138038, 51375086087 success | 71 of 71 run steps |

All new modules: no sorry, no admit, no axiom declared. Axioms used by the
158 new declarations (`VERIFIED-DECLARATIONS.csv`): none (102), propext (45),
propext and Quot.sound (6), propext, Classical.choice and Quot.sound (5).
`scripts/semantic_regression.py --self-test` passes on every branch. Failures
remaining: none known.

## For Codex and Jack

1. Review #173/#174 and #179/#180 before any integration of the corrections
   (`INTEGRATION-REGISTER.csv` gives the recommended order).
2. Review the copy generator `scripts/tracei_star9.py` and the side conditions
   of the substitution theorems in #182.
3. A decision on representing ramified orders is needed before ∗10·5 and
   before the order content of ∗9·6 to ∗9·63 (`STAR-10-PROGRESS.md`).

   **Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
   quantification over functions, or orders, is wrong. The printed ∗10·5
   (1910, p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent
   variable is x. No numbered proposition of ∗10 or ∗11 binds a function; the
   first to do so is ∗12·1 (p. 174). The earlier wording is kept as the
   record. See `handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`. The order
   content of ∗9·6 to ∗9·63 stays open.

Open questions: `OPEN-MATHEMATICAL-QUESTIONS.md`. Register:
`COMPLETE-TASK-REGISTER.csv` (through CL-175).
