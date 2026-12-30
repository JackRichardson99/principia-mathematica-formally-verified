# Permanent research branches: baselines (CL-135)

23 December 2026 · Claude (AI-assisted) · provisional, pending independent review by Codex.

Codex approved two permanent research branches, each created from the exact commit of a successful CL-134 rehearsal. Both commits were checked before promotion:

| Branch | Starting commit | Rehearsal branch (kept) | Rehearsal record | Rehearsal CI | First CI on the new branch |
| --- | --- | --- | --- | --- | --- |
| `research/quantified-logic` | `2e51f5b9c6f27395c063e3c589d59ddcdf483f29` | `integration/cl-134-final-a-quantified` | `handover/cl-134/INTEGRATION-REGISTER.csv`, `VERIFICATION.md` (#167) | run 51252978899, success | run 51317595439, success |
| `research/generalized-logic` | `c57f61a9f299458e753ab32a425bccfe7cc30100` | `integration/cl-134-final-b-generalized` | same | run 51255232169, success | run 51317602090, success |

Both branches were created by pushing the named commit to a new ref. Neither branch existed before, nothing was force-pushed, and nothing was merged into main. `research/quantified-logic` is an ancestor of `research/generalized-logic`. Main is unchanged at `18a14c9`.

The `Comparator` workflow runs on every push and pull request (`on: [push, pull_request, workflow_dispatch]`), so it runs on both branches and on PRs into them. Later work reaches these branches by draft PR, reviewed before it is merged into the research branch. Nothing reaches main this way.

## research/quantified-logic

**Included** (merged into main's `18a14c9` in this order): #159 (Section A reconciliation, at `31fbf34`), #16, #82, #108, #109, #110, #113, #114, #115, #135, #116, #117, #119, #120, #121, #126, #127, #128, #129, #130, #133, #134, #137, #168 (with #145 beneath it), #161 (contraction package, at `f3e3f9e`) and #162 (∗9 generalization, at `2d91ef7`). Mathematically:

- Section A in the elementary calculus `Derives` (189 theorem entries), the reconciled routes, the kept alternatives, ∗3·3's corrected dependencies, controls and negative tests.
- The quantified language of M2 (`SectionB.F`, binding, renaming, alpha-equivalence), the unchanged ∗9 calculus `Trace` (∗9·1, ∗9·11, ∗9·01 to ∗9·08, generalization, ∗10·1 in the alternative method), and its ∗9 traces: ∗9·21 restricted (#137), ∗9·3, ∗9·5 to ∗9·521, the ∗9·21 obstruction (#135).
- The supported sub-calculus `TraceS` in #145's copy, and its soundness `Recover137.soundS`.
- #168's quantified vacuity theorem (`QDefect.stepsHold_iff`) and regression guards.
- The ∗1·2 classification of Section A (#161).
- `Trace.rename` and the ∗9 entries generalized over names, with four levels of generality (#162).

**Excluded:** every experimental calculus. These are the extended scope rules (#136), general extraction (#138), the restricted extension (#139), generalized contraction and primitives (#140, #141), Section A transport (#142), the soundness-defect module that imports #136 (#143), #144's `SupS` and its certificates, #146 to #157, #160, #163 to #166, and the typed semantics (#151). #132 is closed. Nothing on this branch imports `ExtendedScope`, `Generalized911` or `TypedSemantics`.

**Verification:** 37 workflow steps. Each Lean step builds `Solution`, builds its module's M2 dependencies, compiles the module, pins every `#print axioms` line with `grep -Fx`, and fails on `error`, `sorry` or `warning`. Also: `verify.sh` (the comparator, Nanoda, Con-Ron, changed-conclusion controls, definition-body checks, isolated mutations), the unit tests, `check_ledger.py`, and `semantic_regression.py --self-test`.

**Trusted foundations:** Lean 4.35.0's kernel; the axioms `propext`, `Classical.choice` and `Quot.sound`, and no others (each is pinned per declaration); the inductive definitions `Derives` (∗1·2 to ∗1·6, ∗1·11), `Trace` and `TraceS`, and the definitions of the M2 syntax and of `evalF`. No `sorry`, no `admit`, no added axiom.

**Semantic interpretation:** `evalF` (Binding.lean). `Trace` is not sound for `evalF` in general (#143's counterexample, at a binder of type ind → ind). `TraceS`, which restricts existentials to supported types, is sound over every inhabited domain. `Soundness.sound` (Assert) is sound. `sound_given_steps` is vacuous and registered as such.

## research/generalized-logic

**Included:** everything on `research/quantified-logic`, then #166 (with the whole experimental chain beneath it, #136 and #138 to #165), #139 and #163. In the integrated form (CL-132): #144's `SupS.TraceS` and `SupS.soundS` are the canonical supported calculus; #145's copy is retired and `Recover137.lean` states its results over `SupS`; #160's bridge module is removed; `SoundnessDefect.stepsHold_iff` is taken from #168's `QDefect`. Mathematically, in addition to the above: the extended scope calculus `XTrace`, generalized ∗9·11 `GTrace` and its levels `GTraceL n`, the generalized primitives `GTraceP`, the restricted extension `RTrace`, the typed semantics (`tsound`, `txsound`, `tgsound`), the soundness-defect analysis, non-vacuity certificates, #147's guards, the existential-contraction analysis, and ∗10·24 and ∗10·25.

**Excluded:** #132 (closed) and #72 (an old stack outside both chains). The duplicate supported calculus is retired, but its PR #145 is not changed.

**Verification:** 71 workflow steps, built the same way. It also has #147's `RegressionGuards` and the merged non-vacuity registry (23 rows).

**Trusted foundations:** as above, plus the experimental inductive calculi. These calculi add rules that PM's text does not state in that form, so results in them are *experimental* and are not evidence about the unchanged calculus.

**Semantic interpretation:** `evalF` (as above), and the typed semantics `tev`/`TModels` (#151), in which `Trace`, `XTrace` and `GTrace` are sound over any inhabited domain.

## Relationship to main

Main is unchanged. Neither branch is proposed for main as a whole. Main can take, in order and each after review: #159 (Section A), then #161 (contraction, which imports only `Solution`), then the quantified chain. The experimental calculi stay on `research/generalized-logic`.

## Outstanding integration requirements

1. #159 has moved on since `31fbf34`: CL-136 (`77f0a27`) adds the ∗3·37 correction and the dependency register. A PR into each research branch is needed (CL-144).
2. #162 and #161 will move with CL-137 to CL-141. Those changes go by PR into `research/quantified-logic`, and then into `research/generalized-logic`.
3. #168 and the rehearsal's registry fix (`2e51f5b`) both need review.
4. The README resolution for #119 (both sections kept) needs review.

## Integration requirements

Work reaches a research branch only by draft PR, after review by Codex. Each
such PR must keep every existing CI step and pinned axiom line, add a step for
each new module, pass the full workflow on GitHub, and keep `Trace`, `Derives`
and `TraceS` unchanged unless a separate decision changes them. Work that
imports an experimental calculus goes to `research/generalized-logic` only.

Items still outstanding at the time of writing:

- #159 has moved to `77f0a27` (CL-136) since the rehearsal took `31fbf34`.
- #161 and #162 may change after review.
- #168 and the merged non-vacuity registry need review.
- The README resolution taken at #119 (as in CL-123) needs confirmation.
- #169 (CL-137 to CL-141) is open as a draft into `research/quantified-logic`.
