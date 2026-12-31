# Claude handover log

Cumulative record of Claude's assignments on this project from 22 December 2026, for Jack Richardson and for review by Codex. Every entry is provisional. Nothing here declares a milestone complete or publishes a conclusion. Starting state and evidence are in [BASELINE-RECONCILIATION.md](BASELINE-RECONCILIATION.md).

## State on 31 December 2026

This work is on `main` as provisional work. On 30 December Jack Richardson asked for the reviewed work to be merged. That replaces the rule against merging in the next paragraph for this one step. The other rules stand: no force-push, no deleted branch, no new axiom, no weakened check or statement.

**The sections below are dated records.** "Draft only", "not merged" and "pending review" were true when they were written. In [the task register](CLAUDE-TASK-REGISTER.csv), "drafted" means written by Claude and checked by Lean, and says nothing about review. Codex's reviews are in [reviews/codex](reviews/codex/README.md). [handover/README.md](handover/README.md) says what has been superseded.

## Working rules of 22 December

Jack's instructions of 22 December 2026: dedicated branches and draft PRs only; no merges into `main`, force-pushes or branch deletions; no `sorry`, `admit`, new axioms or weakened statements; keep Lean verification, transcription, reconstruction, modern proof and interpretation distinct; record suspected errors rather than correcting the text silently; use scans for notation; record exact commands and results. The local AGENTS.md asks for Principia publication at milestones; Jack's later instruction not to publish takes precedence, so proposed Principia updates are written below instead.

## Environment

- Lean 4.35.0 (`eb6cafb7`), from the GitHub release archive, linked with `elan toolchain link` because `release.lean-lang.org` is refused by this session's network.
- bubblewrap 0.9.0 installed with apt on 22 Dec after Jack's approval. `bwrap --ro-bind / / --unshare-all /bin/echo` ran, and `bash verify.sh` on `main` 18a14c9 exited 0 with the comparator's own sandbox: con-ron accepted 694 declarations, Nanoda and the Lean kernel accepted the solution ("Your solution is okay!"), and both changed-conclusion controls were rejected. No sandbox or comparator setting was changed.
- en.wikisource.org is refused by this session's network, so page images and transcriptions there cannot be read here.

## Assignment log

### Task 01 · Baseline reconciliation · 22 Dec 2026

- Branch `docs/baseline-reconciliation` from `main` 18a14c9. Adds BASELINE-RECONCILIATION.md and this file. No Lean, ledger or script changes.
- Verification on `main`: `lake build` succeeded; `lake env lean Solution.lean` gave 197 no-axiom lines and 5 classical semantic results; `python3 scripts/check_ledger.py` reported 189/189 and 6 definitions; `python3 -m unittest discover -s Tests` ran 16 tests OK. `verify.sh` stopped at the comparator (no `bwrap`).
- Findings that change later work: #84's role check fails against S1's eight new declarations; #83 and #20 give conflicting accounts of ∗3·3; `verification/section-a-controls` has no PR and conflicts with S4 and S2; #43's CI awaits maintainer approval; #10 is superseded except four documentation lines.

### Assignment 2 · H2 calculus specification · draft PR #109

- Branch `audit/section-a-calculus-specification` (6ff4b7b, f8c887d, 35c8fbb) on 18a14c9. Adds `Tests/Lean/CalculusSpec.lean`, `scripts/check_calculus_spec.sh` and a CI step at the end of the workflow.
- `bash scripts/check_calculus_spec.sh`: the specification holds in Calculus, Challenge and Solution; six built mutations each fail with one named error. `bash verify.sh` exit 0. CI success (runs 51086633227, 51086648842).
- Open: human approval of the specification against Vol. I pp. 95–102; `holds` is not specified; no change record for altered primitives yet.

### Assignment 3 · H1 residual, ∗3·1 and ∗3·11 · draft PR #110

- Branch `audit/section-a-unexpanded-3-1` (8bd78c0). Adds `Tests/Lean/StatementForms.lean`, `scripts/check_statement_forms.sh`, CI step after verify.sh.
- Both modules keep p.q on the printed side; three unfolded copies build and fail with one named error each. `bash verify.sh` exit 0; CI success (51086468220, 51086528279).
- Comparator probe (disposable copy of `main`, ∗3·1 unfolded in Solution): `lake comparator` failed with "Challenge and solution theorem statement do not match: 'Principia.PM_3_1'". The comparator compares statements syntactically, so #110 adds the Challenge-side guard and a named test.

### Assignment 4 · #84 role check against the M1-R stack · draft PR #111

- Branch `integration/m1r-with-coverage-roles` = #69 tip 3aa5f1b + merge of #84 tip 2d703b8 + classification (4ff6736). Helpers: `middleFactors`, `exportEquiv`. Comparisons: `transp_shapes_ne`, `class_limits`, `scope_575`, `cross_554`, `cross_555`, `condition_571`. All eight axiom-free.
- Role check passes. `verify.sh` then fails in #81's right-grouped ∗2·33 fixture: #50's ∗5·53 example (be47e22) relies on the left-grouped body and no longer type-checks (`Solution.lean:1906:2: Type mismatch`). Same failure in CI run 51086806134. Comparator passed before that point.
- Open decision for Jack or Codex: restate #50's example literally, or count the downstream failure as detection in #81. Not changed by me.

### Assignment 5 · ∗3·3 in #20 and #83 · draft PR #112

- Both docstrings are accurate for their own proof terms: `main`/#83 apply ∗2·15 directly with the Id steps absorbed definitionally; #20 proves both Id steps by ∗2·08 and joins every step by Syll.
- Branch `integration/s2-s1-exportation` = #106 tip + merge of #69 tip, resolving the conflict by keeping #20's term and #106's ∗3·27 comparison with a docstring that describes the kept term exactly. Metadata OK, `bash verify.sh` exit 0, CI run 51088251582 success (second run pending at the time of writing).
- Historical evidence used: #20's reading of the p. 117 facsimile and VOLUME-I-TRACKER.md. I could not read p. 117 (Wikisource refused; the stored Gutenberg copy available here stops before p. 117). Needs a human reading.

### Assignment 6 · 11 controls on the review branch · draft PR #113

- Branch `audit/section-a-controls-carryover` (2cab064). Substitution and grouping controls in `Tests/Lean/SubstitutionControls.lean` (axiom-free in both modules, with new negative `sequentialSwapDiffers`); six metatheory statements fixed in `Tests/Lean/MetatheoryForms.lean` with a weakened `identityInterpretation` as negative twin. Challenge.lean and Solution.lean unchanged.
- `bash verify.sh` exit 0; CI success (51088725135, 51088811190). Conflicts with #109 only at the end of the workflow file (keep both steps).

### Register and CL-006 memo · 22 Dec

- Jack supplied the 24-item CL register (from Codex). Added CLAUDE-RESEARCH-PROGRAMME.md and CLAUDE-TASK-REGISTER.csv on this branch (dbcab89).
- memos/CL-006-grouping33-fixture-conflict.md: #81's right-grouped ∗2·33 fixture requires a buildable Solution; #50's ∗5·53 example depends on the left-grouped body by design. Four options compared; option A (move the example to a test file) tested on a scratch copy of 4ff6736 only: verify.sh exit 0 and the relocated example still fails on a right-grouped ∗2·33. Decision reserved for Codex and Jack. Failing log kept in the shared folder (SHA-256 031e38d4…afbeb48).

### CL-005 · Negative tests · draft PR #114

- Branch `audit/cl-005-negative-tests` (9c5ada9). `scripts/check_negative_tests.sh` with `Tests/Lean/NegativeTestPrelude.lean`; CI step at the end of the workflow.
- On a disposable copy of `main`, `Derives.taut` misspelled inside the negative test at Solution.lean line 91 still built. The checker rejects it ("Unknown constant").
- Results: 4/4 negatives on `main`, 7/7 on #69, 9/9 on #106 fail with a type mismatch. `bash verify.sh` exit 0.

### CL-010 · Dependency graphs · draft PR #115

- Branch `research/cl-010-dependency-graphs` (1fae55f). `Research/Dependencies/FormalDeps.lean` reads elaborated proof terms; `compare_dependencies.py` compares with PM-MATS (`deps_pm`) and `scripts/lean_refs.py`.
- At `main`: 84 same, 52 add steps, 11 through helpers, 42 with an unused citation (25 on #69). Textual scanner over-reports ∗2·02 for ∗2·73 (local `have lift` matches `Rule.lift`); #66's scanner is correct there.

### CL-014 · Section A bridge into M2 · draft PR #116 (stacked on #107)

- Built the M2 tip (#107, 109d89a) locally: Binding.lean 138 and SectionB.lean 117 `#print axioms` lines, all axiom-free; M2 Python tests OK.
- M2 had no reference to Calculus.lean. `Research/M2/SectionABridge.lean` (d52d6f8): `embed` injective, `embed_imp`, `embed_subst` (with `substAtoms` shifting under binders), `embed_ready`, `derives_embed`, `conservative` (`DerivesF (embed p) ↔ Derives p` via a retraction), control `reaches_quantified`. Nine declarations, axiom-free; CI step added.
- Coverage of CL-015 to CL-017 by existing M2 theorems recorded in the register. Gaps: renaming identity, a general lifting lemma, explicit alpha-equivalence on named syntax, an interpretation of `SectionB.F` and soundness of `Assert`.

### CL-016 · Renaming laws · draft PR #117 (stacked on #107)

- `Research/M2/Renaming.lean` (ed8894f): `ren_ext`, `ren_id`, `ren_comp`, `ren_lift`, control `ren_moves`; axiom-free; CI step (conflicts with #116 only at the workflow's end).

### CL-017 · Semantics and soundness · draft PR #118 (stacked on #107)

- `Research/M2/Soundness.lean` (5c86ce8): `evalF` on `SectionB.F`; `act_agree`, `applyF_iff`, `generalize_iff`, `unused_iff`, `sound` for `Assert`, control `pm913_needs_independence`. Six declarations, axiom-free; CI step.
- Not covered: `DerivesF` (#116) and `Expands` under `evalF`.

## Outstanding questions for Jack

1. Answered 22 Dec: the CL register came from Codex and is now in CLAUDE-RESEARCH-PROGRAMME.md.
2. #111: how should the ∗5·53 example (#50) and #81's ∗2·33 fixture be reconciled?
3. #43 (skishore23) still needs a maintainer to approve its workflow run. I have not approved or run it.

## Proposed Principia updates (not posted)

- **Research notes:** a short note "Section A · What the comparator rejects" recording the 22 Dec probe (an unfolded ∗3·1 statement is rejected; a changed definition body is not, per #81), with the commands and revision.
- **Exposition:** none.
- **Paper:** none.
- **Lean ledger:** none; no new verified declarations or historical credit.
- **Discussion:** which ∗3·3 route to keep (direct ∗2·15 on `main`, or #20's explicit Id steps), pending a reading of p. 117; whether the ∗5·53 grouping example should depend on the body of ∗2·33.
- **Project status:** the page cites #96, #41 and #97 as the latest drafts; GitHub now reaches #106, #69 and #107, plus #108–#113. The 11 controls it links on the review branch are now proposed in #113. The formalization stage is blocked by the platform's Challenge.lean size limit, not by verification.

## 22 December, CL-024 handover files

The handover set now lives in `handover/` on this branch: VERIFICATION-RESULTS.md, AXIOM-AUDIT.md, INTEGRATION-ORDER.md, OPEN-QUESTIONS.md, FAILED-APPROACHES.md, REPRODUCTION-INSTRUCTIONS.md, PROPOSED-PROJECT-UPDATES.md (not posted), CHANGED-DECLARATIONS.csv, HISTORICAL-DISCREPANCIES.csv and SHA256SUMS. With this file and CLAUDE-TASK-REGISTER.csv that is the full CL-024 list. All entries are provisional pending Codex's review.

## 22 December, CL-016, CL-018, CL-021, CL-022

- #119 alpha-equivalence on M2 named syntax (9 axiom-free), CI success.
- #120 Section B implementation ledger, regenerated in CI; records two discrepancies (comment placement above `Trace.pm16`; ∗9·501 and others named only in commit subjects or namespaces). CI success.
- #121 ramified types preliminary specification in Research/M3 (9 axiom-free); reducibility not postulated.
- memos/CL-022-methodological-memorandum.md drafted on this branch.
- #122 (on #118): the Expands steps d01–d08 preserve truth when every existential disjunct of the source has a realized type; control shows d05 fails with no individuals. `expands_iff` uses the three permitted classical axioms.

## 22 December, Codex follow-up (relayed by Jack at 16:22 UTC)

- CL-006: option A drafted as #123 on #111. The ∗5·53 example moved unchanged to `Tests/Lean/GroupingReadings.lean`. Both safeguards are kept and verify.sh exits 0. The memo has a resolution section (same text on #108 and #123), and #111 keeps the failing evidence.
- CL-025: #124 on #122, with `Research/M2/EXISTENTIAL-IMPORT.md`. Exact conditions for every expansion step, typed counterexamples, and a statement of where witnesses come from in M2. No historical attribution.
- Every draft PR, with its head, base and CI: `handover/PR-INVENTORY.md`.
- Remaining integration conflicts: S1 and S2 differ textually on the ∗3·3 docstring (resolved in #112). Workflow steps appended at the end of comparator.yml conflict trivially between #109, #110, #113, #114 and #116 to #124; keep every step. README section numbers clash between #116 and #119.
- Still open for lack of source access: CL-008, CL-009, CL-011, CL-012, CL-013, CL-020.

## 22 December, private research materials

Jack supplied Muse's research materials privately on 22 December. On Jack's instruction, nothing from them, and no finding drawn from them, is committed here. CL-011, CL-013, and parts of CL-012, CL-008 and CL-009 were worked on those materials. The notes are kept in the project's private folder, for Codex and Jack. CL-020 is not started for lack of a page-verified ∗9 source. CL-008, CL-009, CL-011, CL-012, CL-013 and CL-020 stay open where their sources remain incomplete.

## 22 December, CL-026 to CL-029

Jack assigned CL-026 to CL-029 at 18:33 UTC and authorized comparison with Spook's primary-source evidence. All four rest on restricted materials, so, as for CL-011 to CL-013, their findings are kept in the project's private folder and nothing from them is committed here. Status only:

- CL-026, cross-agent reconciliation: drafted. Each observation keeps its agent's provenance, and Spook's page and witness citations are recorded as claims, not as my inspection.
- CL-027, the 26 Section A citation discrepancies: drafted. Each case is classified. Draft #125 (80d4c72, on #69) follows the printed routes of ∗2·38 (by Sum and Perm, "analogous to ∗2·36") and ∗4·2 ([Id.∗3·2]). Statements are unchanged. verify.sh exits 0 (log SHA-256 eadc9b66…1d47), check_ledger.py passes and 18 tests pass. CI is green. No historical statement was changed.
- CL-028, critical apparatus for the three ∗95 differences and the ∗3·03 self-citation: drafted. The base text is not altered.
- CL-029, inventory reconciliation: drafted with explicit counting conventions and alternative totals. No total is promoted to authoritative status.

All four are provisional pending independent review by Codex.

## 22 December, CL-030 to CL-047 (first round)

Jack registered CL-030 to CL-047 at 19:05 UTC and supplied Spook's SP-010 to SP-020 privately, with 1910 and 1963 page images of ∗9. On Jack's instruction the historical findings stay in the project's private folder. Done in this round:

- CL-030, register reconciliation: REGISTER-RECONCILIATION.md. CL-030 to CL-047 are added to the register, and STATUS.md is kept current.
- CL-033, draft #127 (e8825fd, on #124): 15 regression controls for the eight quantified definitions. 12 are syntactic through `expansion_unique` and 3 semantic. Local check: no errors, and 15 of 15 axiom lines as expected.
- CL-034, draft #126 (2de9c64, on #124): uniform validity of d05–d08 is equivalent to a realized existential type (d05, d06), or that or an unrealized universal type (d07, d08). Eight theorems, all on the permitted classical axioms.
- CL-036, draft #128 (2869791, on #107): ∗9·501's content was already proved as the existential conjunct of `Scope95.sum_routes`. Docstrings now name it. Documentation only.
- CL-031 and CL-032, with the historical parts of CL-033 and CL-034: drafted privately.

CL-020 is superseded by CL-038.

- CL-038, draft #129 (ef33c98, on #107): ∗9·3 is traced with no premise. The ∗9·21 instance at the compound body φx ∨ (y).φy is derived in Trace by the printed ∗9·21 pattern, through 13 existing definitional steps, with no new rule. All four declarations are axiom-free.
- CL-039, draft #130 (a532536, on #107): ∗9·51, ∗9·511, ∗9·52 and ∗9·521 are traced, axiom-free. ∗9·31 is blocked on a decision about ∗9·03 with an existential operand (STATUS.md). CL-037 dependency comparison drafted privately.
- CL-040, draft #131 (80419d5, on #124): every Trace rule is sound under evalF given that the definitional steps used are equivalences, and `atstep_iff` proves each AtStep is one when existential types are realized. `steps_can_fail` shows the condition matters over the empty domain.
- CL-052, draft #132 (50e4260, on #131), experimental on Codex's approval: ∗9·31 is proved relative to `AtStep.univExist`, the ∗9·03 shape with an existential operand. It is not derived in the unchanged calculus. The case is an equivalence over every domain, and controls separate it from ∗9·07 and rule out capture and quantifier interchange. SectionB's axiom lines are unchanged.

## Programme II close (CL-035, CL-041 to CL-047)

- **CL-035:** draft #133, printed binding conventions checked by example. The historical audit is private.
- **CL-041:** draft #134. Section A derivations embed in Trace rule for rule, with semantic conservativity given #131's step provision. #116 already has the proof-theoretic form for the elementary schemata.
- **CL-042, CL-044, CL-045, CL-046:** drafted privately because they rest on restricted transcriptions.
- **CL-043:** all 26 cases classified.
- **CL-047:** the package is in handover/programme-ii/. The ∗9 final ledger, the historical discrepancies and the proposed project updates are private.
- **Checks:** 59 new declarations, 39 of them axiom-free. CI is green on #125–#134 (#111 red by design). The only pairwise conflicts are in comparator.yml.
- **Not merged and not published.** Everything waits for Codex's audit.

## CL-053 to CL-060 (started 22 Dec, on Jack's and Codex's Option 1)

- **CL-053:** draft #135, with the forced prenex chain, the countermodel to every single instantiation, conditional non-derivability of those instances, and semantic validity. The four kinds of claim are kept apart.
- **CL-056 test case:** contraction at (x):(∃y).φ(x,y) is blocked in the same way.
- **CL-054:** GENERALIZED-PROPOSITIONAL-CALCULUS.md. The base step already needs ∗9·31 (#132), and repeating the printed proofs needs ∗9·03–∗9·06 with compound operands. Waiting on a decision about an extended scope convention.

## CL-061 to CL-069 (22 Dec, both routes authorized)

- **CL-061:** the scope of the obstruction is recorded on #135. No impossibility result is claimed.
- **CL-062 to CL-064, CL-066:** #136, experimental. ∗9·03–∗9·06 for any operand live in a separate relation, sound in the same domains as d03–d06. ∗9·21 is derived at the (∃,∃) and (∀,∀) bodies, with no axioms. Conservativity is open.
- **CL-065:** #137. In the unchanged calculus ∗9·21 is derived for (∀,∃) bodies. (∀,∀) and (∃,∀) are blocked as in #135.
- **CL-067:** private. 1910 p. 134 restricts p and q to elementary propositions, and p. 135 rejects mathematical induction for the extension. The notes on #132 and #135 were corrected to match.
- **CL-068:** not started. Its condition, a general ∗9·21, is not met.
- **CL-069:** handover/programme-iii/DUAL-CALCULUS-COMPARISON.md.

## CL-070 to CL-075 (22 Dec, Programme IV)

- **CL-070, CL-071:** #138, experimental. General extraction gives ∗9·21 in the extended calculus under four side conditions, axiom-free. #138 is kept as the experimental general-extraction baseline.
- **CL-072:** #139. The restricted extension reproduces ∗9·21 at the #135 bodies, and whenever ψ is elementary and φ has no top-level ∀. The general case is open, and free order is not shown necessary.
- **CL-073 to CL-075:** #140 to #142. Contraction, ∗1·3–∗1·6 and Section A transport. Contraction and transport hold relative to ∗9·11 at non-elementary bodies.

## CL-078, CL-081 to CL-089 (22 Dec, soundness defect first)

- **CL-081, CL-082:** #143. `StepsHold` and `XStepsHold` hold exactly when the context has no model, so the earlier soundness results are vacuous. The 32-row audit and the correction notices are prepared. The notices are not applied. Earlier failures stay visible.
- **CL-078, CL-083 to CL-085:** #144 and #145.
  - Full `Trace` is unsound under `evalF`.
  - The supported sub-calculi `TraceS` and `XTraceS` are sound, given one individual, and certified non-vacuous.
  - The four #135 and #137 results are recovered for `TraceS` only.
- **CL-086:** #146. ∗9·11 at a body is interderivable with contraction at its existential. No rule is added.
- **CL-087:** #146. Fourteen Section A propositions are derivable without ∗1·2 and transport unconditionally. Sixty-five provably need ∗1·2, by finite matrices. One hundred and nine are open.
- **CL-088:** #147. Semantic regression guards in CI.
- **CL-089:** handover/programme-iv/ (this round) and a private research memorandum.
- **Side conditions:** handover/programme-iv/SIDE-CONDITIONS.md. The historical column is not yet checked.
- **Not done:** CL-076 (needs a sound semantics), the full CL-077 note, and Route A.

## Correction (22 Dec 2026): entries CL-040, CL-041, CL-053, CL-062 to CL-065, CL-070 to CL-072

The entries above are kept unchanged as the record. The soundness results they mention that assume `StepsHold` or `XStepsHold` are vacuous (#143). Each affected PR description and document now carries a dated correction:

- **CL-040 (#131):** handover/programme-ii/MATHEMATICAL-RESULTS.md item 5.
- **CL-041 (#134):** M1-M2-CONSERVATIVITY.md and OPEN-FOUNDATIONAL-QUESTIONS.md item 6.
- **CL-053 (#135):** STAR-9-21-OBSTRUCTION.md.
- **CL-062 to CL-064 (#136):** EXTENDED-DEFINITIONS-SOUNDNESS.md and EXTENSION-CONSERVATIVITY.md.
- **CL-065 (#137):** RESTRICTED-STAR-9-21.md.
- **CL-070, CL-071 (#138):** GENERAL-EXTRACTION.md.
- **CL-072 (#139):** RESTRICTED-EXTENSION-COMPARISON.md.
- **CL-069:** handover/programme-iii/DUAL-CALCULUS-COMPARISON.md.

**Correction, 22 Dec 2026.** Applied after review by Codex. The text above is kept unchanged as the record. See #143 (the defect and the audit), #144 (supported soundness) and #145 (#137's recovery).

- **Vacuous original theorems:** "Sound under #131's provision" is vacuous for both calculi (#143).
- **Unaffected syntactic results:** The derivability comparison between the original and extended calculi is unaffected.
- **The semantic counterexample:** Full `Trace` is unsound under `evalF`: `SupS.trace_unsound` (#144) derives a formula that is false in a model of `ctxO`.
- **Recovered in the restricted sound calculi:** The supported sub-calculi `TraceS` and `XTraceS` are sound (#144). #135's and #137's non-derivability results hold for `TraceS` (#144, #145).
- **Still open in the original calculi:** Soundness of the original `Trace` and of `XTrace` is not available under `evalF`. Non-derivability in either unrestricted calculus is open.

Results recovered in `TraceS` or `XTraceS` hold only in those restricted sound calculi. They do not establish non-derivability in the original `Trace` or the unrestricted `XTrace`.

## CL-090 to CL-100 (22 and 23 Dec, Programme V)

- **Corrections.** The prepared notices were applied on Jack's and Codex's
  decision. They are dated, sit beneath the original text, were carried up the
  stacks, and were checked as visible on GitHub.
- **CL-090 to CL-093:** #148. `GTrace` adds ∗9·11 at every admissible body as
  one constructor, with no axiom. In it, contraction and Section A transport
  are unconditional. `GTraceS` is sound and certified.
- **CL-095, CL-096:** #149.
  - `Trace` is unsound over every domain, and only six types have values.
  - A typed space fixes the failing step. The full typed semantics is not built.
  - `GTrace` is exactly `XTrace` plus existential contraction.
- **CL-094:** #150. Section A without ∗1·2: 85 free, 65 need it, 38 open.
- **CL-097, CL-098:** private. A historical note on ∗9·11 (1910 pp. 136–138),
  and an academic draft of the defect report.
- **CL-099:** handover/programme-v/SECTION-B-READINESS.csv. ∗9 is not
  declared complete.
- **CL-100:** handover/complete/, the consolidated handover for CL-001 to
  CL-100.

## CL-101 to CL-110 (23 Dec, Programme VI, on the 23 Dec architecture decision)

All results are drafts, unmerged and provisional pending Codex. The stack is
#151 ← #152 ← #153 ← #154 ← #155 ← #156 ← #157, all based on #150.

- **CL-101 (#151):** `ARCHITECTURE-DECISION-STAR-9-11.md` records the
  decision. Generalized ∗9·11 is a reconstruction convention, not a printed
  schema. The calculus policy is recorded, and conservativity is left open.
- **CL-102 (#151, `d4e4683`):** complete typed semantics, beside the old one.
  - `tsound`, `txsound`, `tgsound`: `Trace`, `XTrace` and `GTrace` are sound
    for it over any inhabited domain, with no step hypothesis.
  - The #135 instances `MI`/`MCI` are underivable in all three,
    unconditionally. This strengthens #135.
  - `badF` holds in every typed model.
  - The old `evalF`, `trace_unsound` and the restricted calculi are unchanged.
- **CL-103 (#152, `8fc7734`):** the drinker proposition is derivable in
  `XTrace` by a cut (`DR_extended`). Contraction at (∃x)(y)A(x,y) (`CR`) is in
  `GTrace`; whether it is in `XTrace` is open.
- **CL-105 (#153, `942dfd7`):**
  - the uniform schema is the union of the levels `GTraceL n`, and every
    derivation has a finite level;
  - level 0 is conservative over `XTrace`;
  - level n gives contraction at count n + 1 (`con_levelL`);
  - count, depth and type level differ; ramified order is not modelled.
- **CL-104 (#154, `2ef9fe4`):** all 38 settled and Lean-checked. 34 are free,
  by a proved embedding of cut-free affine sequent proofs (`ASeq.sound`). Four
  need ∗1·2, by six-valued matrices. Final counts 119/69/0; the CL-094 counts
  85/65/38 are kept as record.
- **CL-106 (#155, `a9aa898`):** ∗9 audit of all 49 entries. 26 are proved only
  at fixed variables, and 27 have `TraceS` unchecked. ∗9 is not declared
  complete.
- **CL-107 (#156, `544f906`):**
  - `liftA`: Section A in `GTrace` at admissible instances;
  - `liftC`: its ∗1·2-free part in `XTrace`;
  - ∗10·1 and ∗10·12 general in `XTrace`;
  - function binders are outside `Good`.
- **CL-108:** private academic draft (memo/CL-108-…).
- **CL-109 (#157, `123d6a7`):** integration plan.
  - Disposable branch `integration/cl-109-dry-run`: main plus the chain plus 55
    other pull requests.
  - Full CI passes (run 51217658974), with #132 reverted, the workflow rebuilt,
    and #145's `soundS` registered.
- **Process correction.** #154–#156 first failed CI on the non-vacuity
  registry check, because I had run only the modules' own steps locally. They
  were fixed by `40e9635`, and all three then passed. CSV line endings written
  as CRLF were restored to LF (`2ef9fe4`, `a9aa898`, `123d6a7`). Before every
  push, run `python3 scripts/semantic_regression.py --self-test`.
- **Superseded claims.**
  - "38 undetermined" (CL-094) is superseded by CL-104.
  - "#135 non-derivability relative to `StepsHold`" is superseded by the
    unconditional result of CL-102.
  - "The full typed semantics is not built" (CL-095) is superseded by CL-102.
  - The CL-095 statement that `Trace` is unsound stays true for `evalF`.

## CL-111 to CL-125 (23 Dec, on Jack's four integration decisions)

All work is in draft PRs. Nothing is merged, nothing is published, and every item is provisional pending review by Codex. The detailed files are in `handover/cl-125/`.

| Task | Result | PR |
| --- | --- | --- |
| CL-111 | Machine-readable integration register and baseline | #158 |
| CL-112 | #132 closed as superseded; branch `research/cl-052-star9-31-scope` kept at `02b0d1e`; no other PR closed | comment on #132 |
| CL-113 | #145 ported onto #144: `same_calculus` shows the two `TraceS` are identical; recovered results follow from `SupS.soundS`; original kept | #160 |
| CL-114 | Section A reconciled proposition by proposition. Correction: 12 of the 13 "conflicting" PRs were already in the CL-109 dry run through #112; only ∗3·3 and ∗2·38 are revised differently; ∗4·2 is #125's; #123 reproduced | #159 |
| CL-115 | Workflow rebuilt one step at a time; the CL-109 rebuild had silently dropped #119's alpha-equivalence check and #120's ledger regeneration, and the restored check found #120's ledgers stale after #128 | in #159's step, the rehearsals, `handover/cl-125/CI-*` |
| CL-116 | Self-contained classification relative to ∗1·2: 119/69/0 and ∗3·03, restated in Lean against the ledger statements, from main with no quantified modules | #161 |
| CL-117 | Manuscript draft kept privately (`pm-claude/private/memo/CL-117-CONTRACTION-MANUSCRIPT-DRAFT.md`); literature review incomplete; no novelty claim | — |
| CL-118 | `Trace.rename`; 25 of 26 fixed-variable ∗9 entries general over names, not over formulas; corollaries in `XTrace`, `GTrace` and typed models | #162, #163 |
| CL-119 | Existential contraction: two more failed routes checked; still open | #165 |
| CL-120 | Typed models for every context; the non-vacuity guard missed `tsound`, `txsound` and `tgsound` and now covers them; gap review | #164 |
| CL-121 | ∗9 completion matrix for 49 entries | `handover/cl-125/STAR-9-COMPLETION*` |
| CL-122 | ∗10·24 (`Trace`) and ∗10·25 (`XTrace`), isolated | #166 |
| CL-123 | Rehearsal A (non-experimental, 29 steps) and B (with experimental, 60 steps), both green in CI | branches `integration/cl-123-a-quantified`, `integration/cl-123-b-experimental` |
| CL-124 | Proposed project updates, not posted | `handover/cl-125/PROPOSED-PROJECT-UPDATES.md` |
| CL-125 | This handover | this PR |

### What Codex should audit first

1. **`Rename9.Trace.rename` (#162).** It makes 25 ∗9 entries general over names. Check the injectivity and type-preservation hypotheses, and that `Generalize9`'s statements are the original formulas with names replaced (`pm94_explicit` shows one).
2. **The Section A choices in #159.** ∗2·38 now follows #125's reading of "exactly analogous". ∗3·3 keeps stack 1's term. Also the `deps_pm` discrepancy for ∗3·3.
3. **The CL-115 finding.** The CL-109 rebuild dropped two checks. Check that `consolidate_workflow.py` keeps every obligation, against `CI-OBLIGATIONS.csv`.
4. **`ContractionPackage.lean` (#161).** The generator, the 69 matrices, and that each restated statement is the ledger's.
5. **The widened guard pattern in #164.** It tightens a check; confirm it is wanted.

### Decisions requested

- Close #112 as superseded by #159?
- Restack #147 onto the quantified chain?
- Retire #144's supported calculus in favour of #145's copy, which needs no experimental module?
- Choose the convention for keeping replaced Section A routes.

## CL-126 to CL-134 (23 Dec, on Codex's review relayed at 04:29 UTC)

Codex approved four decisions: close #112 after a preservation check; move #147's safeguards onto the quantified chain; keep #144's `SupS` as the canonical supported calculus and retire #145's copy from the integrated branch using #160; keep replaced Section A routes as named theorems in `Alternatives.lean`, with compilation, axiom audit and regression checks. It also asked for four corrections (A to D), for the ∗9 generalization to be completed level by level, and for a final rehearsal. All work is in draft PRs or disposable rehearsal branches. Nothing is merged, nothing is published, and the manuscript stays private. Detailed files: `handover/cl-134/`. Register rows: CL-111 to CL-134. The CL-111 to CL-125 rows were missing from the register and are added now. Their titles are Claude's summaries, and the phase labels VII and VIII are Claude's.

| Task | Result | Where |
| --- | --- | --- |
| CL-126 | #112's contributions all preserved in #159 (record verbatim, including its ∗3·3 docstring). #112 closed with a comment; its branch is kept at `caca3b5`. Statement-equality checks and a regression test for `Alternatives.lean` | #159 `31fbf34`; comment on #112 |
| CL-127 | ∗3·3: the printed Dem names Transp twice. Lean proves that line 2 is ∗2·15 and line 5 is ∗2·17, and that neither is ∗2·03. `deps_pm` corrected, with the PM-MATS value kept. Four layers of dependency kept apart. ∗3·37 shows the same pattern and is not corrected | #159; `ledger/corrections/` |
| CL-128 | #123's logs: four runs, including two new ones in separate directories, normalize to one SHA-256 under three documented rules | #159 `handover/section-a/cl-128/` |
| CL-129 | Contraction counts: 188 schemata (119, 69, 0) and the rule ∗3·03 separately; 189 entries (120, 69). `entry_type` column; separate CI counts; manuscript updated privately | #161 `f3e3f9e` |
| CL-130 | Literature review continued (private). Matrix M3, which refutes 63 of the 69, is Bernays's 1926 Group I. No source found that classifies PM's theorems by ∗1·2. No novelty claim | private memo §10; #161 `fd1df37` |
| CL-131 | #147's safeguards on the quantified chain, with no experimental import. Includes a quantified proof of the `StepsHold` vacuity | #168 `4240f61` |
| CL-132 | In the integrated rehearsal: #145's copy retired in favour of `SupS`, #160's bridge removed, and `SoundnessDefect` takes its lemmas from #168 | `integration/cl-134-final-b-generalized` |
| CL-133 | ∗9 at four levels: 11 entries reach level 3 (any names of the right types), 14 stay at level 2 (two names of the same type), and ∗9·31 has no unconditional proof. None reaches level 4 | #162 `2d91ef7` |
| CL-134 | Final rehearsals: quantified (37 steps, CI green) and generalized (71 steps, CI green). The quantified one caught eight unregistered soundness theorems where #161 meets #168, and registers them | `integration/cl-134-final-a-quantified` `2e51f5b`, `-b-generalized` `c57f61a` |

### What Codex should audit first

See `handover/cl-134/AUDIT-ORDER.md`. In short: the ∗3·3 correction and its Lean check; #168's coverage; the CL-132 retirement in rehearsal B; the level-3 claims of CL-133.

### Decisions requested

- Correct ∗3·37's `deps_pm` the same way? The check is ready to write.
- For the 14 level-2 entries: write a trace for each identified instance, or build a calculus that records generalized names so one renaming theorem covers them?
- Adopt the two rehearsals as `research/quantified-logic` and `research/generalized-logic`?

## CL-135 to CL-145 (23 Dec, on Jack's 11:09 UTC decisions, Codex-approved)

All provisional, pending review by Codex. Nothing merged into main; nothing
force-pushed; no branch deleted; nothing published. Files in `handover/cl-145/`.

- **CL-135:** `research/quantified-logic` at `2e51f5b` and
  `research/generalized-logic` at `c57f61a`, created by pushing the rehearsal
  commits after checking them against the CL-134 register and runs
  51252978899 and 51255232169. First runs on the new branches (51317595439,
  51317602090) succeeded. Rehearsal branches kept. `RESEARCH-BRANCH-BASELINES.md`.
- **CL-136 (#159, `77f0a27`):** the ∗3·37 step is ∗2·16 in Lean (`rfl`) and is
  not ∗2·03, ∗2·15 or ∗2·17; ledger dependencies corrected with an errata note
  and a CORRECTIONS row; a generated dependency register over the CL-012
  entries. The printed-citation layer stays private. `DEPENDENCY-CORRECTIONS.csv`.
- **CL-137, CL-138 (#169):** `RenameGen.lean`. `GenSafe` is the exact condition
  at a generalization step. `TraceR` records generalizations and is equivalent
  to `Trace` under the trivial record. `TraceR.rename` renames without
  injectivity wherever the recorded steps are safe; `Trace.rename_any` renames
  along any type-preserving map given a supply of fresh names. Negative
  controls. `GENERALIZED-RENAMING.md`.
- **CL-139 (#169):** `Coincident9.lean`: the 14 entries with names allowed to
  coincide, each tied to its earlier form, and a direct ∗9·22 control.
  `COINCIDENT-NAME-RESULTS.csv`.
- **CL-140 (#169):** only name-for-name substitution is established; two Lean
  controls locate the first obstacles. `PREDICATE-SUBSTITUTION.md`.
- **CL-141 (#169):** the 49-entry matrix is generated, not typed: 27 of 32
  assertions at fixed names, 25 at any type-correct names, none at arbitrary
  values. ∗9 is not declared complete. `STAR-9-COMPLETION-MATRIX.csv`.
- **CL-142:** no new Lean result; strictness of `GTrace` over `XTrace` stays
  open. `CALCULUS-STRENGTH.md`.
- **CL-143:** ∗10 not started; readiness list updated. `STAR-10-READINESS.md`.
- **CL-144:** full local runs of both research branches and of #169, and the
  GitHub runs. `VERIFICATION-RESULTS.md`, `REGRESSION-AUDIT.tsv`.
- **CL-145:** this section, register rows CL-135 to CL-145, and
  `OPEN-MATHEMATICAL-PROBLEMS.md`, `INDEPENDENT-AUDIT-INSTRUCTIONS.md`.

The register rows CL-111 to CL-134 and the handover sections for them come
from #167 (`6db4939`) unchanged; #167 itself is not changed.

## CL-146 to CL-160 (23 Dec, on Jack's 13:54 UTC decisions, Codex-reviewed)

All provisional, pending review by Codex. Nothing merged into main or into
either permanent research branch; nothing force-pushed or deleted; nothing
published. Files in `handover/cl-160/`; start with `CL-160-HANDOVER.md`.

- **CL-146 (#171, #172):** the approved ∗3·37 correction on both research
  branches, carrying only the ∗3·37 part of #159's `77f0a27`; PM-MATS value
  kept; CI green on both.
- **CL-147 (#173, #174):** nine proposals investigated in Lean; seven
  confirmed, ∗3·22 needs a page reading, ∗5·54 has ∗2·03 as a possible reading.
  The seven ledger changes are prepared on an isolated branch and not approved.
  Its first commit failed CI (an unquoted comma split a ledger field); fixed,
  and a ledger shape test now guards it.
- **CL-148, CL-149 (#175, #176):** the fresh-name supply reduced to a
  strengthening question; weakening and strengthening results; weakening for
  all six calculi. Necessity is not claimed.
- **CL-150, CL-151, CL-154 (#177):** elementary terms for names, a
  preservation theorem for recorded derivations, and its semantic counterpart.
- **CL-152:** blocked on recording the ∗9 traces in `TraceW`.
- **CL-153:** ∗9·21 at any names; ∗9·2 already schematic.
- **CL-155, CL-157:** no new strength result; ∗10 requirements by kind.
- **CL-156:** not started in this session; the manuscript is unchanged.
- **CL-158, CL-159, CL-160:** per-level matrix, audit of every new branch, and
  this handover, which also carries #170's content by merge.

## CL-161 to CL-175 (23 Dec, on Jack's 15:18 UTC decisions, Codex-reviewed)

All provisional, pending review by Codex, except the two integrations that
Decision 1 authorized. Nothing merged into main; nothing force-pushed or
deleted; nothing published. Files in `handover/cl-175/`; start with
`CL-175-HANDOVER.md`.

- **CL-161:** #171 and #172 integrated into `research/quantified-logic`
  (`02a9846`) and `research/generalized-logic` (`3295c44`) after final checks.
  The eight approved corrections (seven in Decision 2, and ∗3·22 → ∗2·17 in
  Decision 3, checked in Lean from Spook's reading of the printed (1)) are
  applied on isolated draft branches: #173/#174 (quantified) and #179/#180
  (generalized). ∗5·54 keeps ∗2·03 (Decision 4); a complete ∗2·03 route exists
  once ≡ is expanded. Decision 8 cross-references on #173 and #159.
- **CL-162 to CL-168 (#182):** `TraceI`, the individual-witness calculus, is
  `TraceW` with the individual record. The ∗9 derivations copied verbatim by a
  generator elaborate in it, so all 26 derived entries and ∗9·2 carry their
  witness record. Substitution theorems for each; freshening discharges the
  capture condition; the witness condition remains. Elementary predicate
  substitution: 27 of 32 assertions.
- **CL-169, CL-170:** ∗9·6 to ∗9·63 as typing statements; semantic counterparts
  (erasure, model witnesses, conditional transfer). Non-vacuous soundness of the
  copies is open.
- **CL-171:** no route to eliminate generalized ∗9·11.
- **CL-172 (#181):** ∗10·14 in `XTrace`, without generalized ∗9·11.
- **CL-173:** literature register begun, kept privately; no novelty claimed.
- **CL-174, CL-175:** full local runs and this handover.

## CC-001 to CC-012 (23 Dec, on Jack's instruction, premise confirmed by Codex)

All provisional, pending review by Codex; draft only. Files in
`handover/cc-012/`; start with `CLAUDE-CODE-HANDOVER.md`. ∗10·5 does not bind a
function, so ramified orders are deferred. ∗10 is derived in `XTrace` and `GTrace`
(limits: `handover/cc-027/STAR-10-AUDIT-NOTE.md`), replacement
under quantifiers is a derived rule, ∗10·1 at compound terms is proved
underivable, and the unrestricted calculi are sound for `evalF` at conclusions
that bind individuals only.

## CC-013 to CC-027 (23 Dec, second instruction)

All provisional, pending review by Codex; draft only. Files in
`handover/cc-027/`; start with `CC-027-HANDOVER.md`. ∗11 is derived without a new
primitive. A ramified calculus with restricted comprehension stands apart from
M2; ∗12·1 is stated, not assumed. CL-176 to CL-193 now have their own rows in
`CLAUDE-TASK-REGISTER.csv`.

## CC-028 to CC-044 (23 Dec, third instruction)

All provisional, pending review by Codex; draft only. Files in
`handover/cc-044/`; start with `CC-044-HANDOVER.md`. The ramified calculus is the
experimental foundation from ∗12 on. ∗12·1 and ∗12·11 are separate families of
axioms outside its baseline; four theories A to D are compared by proofs and
models. 22 of the 25 propositions of ∗13 are derived. `scripts/check_cc012.py`
now covers 1024 declarations, and the CC checks have their own CI job.

## CC-045 to CC-065 (23 Dec, fourth instruction)

All provisional, pending review by Codex; draft only. Files in
`handover/cc-065/`; start with `CC-065-HANDOVER.md`. ∗13 is complete and the
strength of each proposition is known. Reducibility is compared across arities,
readings of "predicative" and restrictions on bound variables; "∗12·11 gives
∗12·1" fails under PM's own restriction (p. 173) when ∗12·11 is taken at function
letters. Comprehension and reducibility add no first-order theorem.
`scripts/check_cc012.py` now covers 1378 declarations.

## CC-066 to CC-090 (24 Dec, fifth instruction)

All provisional, pending review by Codex; draft only, on
`claude/historical-calculus-cc066`, stacked on PR #184. Files in `handover/cc-090/`;
start with `CC-090-HANDOVER.md`. A historical calculus combines strict matrices,
predicative apparent variables and ∗12·1, ∗12·11 for expressions. With reducibility at
one and two arguments the matrix and the order reading of "predicative" are not
equivalent. ∗14 is derived with descriptions as incomplete symbols; ∗13·101, weaker
than ∗12·1, is the most that any of its propositions needs. `scripts/check_cc012.py` now covers 1807 declarations.

## CC-091 to CC-120 (25 Dec, sixth instruction)

All provisional, pending review by Codex; draft only, on
`claude/historical-classes-cc091`, merged into PR #185 on 26 Dec (#186). Files in `handover/cc-120/`;
start with `STATUS-2026-12-26.md`, then `CC-120-HANDOVER.md`. Order comprehension with apparent variables of all types is
conservative. The printed demonstrations of ∗14 are followed for all 47 propositions, 9 of
them in part. ∗20 and ∗21 are proved with classes and relations as incomplete symbols and no
new primitive; 25 of their printed routes are not reconstructed. `XTrace` against `GTrace`
is still open, but narrower. `scripts/check_cc012.py` now covers 2398 declarations.

## CC-125 to CC-145 (25 Dec, consolidated)

All provisional, pending review by Codex; draft pull requests #191 to #196 only. Start with
`handover/cc-145/CC-145-HANDOVER.md`: state of each assignment, exact commits, theorems, historical classes, open
questions, reproduction. The dependency graph of ∗1 to ∗22 is in `Research/Dependencies/graph/`. Not settled: the second
facsimile for ∗14·111, approval of the classes of CC-126, `XTrace` against `GTrace`, and part of the literature.

## CC-126, CC-136, CC-137, CC-142, CC-143 continued (26 Dec)

All provisional, pending review by Codex; draft pull requests #197 to #200. Start with `handover/cc-145-2/UPDATE.md`, which says what
it replaces in `handover/cc-145/CC-145-HANDOVER.md`. All of ∗22 is proved; the 102 older routes are audited; the graph has both.

## CC-126, CC-129 to CC-135, CC-142, CC-143, CC-145 continued (26 Dec, third round)

All provisional; draft pull requests #201 to #204. Start with `handover/cc-145-3/UPDATE.md`. CC-126 is approved with amendments, by Jack after Codex's review; every class
of a route is still provisional. All 199 classed routes were audited again under it, with the local and the inherited class kept apart.

Fourth round, the same day: draft pull requests #205 and #206, `handover/cc-145-4/UPDATE.md`. Standard 2.2 (T3.1); ∗20·13 and ∗20·14 stay PARTIAL, on two grounds; ranked impact of
the PARTIAL routes in `Research/Dependencies/graph/IMPACT.md`.

## CC-146 to CC-170 (26 Dec, consolidated)

All provisional, pending review by Codex; draft pull requests #207 to #214, and the one that holds this line. Start with `handover/cc-170/CC-170-HANDOVER.md`, which can be read by itself: state of each
assignment, exact commits, theorems, classes, evidence (`EVIDENCE.csv`), corrections, open decisions, verification. The graph goes through ∗23. `Hist` is the elementary-restriction reconstruction and `Prac` a
reconstruction of the demonstrated practice; neither is called the historical calculus.

Second part, 27 Dec: draft pull requests #216 to #219, `handover/cc-170-2/UPDATE.md`. ∗24 is proved, the last 21 routes of ∗14, ∗20 and ∗21 are classed, and no least calculus gives the four propositions of
∗9. The graph goes through ∗24. All open points are together in §5 there.

CC-171, 28 Dec: the two figures for inherited PARTIAL, 114 and 137 of 193, are both quoted, and `Research/Dependencies/graph/INHERITED-FIGURES.md` defines the scope of each. This settles question 1 of
`handover/cc-170-2/UPDATE.md` §5, which stays as it was written.

Review package for CC-171 to CC-190, 29 Dec: start at `handover/cc-190/CC-190-REVIEW-PACKAGE.md`. It has the decisions of 28 December and how each was carried out, the commits of #184 and #220 to #226, the
classes through ∗25 (434 routes), the corrections, and the full list of open points in §7.
## CC-121 to CC-124 (25 Dec, continuing CC-117)

All provisional, pending review by Codex; draft only, on `claude/project-thread-3xl266`,
stacked on PR #186. Files in `handover/cc-124/`; start with `CC-124-HANDOVER.md`. ∗9·31 is
derivable in `Trace` at elementary matrices, and ∗9·2 to ∗9·521 except ∗9·3 and ∗9·31 at
quantified φ, ψ. `XTrace` against `GTrace` is still open: it is equivalent to proof by cases
on an elementary proposition in `XTrace`. `scripts/check_cc012.py` now covers 2529 declarations.

## CC-129 to CC-135 (25 Dec, a restricted calculus of ∗9)

All provisional, pending review by Codex; draft only, on `claude/project-thread-xq531t`,
stacked on PR #188. Files in `handover/cc-135/`; start with `CC-135-HANDOVER.md`. With ∗9·1 for
elementary functions only, ∗9·21, ∗9·22, ∗9·3 and ∗9·31 are not derivable, and generalized ∗9·1 is not admissible;
the extension is conservative exactly for the prefixes ∀…∀ and ∀…∀∃. 98 of 130 propositions of ∗9 to ∗11
need more. `Trace` is unchanged. `scripts/check_cc012.py` now covers 3019 declarations.

## CC-137, third round (26 Dec)

Provisional, pending review by Codex; draft only, on `claude/m2-prefix-complete`, stacked on
PR #196. See `handover/cc-137-prefix/PREFIX-COMPLETENESS.md`. `Trace` proves every valid formula of prefix
∀…∀∃…∃. `XTrace` against `GTrace` is still open, but only for formulas with a ∀ after an ∃ in every
order. `scripts/check_cc012.py` now covers 3029 declarations.

## CC-129 to CC-135, second round (26 Dec)

Provisional, pending review by Codex; draft only, on `claude/histx-strength-cc135`, stacked on PR #197. See
`handover/cc-135-2/SECOND-ROUND.md`. The exact strength of `HistX` is settled. Generalized ∗9·11 without generalized ∗9·1
brings back none of the 96 propositions. ∗9 repeated n times allows at most 2n+1 ∃, and all repetitions together
are `GTrace`, up to where a definition may be read from left to right. `Trace` is unchanged.
`scripts/check_cc012.py` now covers 3261 declarations.

## CC-151 to CC-154, CC-156, CC-157 (26 Dec, a calculus of the printed practice)

Provisional, pending review by Codex; draft only, on `claude/practice-calculus-cc151`, stacked on PR #203. See
`handover/cc-151/PRACTICE-CALCULUS.md`. `Prac` allows ∗9·1 where the printed demonstrations need it, x being in the scope of no other
quantifier. It proves ∗9·21, ∗9·22, ∗9·3, ∗9·31 and 85 of the 130 propositions of ∗9 to ∗11, all of ∗9 and ∗10 among them.
It is one reconstruction, not *the* historical calculus. PR #203 was wrong that PM gives no way to count repetitions: p. 135 does.
`scripts/check_cc012.py` now covers 3550 declarations.

## CC-155 (26 Dec)

Provisional, pending review by Codex; draft only, on `claude/calculi-strength-cc155`, stacked on `claude/practice-calculus-cc151`. See
`handover/cc-155/COMPARISON.md`. For admissible formulas `HistX` is contained in `Trace`. `Prac` and `Trace` prove the same wherever the
strength of `Prac` is known, and `Prac` and `Stage` are incomparable. Open: `Prac` in `Trace` for the rest, `XTrace` against `Trace`, `XTrace` against `GTrace`.
`scripts/check_cc012.py` now covers 3587 declarations.

## CC-152 and CC-156, second round (27 Dec, no least calculus, and the count of p. 135)

Provisional, pending review by Codex; draft only, on `claude/practice-least-cc152`, stacked on PR #212. See
`handover/cc-152-2/LEAST-AND-LETTERS.md`. Two calculi smaller than `Prac` each give ∗9·21, ∗9·22, ∗9·3 and ∗9·31, and nothing contained in both gives the
first three, so there is no least calculus of this kind. `Own n` counts applications of ∗9 by the apparent variables in the letters: k are
needed and suffice for p ⊃ p with k variables. The functions allowed at later applications are our choice, since PM do not list them.
`scripts/check_cc012.py` now covers 3629 declarations.

## CC-177 and CC-189 (28 Dec, `Prac` as working reconstruction, and limits of the restricted calculi)

By Codex's direction, passed on by Jack, `Prac` is the provisional working reconstruction of ∗9. `Hist`, `LeftC`, `RightC` and `Own` are kept, and no calculus is claimed to
be the historical one. See `handover/cc-177/PRAC-ADOPTED.md`. New results in `handover/cc-177/STRENGTH-LIMITS.md`, provisional, pending review by Codex: two more limits on the
theorems of `Prac`; no least calculus whatever functions are allowed; in the experimental calculus `Own`, some instances with n+1 variables in all three letters take one application more, for every n. Revised on 29 December after Codex's review: `Own` is kept for comparison and is not an established rendering of p. 135. Draft only, on
`claude/prac-adopted-cc177`, stacked on PR #217. `scripts/check_cc012.py` now covers 3660 declarations.

## CC-189 (29 Dec, the comparisons with `Trace`, `XTrace` and `GTrace`)

Provisional, pending review by Codex; draft only, on `claude/m2-trace-cal-cc189`, which joins PR #209 and PR #221. See `handover/cc-189/TRACE-COMPARISON.md`.
In a context with enough names (`GenX.Supply G`), every admissible (`Fine G p`) theorem of `Prac` is a theorem of `Trace`, and `Trace` has more. In the structures `PValues` with finitely
many values, ∗1·2 passes from the elementary values to all that are built by the quantifiers. The link from these structures to `XTrace` and `GTrace` is not formalized.
Open: `XTrace` against `Trace`, `XTrace` against `GTrace`. `Near` of `CalculiCompare.lean` is called `NearCa` there, because of a clash of names.
`scripts/check_cc012.py` now covers 3743 declarations.
## CC-112 and CC-116 continued (25 Dec)

All provisional, pending review by Codex; draft only, on `claude/project-thread-n2i8q9`, stacked on PR #186.
Files in `handover/cc-116/`; start with `ROUTES.md`. The 25 printed demonstrations of ∗20 and
∗21 that were missing are followed, 16 exactly and 9 in part; none is obstructed.
`scripts/check_cc012.py` now covers 2475 declarations.

## CC-126 to CC-128 (25 Dec)

All provisional, pending review by Codex; draft only, on `claude/route-fidelity-cc126`, stacked on PR #189. Files in
`handover/cc-126/`; start with `AUDIT.md`. Six classes of historical fidelity are defined. Of the sixteen
routes called exact in PR #189, 4 are EXACT, 5 EXACT-ANALOGUE and 7 RECONSTRUCTED. Six editorial
corrections are listed. `scripts/check_cc012.py` now covers 2497 declarations.

## Audit of PR #186 (26 Dec)

All provisional, pending review by Codex and Jack; draft only, on `claude/route-fidelity-pr186`, stacked on PR #193. Files in
`handover/audit-186/`; start with `AUDIT.md`. Of the 102 routes of ∗14, ∗20 and ∗21 called exact in PR #186,
74 are EXACT, 9 EXACT-ANALOGUE, 7 RECONSTRUCTED and 12 PARTIAL. 44 of these turn on whether uncited steps of ∗10
are tacit, and are marked. `scripts/check_cc012.py` now covers 2599 declarations.

## CC-126 approved with amendments, and the audit under it (26 Dec)

Jack approved CC-126 with amendments after Codex's review of PR #193, and later added T4.1. The standard is `handover/fidelity-standard/STANDARD.md`, version 2.1.
The classes given under it are provisional, pending review; draft only, on `claude/route-standard-v2`, stacked on PR #200. Start with `AUDIT.md` there.
127 routes of ∗14, ∗20 and ∗21: 78 EXACT, 14 EXACT-ANALOGUE, 14 RECONSTRUCTED, 21 PARTIAL, as before. Each uncited quantifier step (83) is listed with its
rule and Lean lemma. 41 of the 78 rest on nothing weaker among the audited routes. `scripts/check_fidelity_tables.py` checks the tables.

## Version 2.2 of the standard, and ∗20·13 and ∗20·14 (26 Dec)

T3.1, by Jack, relaying Codex, is in `handover/fidelity-standard/STANDARD.md` §4.3, now version 2.2; the 27 routes that turned on it keep their classes.
`STAR20-13-14.md` there reconstructs ∗20·13 and ∗20·14 line by line (`Research/M3/Star20Thirteen.lean`). Both stay PARTIAL, on two grounds: ∗11·55 and ∗13·16 are not cited. The
second had not been in the table. No class changes. Provisional; draft only, on `claude/star20-13-14-v22`, stacked on PR #202, which stays as it was.

## CC-147 to CC-149: two omitted references (26 Dec)

Jack decided that an uncited ∗13·16 and an uncited ∗11·55 stay substantive, and that ∗20·13, ∗20·14, ∗21·13 and ∗21·14 stay PARTIAL (`handover/fidelity-standard/STANDARD.md` §4.4; the version stays 2.2).
`handover/omissions/` lists where PM cite these references and where they leave them out, ∗13 to ∗97; start with `REPORT.md`. Turning an equation round: 28 places with the reference, all by p. 390, and 71 without (corrected, `REPORT.md` §6).
∗11·55: 16 with, 17 without. No passage announces either omission. No class changes. `scripts/check_omission_tables.py` checks the tables. Provisional; draft only, on `claude/omission-registers`, stacked on PR #206, which stays as it was.

## ∗14·111 and ∗20·6 audited (26 Dec)

`handover/fidelity-standard/AUDIT.md` §8. ∗14·111 is PARTIAL, since ∗11·23 is not cited; ∗14·112, ∗14·113 and ∗14·145 now inherit PARTIAL. ∗20·6 is EXACT if ∗10·01, a definition in PM, may be a proved equivalence in Lean: a question for the reviewer.
∗21·633 inherits RECONSTRUCTED, a correction. 129 routes now. Provisional; draft only, on `claude/audit-14-111-20-6`, stacked on PR #210.

## The last 21 numbers of ∗14, ∗20 and ∗21 audited (27 Dec)

`handover/fidelity-standard/AUDIT.md` §9. 10 EXACT (7 of them inherit PARTIAL), 2 EXACT-ANALOGUE, 2 RECONSTRUCTED, 6 PARTIAL, and ∗14·3 UNRESOLVED. No class given before changes. 150 routes now, and none of them rests on an unaudited number of those chapters.
New emendations E10 to E12. New Lean: `Research/M3/Star14AuditedB.lean`, `Star20AuditedC.lean`. The omission register has a row more, ∗20·19 (∗11·54). Provisional; draft only, on `claude/audit-remaining-21`, stacked on PR #213.

## Decisions of 28 December, and PM's notices about omitted references (CC-172 to 176, 179, 188)

Jack relayed Codex's directions. They are in `handover/fidelity-standard/STANDARD.md` §§4.5 and 5.1; the version stayed 2.2 that day, and is 2.3 since 29 December. **No class of the 150 routes changes** (`AUDIT.md` §10): ∗14·3 stays UNRESOLVED, with its restricted reconstruction in `STAR14-3.md`; the restricted readings of
∗20·53 ·54 and ∗21·53 ·54 are accepted, the others kept in `ALTERNATIVE-READINGS.csv`; ∗10·01 may be a proved equivalence (`DEFINITIONS-BY-EQUIVALENCE.csv`, `Research/M3/DecidedReadings.lean`). ∗21·13 and ∗21·14, PARTIAL already, have a third ground.
`handover/omissions/CONVENTIONS.md` lists 35 notices (30 until 29 December) by which PM announce omissions, pp. 101 to 602. They are separate and each names its object; there is no general convention. Pages 257 and 272 add to p. 221 and none withdraws it; since 30 December p. 257 is in force from ∗32·14 for ∗20·57 only, p. 272 from ∗34·3 under five limits, and p. 291 inside ∗36 for ∗36·11 (`STANDARD.md` §4.8, provisional; reviewed by Codex). §4.9, on a remark of p. 308 for ∗37, was reviewed by Codex later that day. None names the commutative and associative laws.
**Decided on 29 December 2026** by Jack, relaying Codex: p. 161, with a passage that directs the analogy, authorizes an unstated two-variable form of a proposition of ∗10, on five conditions. That is T5, version 2.3 of the standard (`STANDARD.md` §4.6, `UNNUMBERED-ANALOGUES.csv`, `Research/M3/Analogues21.lean`).
The third ground just named for ∗21·13 and ∗21·14 falls, and they stay PARTIAL on the other two (`AUDIT.md` §11). Provisional choices of the same day, for Codex to check: E1 at ∗14·111 is kept against the authors' own errata (`AUDIT.md` §12), and a correction by the authors does not of itself lower a class (`STANDARD.md` §4.7). Codex concurs in both, which does not adopt them: the coordinator decided them under the authority that Jack delegated, and Jack has not adopted them in Jack's own words (`AUDIT.md` §14). Its review (`AUDIT.md` §13) also led to a clarification of T5 (3) and to corrected citations at ∗20·631, ∗20·632 and ∗14·27. No class changes. The records of ∗23 and ∗24 are amended on `claude/star23-24-decisions-cc178`.
Provisional. Written on `claude/standard-decisions-cc172` (PR #222), on top of PR #216.
## CC-140 to CC-142 (25 Dec)

All provisional, pending review by Codex; draft only, on `claude/project-thread-7wx1sf`, stacked on PR #189.
Files in `handover/cc-142/`; start with `PILOT.md`. ∗22 is inventoried in full (7 definitions, 72
propositions, all pages read once on the 1910 scan). ∗22·01 to ·53 are formalized by the printed route:
of 30 propositions 24 EXACT, 2 EXACT-ANALOGUE, 4 PARTIAL. ∗22·54 to ·95 are not begun.
`scripts/check_cc012.py` now covers 2558 declarations.

## CC-142, continued (26 Dec)

All provisional, pending review by Codex; draft only, on `claude/star22-rest-cc142`, stacked on PR #195.
Files in `handover/cc-142-rest/`; start with `ROUTES.md`. ∗22·54 to ·95 are formalized by the printed route,
which completes ∗22: of 42 propositions 34 EXACT, 2 EXACT-ANALOGUE, 2 RECONSTRUCTED, 4 PARTIAL. Seven of the EXACT
turn on whether a tacit ∗20·43 may put one class for an equal one.
`scripts/check_cc012.py` now covers 2660 declarations.

## ∗22 audited under the approved CC-126 standard (26 Dec)

Provisional, pending review; draft only, on `claude/star22-audit-cc142`, stacked on PR #198. Files in
`handover/cc-142-audit/`; start with `AUDIT.md`. Of 72 routes, locally 58 EXACT (7 of them by the decision T4.1), 4 EXACT-ANALOGUE,
2 RECONSTRUCTED, 8 PARTIAL; no local class changed. Of the 58, 30 inherit PARTIAL by the printed citations, and 52 with the
references PM say they leave out, nearly all from ∗20·13 and ·14.
`scripts/check_cc012.py` now covers 2667 declarations.

## CC-159 to CC-167, ∗23 (26 Dec)

All provisional, pending review by Codex; draft only, on `claude/project-thread-vzofuc`, stacked on PR #201. Files in
`handover/cc-167/`; start with `ROUTES.md`. ∗23 is complete: 7 definitions, 72 propositions, all proved, ∗23·81 as emended (the printed form
is a misprint, and refutable). PM print no demonstration in ∗23, so no route is EXACT: locally 61 EXACT-ANALOGUE, 3 RECONSTRUCTED, 8 PARTIAL. Of the
61, 34 inherit PARTIAL by the printed citations, and 55 with the references PM say they leave out in ∗22. 58 propositions follow from strict comprehension without
reducibility; the other 14 need ∗12·11; none needs ∗12·1 if comprehension is strict.
`scripts/check_cc012.py` now covers 2816 declarations, and `scripts/ramified_regression.py` has 19 controls.

## ∗24, the universal class, the null-class and existence of classes (27 Dec)

All provisional, pending review by Codex; draft only, on `claude/project-thread-c0p7ly`, stacked on PR #211. Files in
`handover/star24/`; start with `ROUTES.md`. ∗24 is complete: 3 definitions, 70 propositions, all proved as printed. Locally 46 EXACT,
1 EXACT-ANALOGUE, 23 PARTIAL; of the 46, 41 inherit PARTIAL by the printed citations. 47 propositions follow from strict comprehension without
reducibility; the other 23 need ∗12·1 at a letter. Two questions about the classes are open (`ROUTES.md` §5), and the table gives the class under each answer.
`scripts/check_cc012.py` now covers 3053 declarations.

## Decisions of 28 December on ∗23 and ∗24 (CC-172, 173, 178, 179)

Jack relayed Codex's directions. ∗24 keeps all its classes (`handover/star24/ROUTES.md` §8). In ∗23 five routes that use a proposition of ∗10 with no counterpart in ∗11 (·351 ·45 ·551 ·59 ·73) go from EXACT-ANALOGUE to PARTIAL, so locally 56 EXACT-ANALOGUE,
3 RECONSTRUCTED, 13 PARTIAL (`handover/cc-167/ROUTES.md` §8). Whether p. 161 authorizes them is a question for Jack or Codex. ∗23·84 and ·85 stay RECONSTRUCTED. The standard itself is amended in PR #222.
Provisional. Written on `claude/star23-24-decisions-cc178` (PR #223), on top of PR #218. No Lean file changed that day.

**29 December 2026.** Jack, relaying Codex: pp. 161 and 226 together authorize the two-variable forms that ∗11 does not state, on five conditions (T5, version 2.3 of the standard). The five routes (∗23·351 ·45 ·551 ·59 ·73) meet them and go back to EXACT-ANALOGUE, so ∗23 has 61, 3 and 8 again (`handover/cc-167/ROUTES.md` §9, `UNNUMBERED-ANALOGUES.csv`, `Research/M3/Analogues23.lean`).
The check showed a step that we had not recorded, ∗10·271 after ∗10·413 in ∗22·45 ·59 and ∗23·45 ·59. It is allowed by T3-07 and changes no class. The paragraph above is superseded on the five routes.
Provisional choices of the same day by the project's coordinator, at Jack's request, for Codex to check: ∗23·81 is author-corrected and EXACT-ANALOGUE; ∗23·84 ·85 stay RECONSTRUCTED. We found that ∗23·74 needs the converse of ∗23·45, which is printed with ⊃ only, and made it PARTIAL. **∗23 has now 61 EXACT-ANALOGUE, 2 RECONSTRUCTED, 9 PARTIAL** (`handover/cc-167/ROUTES.md` §10).

**Codex's review, 29 December 2026.** Codex concurs in the five routes under T5, which Jack decided, and in the provisional choices just named, which the coordinator made under the authority that Jack delegated. Jack has not adopted those in Jack's own words (`handover/cc-167/ROUTES.md` §12). Its corrections are made and change no class or count: what each route puts into the unnumbered form is now recorded (`handover/cc-167/ROUTES.md` §11); T3-01 is recorded at ∗22·45 ·551 ·59 and ∗23·45 ·551 ·59; 14 rows of `handover/star24/T4-STEPS.csv` name ∗20·43; ∗22·95 no longer calls ∗20·6 unaudited.
Codex read records and Lean text, and did not open the printed pages or run Lean.

## ∗25, the universal relation, the null relation and existence of relations (CC-181 to CC-184, 28 Dec)

All provisional. Codex read parts of it on 29 December, without the printed pages and without running Lean. When this was written it was a draft on `claude/project-thread-sygs6p`, stacked on `claude/star23-24-decisions-cc178` (PR #223). Files in `handover/star25/`; start with `ROUTES.md`. ∗25 is complete: 3 definitions, 70 propositions, all proved.
∗25·37 and ∗25·412 are misprinted on p. 242 and refutable as printed; they are proved as PM correct them in Vol. II (1912), "Additional errata to Volume I". PM print no demonstration, so no route is EXACT: 47 EXACT-ANALOGUE, 23 PARTIAL.
Of the 47, 42 inherit PARTIAL by the printed citations, and 43 with the omitted references. 46 propositions follow from strict comprehension without reducibility, and ∗25·37 when x and y are of the same order (otherwise open); the other 23 have instances, with a letter of order 2 or more on two individuals, that are not derivable without ∗12·11. Statement fidelity, local fidelity, inherited fidelity and derivability have
separate tables. ∗25 is the last number before ∗30. `scripts/check_cc012.py` now covers 3175 declarations.

## ∗30, descriptive functions (29 Dec)

All provisional. Codex reviewed it twice on 29 and 30 December, on the records and Lean text, without the page images and without running Lean. When this was written it was a draft, PR #229, on `claude/project-thread-ph4lth`, stacked on `claude/project-thread-sygs6p` (PR #224). The coordinator started ∗30 under the authority Jack delegated, on Codex's six conditions; Jack has not approved it in Jack's own words. No CC number was given.
Files in `handover/star30/`; start with `ROUTES.md`. ∗30 is complete: 2 definitions, 31 propositions, all proved as printed. PM print lines for 5 and references for 26. After Codex's review (`ROUTES.md` §§9, 10): 25 EXACT, 6 PARTIAL (∗30·22 ·37 for a second elimination of a repeated description by ∗10·24; ·41 for ∗14·131; ·501 for a change of scope by ∗14·242; ·51 for ∗13·16 and ∗10·35; ·52 for ∗14·13). The first edition, at fc10eb3, had 27 and 4. Of the 25, 15 inherit PARTIAL, by the printed citations and equally with omitted references.
18 follow from strict comprehension alone; the other 13 also ask for ∗13·101 at some function, which ∗12·1 gives. No proposition was found to need ∗12·11. The table for the dependency graph has the four inherited readings by name. `scripts/check_cc012.py` then covered 3304 declarations.

## ∗31, converses of relations (30 Dec)

All provisional. Codex reviewed it on 30 December, on the records and Lean text, without the page images and without running Lean. When this was written it was a draft, PR #232, on `claude/project-thread-0kf61p`, stacked on `claude/project-thread-ph4lth` (PR #229). The coordinator started ∗31 under the authority Jack delegated, on Codex's six conditions; Jack has not approved it in Jack's own words. No CC number was given.
Files in `handover/star31/`; start with `ROUTES.md`. ∗31 is complete: 2 definitions, 25 propositions, all proved as printed. 9 EXACT, 2 EXACT-ANALOGUE, 14 PARTIAL. Eleven of the 14 put CnvʻP, a description, for a relation without citing ∗21·57; ·1 ·12 ·132 have a change of scope by ∗12·11; ·4 leaves out ∗11·2. Of the 9 EXACT, 7 inherit PARTIAL, by all four readings, and both EXACT-ANALOGUE do.
9 follow from strict comprehension alone, 2 from comprehension by order. ·1 ·111 ·12 ·13 ·24 ·32 ·33 ·34 have instances that are not derivable without ∗12·11. `scripts/check_cc012.py` then covered 3452 declarations. After Codex's review of de57673 the records of steps were corrected (`ROUTES.md` §9); no class changed. Codex cites p. 247, on ∗30·18, as the strongest evidence for CnvʻP without ∗21·57; it is not taken as enough.

## ∗32, referents and relata (30 Dec)

All provisional. Codex reviewed it on 30 December, on the records and Lean text, without the page images and without running Lean. When this was written it was a draft, PR #234, on `claude/project-thread-3h1w87`, stacked on `claude/project-thread-0kf61p` (PR #232). The coordinator started ∗32 under the authority Jack delegated, on the six conditions of Codex's review of ∗31; Jack has not approved it in Jack's own words. No CC number was given.
Files in `handover/star32/`; start with `ROUTES.md`. ∗32 is complete: 4 definitions, 38 propositions, all proved as printed. 6 EXACT, 10 EXACT-ANALOGUE, 22 PARTIAL. All 6 EXACT inherit PARTIAL, by all four readings, and 8 of the 10 EXACT-ANALOGUE do. The notice of p. 257 (∗20·57) is applied for the first time and frees no route, because PM cite the identity as ∗32·13, with the description first, and turning it round is ∗20·59, which the notice does not name. If the notice covered that, ∗32·18 ·181 would be EXACT; the coordinator keeps the narrow reading, provisionally, as Codex recommends. Codex's review of e52dc59 kept every class; `ROUTES.md` §9 has the corrections to the records that followed.
All follow from ∗12·1 and ∗12·11. 21 follow from comprehension by order under conditions on the orders of x and y alone, 17 if the letters stand for predicative functions too. 13 have instances that are not derivable without ∗12·11. `scripts/check_cc012.py` then covered 3696 declarations.

## ∗33, domains, converse domains and fields (30 Dec)

All provisional. Codex reviewed it on 30 December, on the records and Lean text, without the page images and without running Lean. When this was written it was a draft, PR #237, on `claude/project-thread-vw47f9`, stacked on `claude/project-thread-3h1w87` (PR #234). The coordinator started ∗33 under the authority Jack delegated, on the six conditions of Codex's review of ∗32; Jack has not approved it in Jack's own words. Codex's corrections to commit 7ddb14a are made (`ROUTES.md` §9): one class changed, and no statement or proof. No CC number was given.
Files in `handover/star33/`; start with `ROUTES.md`. ∗33 is complete: 4 definitions, 69 propositions, all proved, 66 as printed and 3 with a missing dot supplied. 7 EXACT, 7 EXACT-ANALOGUE, 6 RECONSTRUCTED, 48 PARTIAL, 1 UNRESOLVED (∗33·103, where nothing is printed and no note applies). Of the 7 EXACT, 6 inherit PARTIAL and ∗33·51 inherits UNRESOLVED, by all four readings; the EXACT-ANALOGUE and RECONSTRUCTED ones inherit PARTIAL. Most of the PARTIAL routes assert a property of classes of DʻR, ᗡʻR or CʻR with no identity cited; the widest reading of the notice of p. 257 would free 19 of them, and is not adopted. PM corrected ∗33·16 ·26 themselves; the emendations at ·125 ·25 ·263 are ours.
All follow from ∗12·1 and ∗12·11, and 64 from comprehension by order under conditions. 16 have instances that are not derivable without ∗12·11, and 3 more if ∗12·1 is given. `scripts/check_cc012.py` then covered 3953 declarations.

## ∗34, the relative product of two relations (30 Dec)

All provisional. Codex reviewed it on 30 December, on the records and Lean text, without the page images and without running Lean. When this was written it was a draft, PR #239, on `claude/project-thread-hbp7ca`, stacked on `claude/project-thread-vw47f9` (PR #237). The coordinator started ∗34 under the authority Jack delegated, on the six conditions of Codex's review of ∗33; Jack has not approved it in Jack's own words. Codex's corrections to commit 7ae853e are made (`ROUTES.md` §9): no class changed, and one proof, at ∗34·63. No CC number was given.
Files in `handover/star34/`; start with `ROUTES.md`. ∗34 is complete: 4 definitions, 53 propositions, all proved, 50 as printed, one with a letter emended and two with missing dots supplied. 15 EXACT, 2 EXACT-ANALOGUE, 4 RECONSTRUCTED, 32 PARTIAL. Of the 15 EXACT, 11 inherit PARTIAL and 4 inherit EXACT-ANALOGUE, by all four readings. Three routes are PARTIAL for an uncited exchange of quantifiers (∗34·27 ·28 ·55). The notice of p. 272 is in force from ∗34·3; the one ending of its kind, at ∗34·63, is a description and is refused (`P272-ENDINGS.csv`), and no class turns on it. PM corrected ∗34·6 themselves; the emendations at ·12 ·301 ·32 ·34 ·36 ·37 are ours.
All follow from ∗12·1 and ∗12·11, and all from comprehension by order under conditions: for R | S alone, that the middle term is of no higher order than the higher of the other two. ∗34·702 ·703 have instances that are not derivable without ∗12·11. `scripts/check_cc012.py` then covered 4102 declarations.

## ∗35, relations with limited domains and converse domains (30 Dec)

All provisional. Codex reviewed it on 30 December, on the records and Lean text, without the page images and without running Lean. When this was written it was a draft, PR #241, on `claude/project-thread-he0ylu`, stacked on `claude/project-thread-hbp7ca` (PR #239). The coordinator started ∗35 under the authority Jack delegated, on the six conditions of Codex's review of ∗34; Jack has not approved it in Jack's own words. Codex's corrections to commit c3a4752 are made (`ROUTES.md` §9): records, comments, and the parameters of two theorems about premisses, with no proposition, proof or class changed. No CC number was given.
Files in `handover/star35/`; start with `ROUTES.md`. ∗35 is complete: 8 definitions, 97 propositions, all proved, 96 as printed and ∗35·89 as PM corrected it in 1912. 20 EXACT, 13 EXACT-ANALOGUE, 58 PARTIAL, 6 UNRESOLVED. **The notice of p. 272 is used for the first time: 9 EXACT and 7 EXACT-ANALOGUE rest on it. Codex accepted each, and the coordinator adopted that provisionally; Jack has not in Jack's own words;** without it there would be 11 EXACT, 6 EXACT-ANALOGUE and 74 PARTIAL. PM print nothing at ∗35·101 ·102 ·103, which are UNRESOLVED by the rule of ∗33·103 and are cited throughout, so that 12 of the 20 EXACT inherit UNRESOLVED; quote both together. No route uses the notice of p. 257, and none is PARTIAL for an exchange.
All follow from ∗12·1 and ∗12·11, and all from comprehension by order under conditions; for 58 there is none on orders. The four relations α↿R, R↾β, α↿R↾β and α↑β exist whatever the orders. ∗35·76 has instances that are not derivable without ∗12·11. `scripts/check_cc012.py` then covered 4300 declarations.

## ∗36, relations with limited fields (30 Dec)

All provisional. Written on 30 December 2026 as PR #243, on `claude/project-thread-z134r9`, stacked on `claude/project-thread-he0ylu` (PR #241). The coordinator started ∗36 under the authority Jack delegated, on the six conditions of Codex's review of ∗35; Jack has not approved it in their own words. Codex reviewed commits 18ed741 and 09f0b5c, and its corrections are made (`ROUTES.md` §9): records and comments only, with no proposition, proof or class changed. No CC number was given.
Files in `handover/star36/`; start with `ROUTES.md`. ∗36 is complete: 1 definition, 23 propositions, all proved as printed. 12 EXACT, 11 PARTIAL. Of the 12 EXACT, 10 inherit UNRESOLVED from ∗35·101 ·102 ·103; quote both together. **The notice of p. 291, that ∗36·11 is not referred to again, is used for the first time,** at 12 routes, and Codex accepted each use. No class rests on it: the definition ∗36·01 is enough there (T2; the coordinator's provisional decision, on Codex's advice, not adopted by Jack). If neither were allowed there would be 3 EXACT and 20 PARTIAL. ∗36·11 itself stays PARTIAL, for an uncited ∗21·2. No route uses the notices of pp. 257 and 272, and none exchanges quantifiers.
All follow from ∗12·1 and ∗12·11, and all from comprehension by order on no condition on orders. ∗36·25 ·28 ·33 have instances that are not derivable without ∗12·11. With ∗36, `scripts/check_cc012.py` covers 4341 declarations. ∗37 has records of its own.

## ∗37, plural descriptive functions (30 Dec)

All provisional. Codex reviewed commit 4304d724 on 30 December, on the records, the statements and part of the Lean proofs, without the page images and without running Lean, and its corrections are made (`ROUTES.md` §9): one proof (∗37·111) now goes by the references that PM print, the rest is in the records, and no statement or class changed. Written on 30 December 2026 as PR #245, on `claude/project-thread-q0p0ge`, stacked on `claude/project-thread-z134r9` (PR #243). The coordinator started ∗37 under the authority Jack delegated; Jack has not approved it in their own words. No CC number was given.
Files in `handover/star37/`; start with `ROUTES.md`. ∗37 is complete: 6 definitions, 132 propositions, all proved as printed. 35 EXACT, 28 EXACT-ANALOGUE, 69 PARTIAL. Of the 35 EXACT, 24 inherit PARTIAL and 2 UNRESOLVED, and of the 28 EXACT-ANALOGUE 24 and 1; quote both together. **Ten classes rest on two readings that Codex accepts and the coordinator adopted provisionally; Jack has not in their own words:** ∗37·8 ·81 on the notice of p. 272, and ∗37·702 ·703 ·706 ·707 ·708 ·709 ·712 ·713 on the sentence of p. 308 that the hypothesis E!! "is always verified, in virtue of ∗32·12·121" (standard §4.9). Without both there would be 34 EXACT, 19 EXACT-ANALOGUE and 79 PARTIAL. No class rests on the notice of p. 257.
All follow from ∗12·1 and ∗12·11. 66 of them, listed in `ROUTES.md` §5, were proved from comprehension by order too, the terms being of one type and the letters concerned having predicative functions; for the other 66 that was not examined. With ∗37, `scripts/check_cc012.py` covers 4854 declarations. ∗38 is not begun.
