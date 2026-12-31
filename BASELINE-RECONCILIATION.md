# Baseline reconciliation · 22 December 2026

> **Dated record.** Kept as it was written. Since 31 December 2026 the work is on `main`, provisional and not independently verified. For the current state see the [README](README.md) and the [index of handovers](handover/README.md).

Prepared by Claude (AI-assisted) for Jack Richardson as Task 01. Provisional, pending independent review by Codex. Nothing was merged, closed, rebased or force-pushed. This document classifies existing work. It does not establish historical fidelity or declare any milestone complete.

## 1 · Starting point

| Object | Exact revision | Evidence |
| --- | --- | --- |
| `main` | `18a14c93ed0c2667229beca59f119d443aba0fb3` (merge of #13, 2026-12-20 04:02 UTC) | `git rev-parse origin/main`. Comparator [run 50578686073](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50578686073) passed at this commit; Principia `formalization_status` reports the same run and `current_verified: true`. |
| Section A review | written against `18a14c9` (20 Dec 2026) | Copy of `ClaudeBridge/Night/Section-A-Review.md` from the local folder. `main` has not moved since, so every line reference in the review still applies to `main`. |
| Review branch `verification/section-a-controls` | `30d22099fc6b72705d40143ee7b5428785edd3ab` | No pull request. Branch [run 50582567310](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50582567310) is cited by the review and by the Principia project page. |
| Stack tips (open draft PRs) | #69 `3aa5f1b73355a114c38faa61c011a2d1cabf616c` · #106 `51ac1cb56ad241f9f3bf943d54f0b1fe368bf565` · #107 `109d89a02b2af2e118d123ca340e6dae854f6e9e` · #84 `2d703b8069e40af6a99d8b3f9e793ea0e1ae817c` | GitHub API, read 2026-12-22 14:38 UTC. |
| Standalone open PRs | #10 `0c25cf4f…` · #16 `53c31a0…` · #43 `a53db6b…` · #81 `6410d4c…` · #82 `2a114b0…` · #83 `c7625b2…` | Full hashes in the appendix. |
| Principia editor files | Challenge.lean, Solution.lean, comparator.json and formalization.yaml last saved 2026-12-20 04:52 UTC; Calculus.lean 2026-12-18 05:45 UTC | Principia `list_files`. |

Note: `lean-toolchain` on `main` is `leanprover/lean4:v4.35.0`, not the release candidate (`v4.35.0-rc2`) named in older notes.

### Local reproduction on `main`

Run in this session's cloud container with Lean 4.35.0 (commit `eb6cafb7`) installed from the GitHub release archive and linked through elan.

| Command | Result |
| --- | --- |
| `lake build` | `Build completed successfully (5 jobs).` |
| `lake env lean Solution.lean` | 202 axiom lines: 197 report no axioms (the 191 targets, `instantiate`, and the definitions ∗3·01, ∗3·02, ∗4·01, ∗4·02 and ∗4·34); 5 semantic results (`bridge`, `sound`, `identityInterpretation`, `consistent`, `not_derives_var`) depend on `propext, Classical.choice, Quot.sound`. |
| prefix comparison from `verify.sh` | Challenge.lean and Solution.lean prefixes equal Calculus.lean. |
| `python3 scripts/check_ledger.py` | `Numbered theorem targets: 189/189; controls: 2`, `Compared definitions: 6`. |
| `python3 -m unittest discover -s Tests` | `Ran 16 tests … OK`. |
| `bash verify.sh` | First run stopped at `lake comparator` (no bubblewrap). After Jack approved installing bubblewrap 0.9.0, it exited 0: con-ron accepted 694 declarations, Nanoda and the Lean kernel accepted the solution, and both changed-conclusion controls were rejected. |

### Limits of this baseline

- No page image or scan was read for this report. Historical classifications repeat what pull requests claim, with their evidence links, and are not verified here.
- The local folder inventory is partial: the Mac search lists text, Markdown, PDF and Office files only. The 28 individual overnight reports, the recovery manifest and the launch script were not reachable.
- Each draft PR's CI ran on its own head. No CI run covers any combination of stacks. Section 6 adds local trial merges, which stop before the comparator for the reason above.
- Principia was read only (project page, tasks, research-note headings, file list, formalization status). Nothing was posted there.

## 2 · Inventory

| Kind | Count | Notes |
| --- | --- | --- |
| Merged PRs | 4 | #9 research infrastructure (18 Dec), #11 Bernays ∗1·5 proof, #12 its CI step, #13 Section A completion (∗3–∗5, 191 targets) merged 20 Dec. |
| Open PRs | 95 | 92 drafts. All 94 with CI show a successful Comparator run on their head. #43 has none (see §5). Authors: 94 by JackRichardson99, #43 by skishore23 from a fork. No reviews recorded on any PR. |
| Open issues | 8 | #1–#8 (roadmap). #7 (12 comments) and #8 (22 comments) carry most of the discussion. |
| Remote branches without a PR | 1 relevant | `verification/section-a-controls` (30d2209). Merged branches (`ci/bernays-check`, `research/bernays-1926-assoc`, `research-programme-infrastructure`) remain undeleted. |

The open PRs form four stacks and four standalone PRs. A stack is a chain in which each PR targets the previous PR's branch.

| Group | PRs | Based on | Files touched (whole stack) | Subject |
| --- | --- | --- | --- | --- |
| **S1 · M1-R printed routes** | 26: #14 → #19 → … → #66 → #69 | `d08019c` (18 Dec, 18 commits behind `main`) | Solution.lean, CHAPTER-3/4/5.md, scripts/lean_refs.py, Tests | Restore printed demonstrations in ∗3·24–∗5·75; #66 is a metadata scanner fix. |
| **S2 · Review corrections and ∗2–∗3 routes** | 12: #83 → #86 → … → #106 | `main` | Solution.lean, ledger/ledger-m1.csv, ledger-m1.md | #83 is the review's three Medium corrections and two Low clarifications; #86–#106 reconstruct ∗2·36–∗3·43. |
| **S3 · M2 research** | 51: #15 → … → #107 | `d08019c` | Research/M2 (5,810 added lines), one new CI step | Substitution, binding and quantifier experiments for issue #8. |
| **S4 · Verification hardening** | 2: #81 → #84 | `main` | verify.sh | Definition-body checks, ledger coverage, paired regressions. |
| Standalone | #10, #16, #43, #82 | various | see §3 | |

## 3 · Reconciliation matrix

Classifications: **Merged**, **Complete, unmerged** (the stated scope is done and CI-checked on its head), **Partial**, **Awaiting verification** (needs a check that has not been run), **Conflicting or overlapping**, **Superseded**.

| Work | Classification | Evidence |
| --- | --- | --- |
| 189 Section A theorem entries, 191 targets, 6 definitions | **Merged** | `main` 18a14c9, run 50578686073; local build and axiom audit above. |
| Bernays ∗1·5 research proof | **Merged** | #11, #12; CI step "Check the Bernays ∗1·5 research proof". |
| #10 ∗3·01–03 pilot | **Superseded**, except 4 lines | Trial merge into `main` changes only CHAPTER-3-PILOT.md (E-003 status updated to the second-edition reading and the p. 111 collation box ticked). All Lean, ledger and comparator content is already on `main` via #13. |
| #82 calculus digest | **Complete, unmerged** | CI 50712738335 at 2a114b0. Pins the bytes of Calculus.lean. A change detector, not a specification (see H2). |
| #81 definition equations and ∗2·33 mutation | **Complete, unmerged** | CI at 6410d4c. Its own run 50712590457 at a809780 showed the comparator **accepted** a right-grouped ∗2·33 body, so `main` has no definition-body protection today. |
| #84 coverage, roles, paired failures, six isolated mutations | **Complete, unmerged**; **conflicts semantically with S1** | CI at 2d703b8. On a local merge of #82, #81, #84 and S1's tip, `verify.sh` fails at the role check: `unclassified Counter({'middleFactors', 'exportEquiv', 'Principia.transp_shapes_ne', 'Principia.class_limits', 'Principia.scope_575', 'Principia.cross_554', 'Principia.cross_555', 'Principia.condition_571'})`. These are introduced by #23, #40, #45, #47, #50, #53 (two) and #61. |
| #83 review corrections (∗2·15, ∗3·3, ∗4·71; Low items) | **Complete, unmerged**; **conflicts textually with S1** | CI at c7625b2. Merging S1's tip after S2's tip conflicts in Solution.lean at the docstring before `PM_3_3`: #20 rewrote ∗3·3 ("Keep both printed identity steps") and #83 rewrote its account ("Apply Transp (∗2·15) directly…"). Needs a hand reconciliation that keeps the proof term and states both readings accurately. |
| S2 #86–#106 ∗2·36–∗3·43 routes | **Complete, unmerged**, **awaiting independent historical review** | CI green on every head (e.g. #96 run 50778360199, #106 run 50831829772). PR bodies request human reading of the cited pages. #88, #102 and #104 edit the ledger. |
| S1 #14–#69 ∗3·24–∗5·75 routes | **Complete, unmerged**, **awaiting independent historical review** | CI green on every head (e.g. #41 run 50636453434, #69 run 50687670756). Based 18 commits behind `main` but merges into `main` without textual conflict. |
| S1 #66 lean-refs scanner (local `let`/`have` names) | **Complete, unmerged**; **overlaps S2** | #106 hit the same scanner fault (the word "chain" in a comment) and edited the comment instead, deferring to #66. |
| S3 M2 stack | **Complete per PR, unmerged**; research, not M1 | CI green on every head (tip run 50831234717). Independent of Section A files except one new workflow step, which merges cleanly. |
| #16 merge record and ∗2·15/∗2·67 summaries | **Complete, unmerged**; will need refreshing | README and VOLUME-I-TRACKER only. It describes the state after #13; landing S1/S2 first would make parts of it stale. |
| #43 E-002 (∗2·52) source review | **Awaiting verification** | Fork PR by skishore23. Workflow run 50643962144 is `action_required`: CI waits for a maintainer to approve it. **Overlaps** #88 (S2), which also distinguishes the ∗2·52 readings and the inference at ∗2·521. |
| `verification/section-a-controls` (11 controls) | **Partial / conflicting** | No PR. Merges cleanly into `main`, but conflicts in verify.sh and Solution.lean with the S4 + S2 integration. It adds 11 declarations to Challenge.lean, the reference module, which #84's role list does not classify. Its `grouping33 := rfl` duplicates #81's definition equation for ∗2·33. |
| Calculus specification (H2) | **Partial, unpushed** | Local branch `audit/section-a-calculus-specification` at 6ff4b7b, by this session: passes on Calculus, Challenge and Solution and rejects six built mutations locally. Not yet in CI. |

## 4 · Section A review findings

| Finding | Status | Where | What remains |
| --- | --- | --- | --- |
| **H1** changed definitions | **Addressed in draft** | #81, #84 | Land both. The review's separate request to preserve the unexpanded forms of ∗3·1 and ∗3·11 is **outstanding**: no branch checks it. Challenge.lean's text is already tied to the ledger by `Tests/test_ledger_statements.py`; the Solution side depends on how strictly the comparator compares statements, which no test establishes. |
| **H2** meaning of the calculus | **Partly addressed** | #82 (digest) | A separately approved specification of Formula, imp, substF and the six constructors is **outstanding** on GitHub; drafted locally (§3). A reviewed change record for any altered primitive is **outstanding**. |
| Medium · ∗2·15 (04) | **Addressed in draft** | #83 c7625b2 | Comment-only change; land with S2. |
| Medium · ∗3·3 (10) | **Addressed in draft; conflicting** | #83 vs #20 (S1) | Reconcile the two accounts of ∗3·3. |
| Medium · ∗4·71 (16) | **Addressed in draft** | #83 2c8e961 | PR body asks for a human reading of p. 126. |
| M1 failures specific | **Addressed in draft** | #84 `check_pair` | Requires exactly one type-mismatch error, so a misspelled name fails. |
| M2 preserve scope | **Addressed in draft; conflicting** | #84 | Role list must absorb S1's eight declarations (and any controls adopted from 30d2209). |
| M3 reconcile branch work | **Outstanding** | 30d2209 | No PR; overlaps #81/#84 (see §3). Its swap, identity and composition controls are not represented in S4. |
| M4 printed routes | **Drafted, awaiting human review** | S1, S2 | E-001 is on `main` (E001_printed). ∗5·53–55 in #50/#53, ∗5·71 in #61, ∗5·74–75 in #65/#34, ∗4·87 scope documented on `main` (7caab62) and ∗4·87 cited in the #40 reconstructions; the grouping question itself has no dedicated PR. Independent page reading is open everywhere. |
| M5 binder test | **Addressed in draft (research)** | S3 #85, #87, #89 | Uses the M2 nearest-binder representation; review of S3 needed. |
| Low · conjunction comment (09) | **Addressed in draft** | #83 second commit | |
| Low · negDisjCongr comment (12) | **Addressed in draft** | #83 second commit | |
| Resolved items (axiom whitelist, controls, header, classical boundary, fact/detach, earlier versions) | **No action** | review table | Confirmed locally: the axiom audit separates the 5 classical results from the axiom-free targets. |

Not in the review but still open on GitHub: **E-008 (∗1·4)** is listed in CONTRIBUTING.md and in the Principia M1 task; no open PR addresses it.

## 5 · GitHub and Principia records compared

| Topic | GitHub | Principia | Difference |
| --- | --- | --- | --- |
| Verified revision | `main` 18a14c9, run 50578686073 | Same run, `current_verified: true` | None. |
| Formalization stage | CI passes | Preflight **blocker**: "Challenge.lean exceeds 1000 lines or 100 KiB"; stage link not set | Platform limit, not a verification failure. Challenge.lean is 70,523 bytes, so the line count is the likely trigger (not checked against the platform's rule). |
| Editor files | `main` sizes | Same byte sizes for Calculus (1,502), Challenge (70,523), Solution (82,941), comparator.json (5,116), formalization.yaml (44,755); Calculus.lean read and matches | Challenge and Solution were compared by size only. Principia also holds `main.tex` and `computations/`, which are not in the repository. |
| Review progress shown | S2 reaches ∗3·43 (#106); S1 reaches ∗5·44 (#69); S3 reaches #107 | Project page (updated 21 Dec 10:18 UTC) cites #96 (∗2 review to ∗2·86), #41 (∗5) and #97 (M2) | Principia page is behind GitHub. Research notes (saved 21 Dec 15:17 UTC) end with "Page 118 proof lines and simultaneous substitution under binders", matching #106/#107. |
| Extra checks | `verification/section-a-controls`, no PR | Page and M1 task cite its 11 controls and 202 targets | The branch Principia points readers to is not in the GitHub review queue. |
| Comparator and definitions | #81 shows the comparator accepted a changed ∗2·33 body | Research note "Section A · A changed definition accepted by the comparator" | Consistent. Not yet fixed on `main`. |
| Local CHAPTER-2.md | Repo version 29,211 bytes (7fbca07) | — | The local copy (28,906 bytes) has the size of the repo's earlier version at 13e7c0a; compared by size only. |
| Local AGENTS.md | Not in the repository | — | It asks for Principia publication at milestones. Jack's current instructions say not to publish; proposed updates go in CLAUDE-HANDOVER.md instead. |

## 6 · Trial merges (local, discarded)

| Sequence onto `main` | Textual result | Checks run | Result |
| --- | --- | --- | --- |
| #82, #81, #84, #83, #106 (S2 tip), #16, #43, #107 (S3 tip) | clean | `lake build`; `verify.sh` to the comparator; ledger script; unit tests | Build OK; coverage `189 ledger entries, 2 controls, 23 support declarations`; stopped at missing `bwrap`; metadata OK. |
| then #69 (S1 tip) | **conflict** in Solution.lean (∗3·3 docstring) | — | §3. |
| #82, #81, #84, #69, #16, #43 | clean | as above | **Fails** the #84 role check (eight unclassified declarations). |
| #10 | clean | `lake build` | Builds; only 4 documentation lines differ from `main`. |
| `verification/section-a-controls` onto the first sequence | **conflict** in verify.sh and Solution.lean | — | §3. |

## 7 · Recommended integration order

For Jack's decision; nothing here has been merged. Each step should land only after its CI run on the combined branch passes, including the comparator.

1. **#82** (digest). Small and independent. No queued PR edits Calculus.lean, so it constrains nothing else.
2. **#81 → #84**. Land the guards before the proof stacks, then require every later proof PR to classify new declarations. Before S1 lands, add one commit that classifies S1's eight declarations (or turns them into `example`s).
3. **Calculus specification** (new draft PR from this session) after #82, so the digest and the specification are reviewed together.
4. **S2 (#83 → #106)**. Based on current `main`, carries the review's corrections. Ledger edits in #88, #102, #104 should be checked by `scripts/check_ledger.py` after landing.
5. **S1 (#14 → #69)**. Resolve the ∗3·3 docstring conflict with #83 by hand and add the role-classification commit. #66 retires the comment workaround in #106.
6. **#43** after Jack approves its CI run; reconcile its E-002 note with #88.
7. **#16**, refreshed to describe the state after steps 1–6.
8. **S3 (M2)** at any point; it is independent of Section A files apart from one workflow step.
9. **`verification/section-a-controls`**: do not merge as is. Carry over any of its 11 controls not covered by #81/#84 in a new PR, so that Challenge.lean changes are reviewed on their own.
10. **#10**: close as superseded once its four CHAPTER-3-PILOT.md lines are carried over or declined.

## 8 · Adjusted assignments

Duplicates avoided: no new work on H1 definition bodies, M1, M2 coverage, the three Medium corrections, the Low clarifications, M5 or the printed-route stacks.

1. **H2 specification**: push `audit/section-a-calculus-specification` as a draft PR with a CI step.
2. **H1 residual**: syntactic statement check for ∗3·1 and ∗3·11 in both modules, with a negative twin.
3. **M2 role reconciliation**: a draft commit classifying S1's eight declarations against #84, offered for whichever lands second.
4. **M3**: written comparison of the 11 controls in 30d2209 with #81/#84, and a draft PR carrying over the uncovered ones without editing Challenge.lean where avoidable.
5. **Comparator semantics**: once bubblewrap is available, test whether the comparator rejects a Solution that states ∗3·1 in unfolded form.
6. **E-008 (∗1·4)** and the human page readings remain for people with scan access; listed, not attempted.

## Appendix · Open pull requests

| PR | Group | Base | Head | CI on head | Title |
| ---: | --- | --- | --- | --- | --- |
| #10 | — | `main` | `issue-4-logical-product-pilot` @ `0c25cf4` | success | M1: reconstruct ∗3·01–03 (logical-product pilot) |
| #14 | S1 | `main` | `review/section-a-print-order` @ `8f683d4` | success | M1-R · Restore printed proof steps in ∗3·24, ∗4·32, ∗5·31 and ∗5·75 |
| #15 | S3 | `main` | `research/m2-substitution-probes` @ `feb58de` | success | M2 · Test capture and type constraints before choosing an encoding |
| #16 | — | `main` | `docs/section-a-merged-audit` @ `53c31a0` | success | Record the Section A merge and correct the ∗2·15 and ∗2·67 proof summaries |
| #17 | S3 | `research/m2-substitution-probes` | `research/m2-named-context-checks` @ `028839d` | success | M2 · Validate named contexts before translating to indices |
| #18 | S3 | `research/m2-named-context-checks` | `research/m2-weakening-cutoff` @ `6f58b39` | success | M2 · Test weakening and substitution inside quantified replacements |
| #19 | S1 | `review/section-a-print-order` | `review/section-a-page-119` @ `871eae2` | success | M1-R · Restore Fact and both lines of ∗3·47 on p. 119 |
| #20 | S1 | `review/section-a-page-119` | `review/section-a-exportation` @ `cbc9601` | success | M1-R · Restore Exportation and the numbered lines of ∗3·44 |
| #21 | S1 | `review/section-a-exportation` | `review/section-a-4-72` @ `5bc9f54` | success | M1-R · Restore the five steps of ∗4·72 on p. 126 |
| #22 | S1 | `review/section-a-4-72` | `review/section-a-page-127` @ `9e2013a` | success | M1-R · Recover the linked demonstrations of ∗4·78 and ∗4·79 |
| #23 | S1 | `review/section-a-page-127` | `review/section-a-middle-factors` @ `26c9c66` | success | M1-R · Restore the middle exchange in ∗4·38 and ∗4·39 |
| #24 | S3 | `research/m2-weakening-cutoff` | `research/m2-named-composition` @ `539a5db` | success | M2 · Prove named composition after resolution and exhibit failure without freshness |
| #25 | S1 | `review/section-a-middle-factors` | `review/section-a-simp-473` @ `e4595ce` | success | M1-R · Resolve the Simp citation in ∗4·73 using pp. 103 and 127 |
| #26 | S1 | `review/section-a-simp-473` | `review/section-a-page-130` @ `f6af135` | success | M1-R · Restore ∗5·18 and reconcile three Comp citations on page 130 |
| #27 | S3 | `research/m2-named-composition` | `research/m2-composition-typing` @ `793a5b8` | success | M2 · Check typing throughout both substitution orders under shadowing |
| #28 | S1 | `review/section-a-page-130` | `review/section-a-5-17` @ `79ec3b7` | success | M1-R · Recover the two numbered lines of ∗5·17 before ∗5·18 |
| #29 | S3 | `research/m2-composition-typing` | `research/m2-composition-criterion` @ `6c737f7` | success | M2 · Characterize exactly when sequential substitution composes |
| #30 | S3 | `research/m2-composition-criterion` | `research/m2-resolved-criterion` @ `32c4516` | success | M2 · Transfer the exact composition criterion to names and test both exceptions |
| #31 | S3 | `research/m2-resolved-criterion` | `research/m2-repeated-target` @ `1c19962` | success | M2 · Resolve the coincident-target case for sequential substitution |
| #32 | S1 | `review/section-a-5-17` | `review/section-a-5-15` @ `30a141f` | success | M1-R · Restore both numbered lines and distribution in ∗5·15 |
| #33 | S1 | `review/section-a-5-15` | `review/section-a-5-16` @ `968591e` | success | M1-R · Restore the three numbered steps of ∗5·16 |
| #34 | S1 | `review/section-a-5-16` | `review/section-a-comp-575` @ `5347e7d` | success | M1-R · Reconcile Comp and the projections in ∗5·75 |
| #35 | S1 | `review/section-a-comp-575` | `review/section-a-5-36` @ `d14b52e` | success | M1-R · Derive ∗5·36 using Ass and ∗4·38 |
| #36 | S1 | `review/section-a-5-36` | `review/section-a-page-131` @ `e6fbbcd` | success | M1-R · Recover ∗4·74 in ∗5·7 and both lines of ∗5·71 |
| #37 | S3 | `research/m2-repeated-target` | `research/m2-typed-repeated-target` @ `3504756` | success | M2 · Verify unequal repeated-predicate paths in one typing context |
| #38 | S1 | `review/section-a-page-131` | `review/section-a-5-44-54` @ `e66af5e` | success | M1-R · Recover the citation routes for ∗5·44 and ∗5·54 |
| #39 | S3 | `research/m2-typed-repeated-target` | `research/m2-shadowed-scope` @ `1a591dd` | success | M2 · Prove scope bounds and the bound-predicate regression |
| #40 | S1 | `review/section-a-5-44-54` | `review/section-a-exportation-citations` @ `34632c1` | success | M1-R · Use ∗4·73 and ∗4·87 in three p. 130 demonstrations |
| #41 | S1 | `review/section-a-exportation-citations` | `review/section-a-transp-and-replacement` @ `b837d5c` | success | M1-R · Reconcile Transp in ∗5·14 and restore ∗4·36 in ∗5·23 |
| #42 | S3 | `research/m2-shadowed-scope` | `research/m2-resolution-typing` @ `ca684ac` | success | M2 · Prove lexical typing agrees with resolution in both directions |
| #43 | — | `main` | `codex/e002-source-review` @ `a53db6b` | none | Compare the two readings of ∗2·52 with a 1925 scan and the step at ∗2·521 |
| #44 | S3 | `research/m2-resolution-typing` | `research/m2-free-declarations` @ `b7ce783` | success | M2 · Reject duplicate free names before resolving binders |
| #45 | S1 | `review/section-a-transp-and-replacement` | `review/section-a-432-scope` @ `3241e65` | success | ∗4·32 · Test the literal ∗4·12 citation against line (1) |
| #46 | S3 | `research/m2-free-declarations` | `research/m2-free-permutation` @ `7b701cb` | success | M2 · Preserve named typing and substitution across free declaration permutations |
| #47 | S1 | `review/section-a-432-scope` | `review/section-a-478-479` @ `69535bb` | success | ∗4·78–79 · Check grouping and both limits of the class analogy |
| #48 | S3 | `research/m2-free-permutation` | `research/section-b-signature-transport` @ `492816a` | success | Section B · Preserve assertions under free signature extension with fixed hypotheses |
| #49 | S3 | `research/section-b-signature-transport` | `research/m2-914-significance` @ `7502b45` | success | M2 · Test ∗9·14 and the converse in the note on ∗10·121 |
| #50 | S1 | `review/section-a-478-479` | `review/section-a-553-575` @ `4e2d1f1` | success | ∗5·53 and ∗5·75 · Check both grouping conventions and isolate the first premise |
| #51 | S3 | `research/m2-914-significance` | `research/m2-significance-common-signature` @ `c47d064` | success | M2 · Distinguish one predicate from repeated notation across signatures |
| #52 | S3 | `research/m2-significance-common-signature` | `research/m2-915-instance-body` @ `30d3680` | success | M2 · Test ∗9·15 with and without a required occurrence |
| #53 | S1 | `review/section-a-553-575` | `review/section-a-554-transp` @ `a638efa` | success | ∗5·54–55 · Check the individual alternatives before comparing disjunctions |
| #54 | S3 | `research/m2-915-instance-body` | `research/m2-fresh-opening` @ `957fcd7` | success | M2 · Recover a body from opening at a fresh name and test a collision |
| #55 | S3 | `research/m2-fresh-opening` | `research/m2-915-witness` @ `f91b020` | success | M2 · Test why the ∗9·15 experiment supplies an argument |
| #56 | S3 | `research/m2-915-witness` | `research/m2-92-101-methods` @ `dc6a4c4` | success | M2 · Trace derived ∗9·2 separately from primitive ∗10·1 |
| #57 | S1 | `review/section-a-554-transp` | `review/section-a-562-563` @ `ae3d88b` | success | ∗5·62–63 · Use the full printed equivalence and retain both double negations |
| #58 | S3 | `research/m2-92-101-methods` | `research/m2-92-quantified-control` @ `3fa357a` | success | M2 · Test the ∗9·05 boundary with a quantified right disjunct |
| #59 | S3 | `research/m2-92-quantified-control` | `research/m2-921-scope` @ `036573d` | success | ∗9·21 · Separate the two ∗9·08 steps at lines (6) and (7) |
| #60 | S3 | `research/m2-921-scope` | `research/m2-921-selective` @ `742b202` | success | ∗9·21 · Distinguish selecting occurrences from closing every z |
| #61 | S1 | `review/section-a-562-563` | `review/section-a-571-condition` @ `f9c2a85` | success | ∗5·71 · Check the scope of Hp and the exact absorption condition |
| #62 | S3 | `research/m2-921-selective` | `research/m2-921-context` @ `27df639` | success | ∗9·21 · Connect all lines and verify typing through the two ∗9·08 folds |
| #63 | S3 | `research/m2-921-context` | `research/m2-922-dual` @ `62a7401` | success | ∗9·22 · Trace existential monotonicity and reject the ∗9·21 index order |
| #64 | S3 | `research/m2-922-dual` | `research/m2-923-924-identity` @ `5475851` | success | ∗9·23–24 · Specialize both monotonicity traces to one predicate |
| #65 | S1 | `review/section-a-571-condition` | `review/section-a-574-print-order` @ `91cb0de` | success | ∗5·74 · Follow the printed chain before reversing the result |
| #66 | S1 | `review/section-a-574-print-order` | `tests/lean-refs-local-bindings` @ `841ff23` | success | Audit · Distinguish local let/have names from derived rule dependencies |
| #67 | S3 | `research/m2-923-924-identity` | `research/m2-925-context` @ `961d45a` | success | ∗9·25 · Supply the compound ∗9·23 instance before folding ∗9·04 |
| #68 | S3 | `research/m2-925-context` | `research/m2-93-selective` @ `029ab6e` | success | ∗9·3 · Trace selective Taut through line (4) |
| #69 | S1 | `tests/lean-refs-local-bindings` | `review/section-a-544-projection` @ `3aa5f1b` | success | ∗5·44 · Recover both factors directly from ∗4·76 |
| #70 | S3 | `research/m2-93-selective` | `research/m2-93-universal-fold` @ `3de875c` | success | ∗9·3 · Separate the final universal fold from the ∗9·21 obligation |
| #71 | S3 | `research/m2-93-universal-fold` | `research/m2-931-mixed` @ `cb56baa` | success | ∗9·31 · Compare the first two lines under ∗9·06 and ∗9·07 |
| #72 | S3 | `research/m2-931-mixed` | `research/m2-911-instance` @ `7fef2cb` | success | ∗9·11 · Require both disjuncts to instantiate the same elementary body |
| #73 | S3 | `research/m2-911-instance` | `research/m2-931-folds` @ `c128f46` | success | ∗9·31 · Trace through (3) and check the two final existential folds |
| #74 | S3 | `research/m2-931-folds` | `research/m2-931-separated` @ `e31bdb9` | success | ∗9·31 · Prove the separated matrix equivalence and isolate the outer fold |
| #75 | S3 | `research/m2-931-separated` | `research/m2-932-933` @ `b00ca65` | success | ∗9·32–33 · Trace elementary Add under distinct quantifiers |
| #76 | S3 | `research/m2-932-933` | `research/m2-932-printed` @ `7eb1114` | success | ∗9·32 · Supply the ∗9·25 instance for the printed proof |
| #77 | S3 | `research/m2-932-printed` | `research/m2-934-935` @ `3a24126` | success | ∗9·34–35 · Trace Add with different antecedent and consequent matrices |
| #78 | S3 | `research/m2-934-935` | `research/m2-936-371` @ `009d98d` | success | ∗9·36–371 · Trace both directions of quantified permutation |
| #79 | S3 | `research/m2-936-371` | `research/m2-94-assoc` @ `900b5be` | success | ∗9·4–421 · Check all six placements of quantified Assoc |
| #80 | S3 | `research/m2-94-assoc` | `research/m2-95-sum` @ `b392d46` | success | ∗9·5 · Test the Sum citation against ∗2·38 and the 1910 transcriptions |
| #81 | S4 | `main` | `audit/section-a-definition-body-233` @ `6410d4c` | success | Section A · Check six definition equations and reject reassociation of ∗2·33 |
| #82 | — | `main` | `audit/section-a-basis-baseline` @ `2a114b0` | success | Section A · Detect coordinated changes to the shared calculus |
| #83 | S2 | `main` | `review/section-a-471-converse` @ `c7625b2` | success | Section A · Correct ∗2·15, ∗3·3 and the two directions of ∗4·71 |
| #84 | S4 | `audit/section-a-definition-body-233` | `audit/section-a-paired-regressions` @ `2d703b8` | success | Section A · Reconcile ledger targets and require four specific Lean failures |
| #85 | S3 | `research/m2-95-sum` | `research/m2-two-binder-capture` @ `b72f0b9` | success | M2 · Distinguish two well-typed captures of R y under nested binders |
| #86 | S2 | `review/section-a-471-converse` | `review/section-a-236-238-orders` @ `b30afc1` | success | ∗2·36–43 · Reconstruct both permutation orders and distinguish the two contractions |
| #87 | S3 | `research/m2-two-binder-capture` | `research/m2-capture-criterion` @ `56d2204` | success | M2 · Prove the two-capture criterion for arbitrary relations |
| #88 | S2 | `review/section-a-236-238-orders` | `review/section-a-245-252-syntax` @ `4659165` | success | ∗2·45–521 · Distinguish the readings and refute the short inference |
| #89 | S3 | `research/m2-capture-criterion` | `research/m2-evaluate-two-binders` @ `0cf8c06` | success | M2 · Evaluate the actual two-binder substitution and reject argument reversal |
| #90 | S3 | `research/m2-evaluate-two-binders` | `research/m2-semantic-substitution` @ `5858545` | success | M2 · Prove substitution commutes with evaluation through arbitrary binder depth |
| #91 | S2 | `review/section-a-245-252-syntax` | `review/section-a-253-265` @ `30c552f` | success | ∗2·53–65 · Restore the two lines of ∗2·6 and both orders of Perm at ∗2·64 |
| #92 | S3 | `research/m2-semantic-substitution` | `research/m2-evaluator-domain` @ `044778d` | success | M2 · Prove recursive evaluator safety and expose masked predicate quantification |
| #93 | S2 | `review/section-a-253-265` | `review/section-a-268-274` @ `ab49428` | success | ∗2·68–74 · Restore line (1) and compare Assoc with lifted Perm |
| #94 | S2 | `review/section-a-268-274` | `review/section-a-275-28` @ `fecc127` | success | ∗2·75–83 · Compare two exchanges and isolate the effect of ∗2·33 grouping |
| #95 | S3 | `research/m2-evaluator-domain` | `research/m2-named-reachability` @ `902b883` | success | M2 · Characterize named substitution safety under shadowing and empty domains |
| #96 | S2 | `review/section-a-275-28` | `review/section-a-285-286` @ `efb88a3` | success | ∗2·85–86 · Check the missing premise in the application of ∗2·83 |
| #97 | S3 | `research/m2-named-reachability` | `research/m2-replacement-types` @ `c9f94fc` | success | M2 · Classify unsafe replacements by type and lexical visibility |
| #98 | S2 | `review/section-a-285-286` | `review/e003-distinct-arguments` @ `9e34766` | success | ∗3·03 · Distinguish the self-citation from a repeated-argument transcription |
| #99 | S3 | `research/m2-replacement-types` | `research/m2-quantifier-diagnostic` @ `77b81a6` | success | M2 · Reject unsupported quantification before evaluating the body |
| #100 | S2 | `review/e003-distinct-arguments` | `review/section-a-322-327` @ `c1963d6` | success | ∗3·22 and ∗3·26 · Put the printed line numbers after the cited inferences |
| #101 | S3 | `research/m2-quantifier-diagnostic` | `research/m2-diagnostic-completeness` @ `22af284` | success | M2 · Prove completeness and uniqueness of the first quantifier diagnostic |
| #102 | S2 | `review/section-a-322-327` | `review/section-a-322-transposition` @ `5712cb3` | success | ∗3·22 · Reconcile the ledger’s ∗2·03 with the printed Transp step |
| #103 | S3 | `research/m2-diagnostic-completeness` | `research/m2-substitution-priority` @ `401e45e` | success | M2 · Determine when an unsupported replacement preempts the first diagnostic |
| #104 | S2 | `review/section-a-322-transposition` | `review/syll-333-334` @ `f4887bd` | success | ∗3·33–34 · Check both orders of Syll and the shared ∗2·05 ledger edge |
| #105 | S3 | `research/m2-substitution-priority` | `research/m2-predict-path` @ `03ad827` | success | M2 · Predict exact diagnostic paths without constructing the substituted term |
| #106 | S2 | `review/syll-333-334` | `review/section-a-337-lines` @ `51ac1cb` | success | ∗3·37–43 · Restore printed lines and check Transp and Syll expansions |
| #107 | S3 | `research/m2-predict-path` | `research/m2-simultaneous-diagnostics` @ `109d89a` | success | M2 · Verify simultaneous replacement and predict the first unsupported quantifier |
