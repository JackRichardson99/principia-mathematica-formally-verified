# Integration plan for the complete development (CL-109)

Status: a proposal for independent review by Codex and Jack. AI-drafted.
**Nothing is merged into main.** The 23 December decision keeps #148 and #149
(and so everything stacked on them) as drafts.

`PR-INTEGRATION-TABLE.csv` lists all 144 open pull requests with head, base,
group, segment and dry-run result.

## 1. Shape of the work

- **The research chain** is linear: 74 pull requests, from #15 (based on main)
  to #156. Each is based on the one below it, so a chain head contains every
  commit beneath it.
- **Off-chain:** 70 pull requests. They are mainly the Section A review
  stacks, the audit branches based on main, and research branches that fork
  from the chain (#126, #127, #129, #130, #132, #134, #137, #139, #145 and
  others).

## 2. The dry run

Branch `integration/cl-109-dry-run`, starting at main `18a14c9`, pushed so
that CI runs on it. It is disposable and must not be merged.

| Step | Result |
|---|---|
| Merge the chain head (#156) | no conflict with main |
| Merge the 70 off-chain PRs in number order | 39 clean; 16 conflicted only in the workflow; 13 conflicted in `Solution.lean` and were aborted; #119 conflicted in `README.md` and was aborted; #43 not touched |
| Compile all 46 `Research/M2` modules in import order | **3 fail with #132 merged** (below); all pass with #132 reverted, apart from a deprecation warning in `Binding.lean` |
| `lake build` (default targets) | passes |
| Workflow | textual merges corrupted it (below); rebuilt step by step, 57 steps |
| Semantic regression check | needed one registry entry for #145 (below) |
| Full CI on the dry run | see section 9 |

Commits: dry run head `8fd211c`; chain head `49fb37b` (#156, after the
registry fix).

## 3. Required merge order

1. **Decisions that block everything else** (section 8).
2. **Segment A, baseline M2**: the chain up to #131. Then the off-chain
   baseline additions that build on it: #116, #117, #120, #121, #126, #127,
   #128, #129, #130, #133 and #134. Then #119, after its `README.md` conflict
   is resolved.
3. **Segment B, restricted and extended (experimental)**: #135–#147 on the
   chain, then #137, #139 and #145 (after section 5).
4. **Segment C, generalized ∗9·11 (experimental)**: #148–#156. **Not for main**
   under the 23 December decision; kept as drafts pending Codex's audit.

A segment can be merged by merging its top pull request's head, since lower
pull requests are contained in it. GitHub would then mark the lower pull
requests as merged.

## 4. Superseded branches

- **#132** (∗9·31 relative to one extended ∗9·03 case) adds a constructor,
  `AtStep.univExist`, to the **baseline** `AtStep`. Merged, it breaks
  `Obstruction921.lean` (#135), `IntegratedSoundness.lean` (#144) and
  `TypedSemantics.lean` (#151), whose case analyses are then incomplete. It also
  changes the historical baseline. Its result is superseded by the extended
  cases of #136 (`XAtStep.ext03`–`ext06`) and by contraction in #140 and #148.
  **Recommendation:** do not merge #132 as it stands. Either close it as
  superseded or move its constructor into `XAtStep`.
- **#111** fails CI on purpose, because #81 and #50 disagree about ∗2·33.
  **Correction (CL-111, 23 Dec):** #123, stacked on #111, already resolves
  this. It moves the ∗5·53 grouping example to a test file, and its CI is
  green. This plan wrongly listed the conflict as outstanding.

## 5. Conflicting declarations and duplicate implementations

- **Conflicting:** `AtStep.univExist` (#132), above.
- **Duplicate names:** none. A scan of all 48 `Research/M2` modules finds no
  (namespace, name) pair declared in two files.
- **Duplicate implementations:**
  - #145 defines its own `Recover137.TraceS` and `Recover137.soundS`. They run
    parallel to `SupS.TraceS` and `SupS.soundS` of #144. #145 predates the
    non-vacuity registry, so its `soundS` has no entry and the regression
    check fails without one. In the dry run only, an entry was added that
    cites `uu_instance_not_derivableS`. **Decision needed:** port #145 onto
    `SupS`, or keep both and register `Recover137.soundS`.
  - Two typed interpretations coexist by design: `RouteA` (#149, feasibility)
    and `Typed` (#151, complete). Both are kept, in separate namespaces.

## 6. Semantic dependencies and historical qualifications

| Result class | Depends on | Qualification |
|---|---|---|
| Section A (`Solution.lean`) | the five primitives | historical |
| ∗9 routes in `Trace` | the baseline calculus | historical; 26 entries only at fixed variables (CL-106) |
| `TraceS`, `XTraceS`, `GTraceS` soundness | `evalF` | restricted calculi only; `Trace` is unsound for `evalF` |
| `XTrace` results | `ext03`–`ext06` | experimental scope extension |
| `GTrace` results | `g911` | historically motivated reconstruction convention (CL-101) |
| `tsound`, `txsound`, `tgsound` | the typed interpretation | not the authors' interpretation |
| Contraction classification | `DerivesC` | relative to ∗1·3–∗1·6 and ∗1·11 |

## 7. Verification requirements and regression controls

- **Regenerate the workflow; do not merge it textually.** In the dry run,
  three-way merges that git reported as clean attached step names to other
  steps' `run` blocks, and GitHub refused the file. The rebuild takes the
  chain head's file and adds each merged branch's own steps intact.
  Off-chain edits to a step that already exists on the chain (rather than new
  steps) are not carried over this way. Check those by hand.
- **Run the global checks before pushing**, not only a module's own step:
  `python3 scripts/semantic_regression.py --self-test`, and the ledger tests.
  This programme's own #154–#156 failed CI on the registry check until
  `40e9635` added the five missing entries.
- Every comparator step pins its exact `#print axioms` lines and fails on any
  error, `sorry` or warning.
- `RegressionGuards.lean` keeps `trace_unsound` and the restricted soundness
  theorems under test.
- `Binding.lean` carries an `if_pos` deprecation warning from #90. CI does not
  grep that compile's output, but any new step that does will fail. Replace
  `if_pos` with `ite_eq_left`.

## 8. Approval decisions still open

1. Codex's independent audit of every pull request, #148 and #149 included.
2. Reconciling the two Section A review stacks. #57–#69 and #83–#106 (with
   #125) edit the same parts of `Solution.lean`, and 13 of them conflict.
3. ~~The ∗2·33 disagreement between #81 and #50 (#111).~~ Resolved by #123 (see section 4); CL-114 reproduces it.
4. The disposition of #132.
5. The disposition of #145's duplicate supported calculus.
6. Whether segment B should reach main at all, and in what form.
7. #43 is an external contributor's pull request. It was not touched and needs
   its own authorization.

## 9. Dry-run CI

Recorded in `CL-109-DRY-RUN-CI.md`.
