# Review for Jack — ∗36 corrections and merge readiness

**My main finding is that the reviewed mathematics and historical classifications through ∗36 are suitable for provisional integration into `main`.** I found no reason to reopen a theorem or change a local or inherited class.

I would make three corrections before treating the reviewed branches as ready for the final merge.

1. Correct the remaining normalization error involving a complement and a relative product, or refuse that form until it is supported.
2. Correct the account of the sensitivity figures, the small historical error in the ∗36 handover, and the overstatement of what the graph checks establish.
3. Prepare the integrated tree with all its checks, source records and current-status documents reconciled, and verify that tree as a whole.

The distinction in the third point matters. The mathematics can be ready for integration while the resulting integrated repository has yet to be verified.

**I cannot extend this conclusion to all 200 open PRs.** Many contain work outside the reviews in this conversation.

This is my review for Jack. I understand that Jack has now authorized appropriate reviewed work to be submitted and merged on GitHub. This supersedes the earlier prohibition on merging for that work. It does not constitute Jack's personal adoption of every provisional historical judgment, or authorization to publish on the Principia platform.

## Sources and verification

| Reference | Commit | Material |
|---|---|---|
| S36 | `09f0b5c2` | PR 243, changes since `18ed741c` |
| G36 | `37bf453e` | PR 244, changes since `cd23930f` |
| Standard | `3e6080b6` | PR 222, changes since `ff0a033a`, excluding §4.9 |
| Package | `f5d346f5` | PR 227, changes since `bf186b61` |
| G25 | `a07f556c` | PR 220, comparison with the corrected sensitivity records |

I examined the diffs and the relevant resulting files. I ran thirteen selected graph regression tests, using an in-memory substitute for the temporary CSV directory where needed, and additional tests of my own. All thirteen selected regression tests passed. The additional tests found the limitations below.

I checked the fetched references and relevant ancestry relationships. I did not review the older PRs afresh, read ∗37 or Standard §4.9, run Lean or Lake, rebuild the entire graph from Lean, run the complete test suite, inspect GitHub's current checks, or perform an integration rehearsal. I did not revisit the public transcription or page images.

Nothing was changed, pushed, merged, commented on or published.

---

## 1. Findings of the ∗36 review

| Finding | Verdict | Result |
|---|---|---|
| ∗36·21, conversion mixed with other steps | **Resolved** | The before-and-after expressions now isolate the conversion. |
| ∗36·4, reversal and joining mixed with conversion | **Resolved** | Both branches have the equations in the appropriate form before conversion. |
| ∗36·25, rejected p. 272 ending | **Resolved** | ∗21·43 is identified as the gap and the transport as T3-07. |
| ∗36·33, missing `join22` and extensionality | **Resolved** | The register now names the helper and distinguishes the Lean execution from the historical gap. |
| Spurious Lean edge from ·33 to the later ·4 | **Resolved** | It has disappeared. I found no remaining forward Lean edge from ∗36 marked as a later number. |
| Nine classes said to depend on N25 | **Resolved** | Both the audit and graph now distinguish authorization from necessity. |
| Historical retention of ∗36·11 | **Resolved** | All fourteen records remain, and the expanded inheritance convention is preserved. |
| ∗36·11 and ∗24·101 | **Resolved** | Both remain PARTIAL. Standard §5.2 gives the correct reason. |
| T2 as conversion of an existing assertion | **Resolved** | Standard §5.2 states the rule and its limits accurately. |
| ∗35·25 and ·27, grouping of relative products | **Partly resolved** | The original examples pass, but a prefixed complement exposes a remaining error. |
| Capture of free variables in normalization | **Resolved for the reported defect** | Fresh internal letters and comparison of bound occurrences correct the previous counterexample. |
| Conditional normalized endings | **Partly resolved** | Ordinary conditional endings now work. Adapted lines can still evade comparison with the stated hypothesis. |
| Repetition and freshness of binders | **Resolved for the reported cases** | The regression tests pass. The general semantic limitations remain. |
| N25 page, witness, source and target | **Resolved for the specified cases** | The wrong page, absent witness, additional derivation and previously accepted ·201 are refused. |
| Exchange authority and occurrence | **Partly resolved** | The earlier examples are fixed. Some malformed authority records and losses of occurrence information remain possible. |
| Numbered and unnumbered omissions | **Resolved for the submitted material** | The correction remains in force. No further change was needed here. |
| `notice_routes` and alternative justification | **Resolved for N25** | The register correctly records twelve accepted uses and no class resting on them. |
| Model-following qualification | **Resolved as a reporting issue** | The qualification is now included in the quotation of the inherited figures. A separate adapted-dependency calculation remains future work. |
| Independent image comparison and CI | **Still outstanding in this review** | I have no new independent image evidence or current CI results. |

### A small error introduced in correcting

In S36, `handover/star36/ROUTES.md` §9, the row concerning ·21 and ·4 says that ∗35·34 is among the uncited steps.

**∗35·34 is cited at ∗36·21.** The missing earlier proposition is ∗35·21. The actual route register has this right.

The summary should be corrected. This does not change the classification.

I compared the old and new `ROUTE-CLASSES.csv` and `LOCAL-FIDELITY.csv` by field. The changed fields are thirteen reasons, twelve tacit-step entries and one Lean route. No mathematical statement, printed citation list, class or inherited source changed.

**Sources verified:** S36, `ROUTES.md` §§3, 4, 6 and 9, `T4-STEPS.csv`, `P272-ENDINGS.csv`, `LOCAL-FIDELITY.csv`, `ROUTE-CLASSES.csv`; G36, `edges.csv`, `notice-routes.csv`, `INHERITED-FIGURES.md`; Standard §§4.8(3) and 5.2; Package §6, rows 51–54.

---

## 2. The changed graph code

### 2.1. `canonical`, `operand` and `written_out`

**Verdict — the principal corrections work. There is one further substantive grouping defect and a weakness in checking adapted endings.**

I repeated the path from an in-memory evidence table through `readings`, serialization of the evidence and `permits`.

All nineteen submitted normalized p. 272 records still obtained the expected permissions. The sixteen classifications previously accepted are unaffected by my tests.

#### A. A correctly transcribed expression can still be normalized wrongly

Consider the following expression, where ∸ is the complement of a relation.

```text
∸S | R↾β
```

The program correctly gives the initial complement its narrow scope when reading `∸S | R` alone. Applying the bracket convention of ∗35·25 to the whole expression should therefore give

```text
(∸S | R)↾β
```

Instead, the present program gives the complement scope over the final restriction as well.

| Normalization tested | Result through `permits` |
|---|---|
| `ûv̂(u((∸S)\|R)v.v∈β)` | Refused |
| `∸(ûv̂(u(S\|R)v.v∈β))` | Accepted |

Writing `(∸S)` explicitly in the original expression makes the correct normalization pass.

The reason is in `operand`. Its detection of a terminal restriction sets `whole`, then the branch for an initial `∸` processes the complement before the terminal restriction has been separated.

These are genuinely different relations. For instance, when β is empty, restriction to β gives the empty relation, whereas the complement of that empty restriction gives the universal relation.

**Required correction:** separate the terminal restriction before processing an initial complement of the first factor, or conservatively refuse this combination. Add the two opposing tests above.

I found no submitted ending with this defect. It is a prospective mathematical error in the checker.

#### B. Fresh letters and `canonical`

The original capture example

```text
(ŵ(wRu))↑β
```

is now handled correctly. A legitimate expansion retaining the free parameter `u` passes, and the expansion that binds it accidentally fails. Renaming the newly bound letters also works.

The use of fresh internal characters for introduced binders is sound within the restricted input alphabet. The comparison respects the scopes of nested abstracts in the examples I tried.

The conservative refusal when a quantifier and an enclosing abstract bind the same letter is reasonable. Such a case can be renamed and reviewed explicitly.

I also tested the newly supported `P⥏α` expansion. It produced the direct three-conjunct abstract required by ∗36·01 and ∗35·03.

#### C. Adapted proofs and hypotheses

A correct conditional record with unchanged hypothesis now passes, and a changed hypothesis in an ordinary quoted proposition fails.

There remains an inconsistency when there is a separately supplied adapted line.

I constructed records containing both a stated proposition and a line introduced by `turned by us to this proposition`. The checker allowed the adapted line to have an explicitly different hypothesis, or to lose the hypothesis entirely, provided the normalized goal agreed with the adapted line.

I also obtained acceptance when the adapted line reversed the two argument letters on its second side, although the normalized evidence retained their original order.

The code recovers the stated hypothesis when the adapted line says `Hp`. Otherwise it compares the supplied line with the normalized goal without checking the separately stated proposition in the same manner. It also strips the argument letters from the adapted equivalence to recover the terms.

These are **inconsistent evidence records**. They do not demonstrate an error in one of the submitted analogous proofs.

The audit remains responsible for the mathematical legitimacy of an adaptation. Nevertheless, the mechanical check could require agreement of both hypotheses whenever both are available, and consistency of the displayed argument letters.

**Sources verified:** G36, `inherited.py:308–427`, particularly `canonical`, `operand` and `written_out`; `build_graph.py:readings`; `Tests/test_dependency_graph.py`, `test_the_writing_out_goes_all_the_way_from_the_table`; Package row 51.

### 2.2. `witness_291`

**Verdict — satisfactory for the twelve reviewed applications.**

The following tests used the evidence-table path.

| Record | Result |
|---|---|
| All fourteen actual records | N25 accepted |
| Source changed to ∗36·201 | Refused |
| Structured page changed to 272, original authority retained | Refused |
| Missing witness | Refused |
| Additional ∗36·13 in the derivation | Build path stopped |
| Arbitrary replacement of the before-and-after expressions | Accepted |
| Empty authority and scope with correct page and witness | Accepted |

The first five results correct the previously demonstrated defects.

The last two illustrate what remains outside the check. The program knows the reviewed route, the target, the page and the witness. It does not verify the actual conversion described by the row.

For a closed list of twelve manually reviewed routes, that is a defensible boundary. I would require nonempty authority and scope, and retain the requirement for renewed review if the before-and-after evidence changes.

The separate check that `dis36_01` exists as a theorem is appropriate. The definitional witness need not occur in the Lean proof term that already elaborates by conversion.

**Sources verified:** G36, `inherited.py:REVIEWED_291`, `witness_291`, `permits`; `build_graph.py:readings` and the evidence check in `build`; S36, `T4-STEPS.csv`.

### 2.3. `whole_proofs` and `sensitivity.py`

**Verdict — a worthwhile correction, with a qualification about what counts as a whole proof and a numerical reporting issue.**

`whole_proofs` follows declaration dependencies transitively and excludes a listed result when another listed result uses it. Passing these filtered candidates to `avoided` removes the previous mistake at ∗36·33.

I verified that a helper used through an intermediate declaration is excluded and that two independent candidate proofs are retained.

I compared all 3,178 sensitivity pairs in the preceding and corrected graph.

| Change from `cd23930f` to `37bf453e` | Pairs |
|---|---:|
| Verdict changes from some proof avoiding the dependency to every proof using it | **118** |
| Verdict remains affirmative, but the named proof changes | **178** |
| Other fields of the pairs changed | **0** |
| Total changed rows | **296** |

I also reproduced the present result that **75 of the 180 EXACT routes with a printed PARTIAL ancestor** have a recorded avoiding proof for each such ancestor taken separately.

#### Why the README gives 123

I can reproduce 123 as well.

Running the former candidate-selection rule on the **new** declaration and edge tables gives 123 different verdicts from the corrected rule.

The extra five arise because `join22` has now been added to ∗36·33. They concern its dependence on ∗33·1, ·11, ·13, ·131 and ·132.

Thus the two counts answer different questions.

- **118** verdicts actually changed between the two committed graphs.
- **123** would be wrong if the old algorithm were applied to the newly corrected declarations.

G36's README should give that qualification. As presently expressed, it suggests that the preceding published table contained 123 such wrong verdicts.

Package row 54 is correct. I reproduce the four affected pairs in G25.

| Route | PARTIAL dependency |
|---|---|
| ∗20·56 | ∗20·55 |
| ∗21·56 | ∗21·55 |
| ∗22·5 | ∗20·13 |
| ∗22·5 | ∗20·14 |

No inherited fidelity class changes.

#### Remaining limitation

Dependency maximality is a useful way of identifying the final theorem in a proof assembled from helpers. It cannot by itself establish that every surviving candidate proves the complete proposition.

In particular, if a route has two genuine complete proofs and one uses the other, `whole_proofs` retains only the dependent one. In a constructed example, the earlier complete proof avoided a dependency while the later one used it. Filtering the earlier proof would incorrectly remove the affirmative answer.

Conversely, an independently listed helper which the final theorem does not use survives the filter.

I found no newly submitted ∗36 result requiring reversal on this account. For a general solution, the audit should identify final theorem declarations explicitly, separately from component lemmas and alternative complete proofs.

I also verified that every affirmative witness named in the current sensitivity table belongs to its route's registered declarations and avoids its target through the recorded Lean edges. That is a check of the graph's representation. I did not re-extract the complete Lean dependency structure.

**Sources verified:** G36, `build_graph.py:reached`, `whole_proofs`, `build` around lines 1273–1284; `sensitivity.py:avoided`, `tables`; `declarations.csv`, `edges.csv`, `sensitivity-pairs.csv`, `README.md`, `SENSITIVITY.md`. Comparisons with `cd23930f` and G25 `a07f556c`.

### 2.4. `exchange`

**Verdict — the original counterexamples are fixed, and the submitted records are sound. The general validator remains incomplete.**

I confirmed that the actual ∗35·671 and ·672 records are accepted without creating fictitious uncited exchanges.

I also verified rejection of a non-permutation theorem, a model outside the route's printed references, a directed analogy on a route with no such direction, duplicate occurrence identifiers, and a numbered exchange gap with no corresponding row in an existing exchange table.

A gap and a directed use of the same permutation at two separate occurrences are now accepted correctly.

Two limitations remain.

**Correctly recorded occurrences.** A pair of otherwise identical exchange records, distinguished only by the occurrence identifier, produces two identical graph edges. The identifier is absent from the emitted edge. The final `set(edges)` operation collapses them to one. I reproduced two records becoming one distinct edge.

The audit retains the two occurrences, so this currently affects the precision of the graph representation. Include the occurrence in the edge information if the graph is intended to preserve each occurrence.

**Malformed or historically incorrect records.**

- A missing `EXCHANGES.csv` bypasses the check for missing gap rows, since the test sits inside the file-existence condition.
- A theorem in `PERMUTATIONS` can be accepted for a directed exchange of the wrong kind. In particular, an existential exchange could be marked as made by ∗11·2 instead of ∗11·23.
- On a hypothetical `as in` route citing more than one number, the code can treat any of those numbers as the model. It has no separate structured identification of which printed citation gives the direction.

These are reasons to qualify the claim in Package row 52 that the model must be the route's own and that each occurrence is checked. The improvement is real, but those statements are stronger than the implemented guarantees.

**Sources verified:** G36, `build_graph.py:606–661`, `exchange`, `readings`, the final generation of `edges.csv` around line 1669; `Tests/test_dependency_graph.py`; Package row 52.

### 2.5. `notice_routes`

**Verdict — correct for the present notices and records.**

I reproduced these counts.

| Page | Routes using notice | Classes resting on it |
|---|---:|---:|
| 257 | 13 | 0 |
| 272 | 17 | 16 |
| 291 | 12 | 0 |

I regenerated the twelve N25 rows from the audit and obtained the submitted rows, including the verdict and alternative T2 justification.

The explicit `OTHER_GROUND` entry is appropriate for this particular notice. All twelve reviewed applications have the same alternative ground.

It remains a judgment entered by the auditors. For a future notice whose alternative justification is available at only some routes, the key would have to include the route, and possibly the occurrence.

The limitation concerning different verdicts at two endings of one proposition is now adequately documented.

**Sources verified:** G36, `build_graph.py:notice_routes`, `inherited.py:OTHER_GROUND`, `REVIEWED_291`, `notice-routes.csv`, `INHERITED-FIGURES.md`; Standard §§4.8(3) and 5.2; Package row 53.

---

## 3. Merge readiness of the work reviewed in this conversation

### 3.1. Scope of my recommendation

**I support provisional integration of the reviewed work through ∗36. I would withhold an unconditional recommendation to merge the present trees unchanged.**

I checked the following fetched heads against the package and the relevant graph sources.

| Material | PRs and heads |
|---|---|
| Earlier text corrections | #184 `838ead7e`, #185 `932faa58` |
| CC-190 round | #220 `a07f556c`, #221 `712434ce`, #222 `3e6080b6`, #223 `5a579903`, #224 `ee3bb33c`, #225 `b52f9008`, #226 `c28a21d7`, #227 `f5d346f5` |
| ∗30 | #229 `429f64f9`, #230 `0de895bd` |
| ∗31 | #232 `29232542`, #233 `7875963a` |
| ∗32 | #234 `47b0ca86`, #235 `2292b9b8` |
| ∗33 | #237 `24b063e0`, #238 `fe313c65` |
| ∗34 | #239 `28a7c3d4`, #240 `92a10a13` |
| ∗35 | #241 `b6dc4371`, #242 `1d6de3a8` |
| ∗36 | #243 `09f0b5c2`, #244 `37bf453e` |

I confirmed by ancestry checks that:

- #243 contains the reviewed mathematical chain from #223 and #224 through #229, #232, #234, #237, #239 and #241.
- #244 contains the graph chain from #220 through #230, #233, #235, #238, #240 and #242.
- #226 contains #221 and #209.
- #227 contains #220.

These facts help distinguish cumulative branches from separate contributions. They do not establish that arbitrary combinations of their tips will compile together.

**The one current-head qualification is #222.** Both G36's `sources.json` and Package §3 pin `5e9483e9`. I verified that this is the reviewed standard before the additional ∗37 change. The present head `3e6080b6` contains the further matter reserved for the subsequent review.

I therefore cover #222 through its reviewed ∗36 provisions. I make no recommendation here on §4.9.

### 3.2. What should be corrected or established before final merge

| Priority | Requirement | Reason |
|---|---|---|
| **Blocking** | Correct or conservatively reject the complement/product normalization in §2.1 A. | A correctly transcribed expression can receive a mathematically different normalization and pass the automated check. |
| **Blocking** | Correct the affected reporting and current-status language. | The ∗36·21 citation, sensitivity baseline, and qualifications on the automated checks should be accurate when incorporated into `main`. |
| **Blocking** | Preserve the complete union of verification steps and registers during integration. | A conflict resolution can silently remove coverage while leaving the build green. |
| **Blocking** | Verify the actual integrated tree, including its graph and inventories, at the final integration commit. | The individual branch results do not establish the correctness of the resolved combination. |
| **Blocking for the whole proposed operation** | Complete the separate ∗37 review, including the additional standard provision. | That material expressly falls outside the present review. |

For the first item, a conservative rejection is entirely sufficient for provisional integration. There is no requirement to complete a general PM expression parser first.

For the second, the changes are small. I would not hold up the mathematical work for a new historical investigation.

### 3.3. Matters that can follow provisional integration

I do not consider the following outstanding matters sufficient reasons to keep the reviewed mathematical work out of `main`, provided they remain explicitly qualified.

- The UNRESOLVED and PARTIAL routes already identified in the registers.
- The more general analysis of adapted-model dependencies.
- A structured register of complete proofs for the sensitivity assessment.
- Stronger occurrence-level exchange and notice validation.
- The conservative treatment of complicated normalized expressions outside the present evidence.
- Independent image comparisons still outstanding.
- The unresolved historical questions and unread literature preserved in Package §7.
- The unestablished derivability and necessity results expressly listed in each handover.
- Jack's possible later adoption or revision of the coordinator's provisional historical decisions.

The last point deserves emphasis. Authorization to merge reviewed provisional research does not make each historical reconstruction an established fact or each coordinator decision a ruling personally delivered by Jack.

### 3.4. What will become false or misleading on merge

A dated handover is historical evidence. I would preserve its dated account and add a clear current-status statement where needed. A global replacement of every occurrence of “draft” or “not merged” would damage that record.

| File or group | What needs attention |
|---|---|
| `CLAUDE-HANDOVER.md`, especially the opening instructions and recent section summaries | The December 22 prohibition on merging is now superseded for reviewed work by Jack's later instruction. The document needs to identify which instruction currently governs. |
| `CLAUDE-TASK-REGISTER.csv` | The current statuses and next-action fields should cease calling merged work draft-only or awaiting a review that has been completed. |
| Package `handover/cc-190/CC-190-REVIEW-PACKAGE.md`, opening and §§3, 6, 7, 9 | “Every pull request below is an open draft”, “main was not touched” and similar present-state claims need an explicit checkpoint date or a superseding integration note. |
| Package §9 | “No branch holds everything” describes the pre-integration situation. The five shared-list instructions should remain as integration history. |
| `handover/star30/` through `handover/star36/` | Branch names, draft status, statements about what follows in another PR, and outstanding review statements need dating or current-status clarification. |
| Graph `README.md`, `GRAPH.md`, `INHERITED-FIGURES.md`, `SENSITIVITY.md` | “Pending review by Codex” and blanket statements about no independent verification need qualification. The reviewed graph checkpoint and its limits should be identifiable. |
| `STATUS.md`, `ROADMAP.md` and living status pages entering through other branches | Reconcile them with the actual integrated scope and distinguish the current state from earlier rounds. I have not reviewed the separate status-page PRs here. |
| `Research/M3` introductory comments | Statements that a particular submission is pending Codex review will be stale. Mathematical qualifications such as “experimental” should remain. |

There is also a distinction between the two graph snapshots.

- The historical CC-190 package reports **193 EXACT**, with **114** inheriting PARTIAL by printed citations and **137** with omissions.
- The graph through ∗36 reports **287 EXACT**, with **161** and **187** respectively.

Both are legitimate results at their stated checkpoints. The integrated graph must be the corrected cumulative one. An older package quotation must not be mistaken for the current repository-wide figure. The four sensitivity errors corrected since #220 should remain identifiable in the decision history.

The standard, package and graph commit pins should be preserved as historical reproduction records. If current verification is also offered against the merged tree, it should be clearly distinguished from reproduction of those pinned branches.

### 3.5. Integration verification

Package §9 already identifies the five shared lists liable to conflict:

- `.github/workflows/comparator.yml`
- `scripts/check_cc012.py`
- `scripts/check_handover_names.py`
- `CLAUDE-HANDOVER.md`
- `CLAUDE-TASK-REGISTER.csv`

Keep every applicable check, declaration and task entry. Preserve the `NearCa` resolution in #226.

The integration rehearsal should establish at least the following.

1. The reviewed heads or their deliberately reconciled equivalents are all present.
2. All Lean modules compile together, and the axiom and declaration checks pass on the resolved combination.
3. No theorem was silently weakened, lost or replaced to resolve a conflict.
4. The historical class and derivability registers, hashes and inventories agree with the retained files.
5. Graph assembly, reproduction and graph tests pass against the intended source commits. The integrated work also has a check that exercises the actual combined tree.
6. The CI workflow retains all distinct checks, including checks originally contributed on separate branches.
7. Historical source commits remain obtainable for the pinned reproduction procedures, particularly if branches are deleted or the integration uses squash commits.
8. The final integration commit itself passes the required CI jobs.

I checked the relevant changed handover hashes and the fetched package heads. The Package `CI-EVIDENCE.csv` contains 37 successful recorded jobs. Its #222 jobs belong to `5e9483e9`, and the package does not provide current #243 and #244 integration evidence.

**I have not established that these integrated-tree checks pass.** That is the principal operational condition outstanding before final merge.

**Sources:** Package at `f5d346f5`, §§3, 6, 7, 9, `CI-EVIDENCE.csv`, `scripts/round_inventory.py`; G36 at `37bf453e`, `sources.json`, `README.md`, `GRAPH.md`, `INHERITED-FIGURES.md`, `SENSITIVITY.md`; S36 at `09f0b5c2`, `CLAUDE-HANDOVER.md`, `CLAUDE-TASK-REGISTER.csv`, `handover/star36/`; Standard at `3e6080b6`, excluding §4.9. Fetched `refs/remotes/pr/*` ancestry and head comparisons.

---

## 4. The 200 open pull requests

### What this review establishes

I can give a substantive recommendation on the work identified in §3, drawing on the earlier reviews in this conversation and the correction checks above.

I can also say that several of the older contributions are represented in the later mathematical and graph checkpoints, and that some were deliberately combined, superseded, corrected or retained as alternatives.

This supplies useful evidence for integration planning. It does not amount to a review of each originating PR.

### What it does not establish

I cannot certify that:

- the 200 PRs are independently suitable to merge;
- every current head is identical to the head previously examined by somebody;
- every older experimental calculus belongs in the supported development;
- the resolutions in the previous integration rehearsals are all present in the open heads;
- all documentation, ledger corrections, generated files and competing formalizations are mutually consistent;
- every PR is still open, current and required.

The fetched PR namespace includes historical references as well. I did not use its existence as evidence that a corresponding GitHub PR is open.

### Known exclusions and supersessions

The existing handovers identify several decisions that the integrating session should respect.

| Item | Treatment |
|---|---|
| **#132** | Keep the superseded implementation out. The project records its closure and preservation of its branch. Do not reintroduce it through an ancestor or old rehearsal. |
| **#112** | Its contributions were preserved in #159 and it was closed. Do not independently restore its superseded implementation. |
| **#145's duplicate supported calculus** | Keep #144's `SupS` as the canonical supported calculus. Preserve the intended recovered results and historical material from #145. Do not reinstall its duplicate calculus in the integrated development. |
| **#160's bridge** | The later rehearsal records removal of the bridge after the retirement of the duplicate calculus. Avoid restoring an obsolete bridge solely because it is present in an earlier branch. |
| **#147's safeguards** | The handover records their transfer to #168. Preserve the safeguards and verify the transfer before deciding whether any separate contribution remains. |
| **#171 and #172** | The integration register records their earlier integration. Check containment and retain those results without duplicating the changes. |
| **Replaced Section A proofs** | Preserve the designated named alternatives and regression checks. Avoid letting an older route displace the reconciled principal result. |

These are recorded project decisions which I have read in the existing handovers. **I have not independently audited the old PR contents in this turn.** In particular, the observations about #145, #147 and #160 concern specific implementations and their intended successors. They are not blanket recommendations to discard all files contributed by those PRs.

I know of no further specific originating PR that I can responsibly designate for exclusion on the evidence of the reviews in this conversation.

**Sources:** S36 `CLAUDE-HANDOVER.md`, especially CL-109, CL-112–115, CL-126, CL-131–134; Package `f5d346f5`, `handover/integration/SUPERSEDED-IMPLEMENTATIONS.md`, `handover/cl-175/INTEGRATION-REGISTER.csv`. These are historical records of earlier work.

### What should be checked before merging the older work

I recommend that the integration session maintain a disposition for every open PR, recording its exact head and base, and one of the following outcomes.

| Disposition | Evidence needed |
|---|---|
| Merge as reviewed | Review applies to the current head, and integrated verification passes. |
| Already included | Ancestry or a checked equivalence demonstrates preservation of the contribution. |
| Integrate selected changes | Identify the retained material, the superseded part and the reason for the resolution. |
| Superseded | Verify that the replacement preserves the required work and tests. |
| Hold for review | Identify the outstanding mathematical, historical, verification or documentation question. |

The earlier records give a concrete reason for doing this carefully. CL-115 says that an integration rehearsal silently dropped #119's alpha-equivalence check and #120's ledger regeneration. Restoring the checks exposed stale ledgers. CL-134 records eight unregistered soundness theorems discovered when two later branches met.

A passing build that omits a previously applicable check is therefore a known project risk.

I would also insist that the integration distinguish supported calculi from experimental ones, preserve original negative results and counterexamples, and retain the distinction between printed evidence, reconstruction, and modern proofs. Those distinctions have been central to the work reviewed here.

---

## Overall judgment

**The reviewed mathematics through ∗36 is ready for provisional integration, subject to the corrections and integrated verification above.** I found no outstanding mathematical or historical classification fault requiring another general review of CC-190 or ∗30–∗36.

The graph is substantially improved. Its remaining normalization error should be corrected before final merge. The other validation limitations can be carried as explicitly documented follow-up work where they do not affect a submitted decision.

I recommend proceeding with the integration rehearsal and the separate ∗37 review. Once those are complete, the actual resolved tree should be the object of the final merge decision.

Jack has authorized appropriate reviewed work to be merged on GitHub. **This review supplies no blanket clearance for the unreviewed older PRs, and no authorization for publication on the Principia platform.**
