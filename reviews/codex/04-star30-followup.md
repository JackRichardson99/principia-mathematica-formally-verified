# Review for Jack — PRs 230 and 227

**Overall verdict: PR 230 correctly incorporates the submitted ∗30 registers. PR 227's additional commit changes only the record of CI results.**

I found one limitation in the automated citation comparison and identified the consequences of the proposed reclassification.

## 1. PR 230 — graph integration

**Verdict: sound, with a qualification about the automated cross-check.**

I compared `beb67c17` against its base `1e34e7fb` and the ∗30 registers at `fc10eb3a`.

### Import and attribution

| Item | Independently verified result |
|---|---:|
| New nodes | 33 |
| New classified propositions | 31 |
| New declaration associations | 38 |
| New edges | 1,634 |
| Printed citation edges | 72 |
| T3 register rows | 14 |
| Named T3 transformations | 16 |
| Distinct T3 dependency combinations | 22 |
| T3 dependency occurrences | 26 |
| Discrepancies in imported T3 combinations or multiplicities | 0 |

The 72 printed citation edges comprise 57 demonstration citations, four definition citations and 11 prose citations. The additional empty inventory row for ∗30·01 correctly produces no edge.

The numbered demonstration and definition citations agree with PR 229 at every proposition. The graph also preserves the named references Comm, Imp and Ass.

All 26 T3 dependency occurrences are attributed to PM, as in the supplied register. The difference between 22 combinations and 26 occurrences is correctly preserved.

The 31 reading edges consist of those 26 occurrences and five numbered uncited dependencies.

**Qualification.** `build_graph.py`, function `cross_check`, still ends its list of hand-maintained citation sources at the ∗22 inventory. It does not automatically perform the ∗30 comparison described in the README. I performed that comparison independently and it passed. I recommend adding a check for the ∗30 numbered citations, keeping prose and named references separate.

### Classes and inheritance

All 31 local classes agree with PR 229. The inherited classes and deciding sources agree with my previous independent calculation under all four audit readings, and with the combined calculation.

| Inherited class | All ∗30 routes |
|---|---:|
| PARTIAL | 19 |
| RECONSTRUCTED | 1 |
| EXACT | 10 |
| None | 1 |

The graph correctly distinguishes the totals through ∗25 from those including ∗30.

| Range | Local EXACT | Inherit PARTIAL, printed | Inherit PARTIAL, expanded |
|---|---:|---:|---:|
| Through ∗25 | 193 | 114 | 137 |
| Including ∗30 | 220 | 129 | 152 |

### Did earlier figures change?

**No earlier route's local or inherited classification changed.** I compared the complete old and new rows of `fidelity.csv`, `inheritance-readings.csv` and `impact-routes.csv`. The new versions add 31 rows without altering the earlier ones.

The impact figures for eight earlier PARTIAL propositions properly increase because ∗30 introduces new dependants.

| Earlier proposition | Additional EXACT dependants | Additional dependants of any class |
|---|---:|---:|
| ∗14·32 | 1 | 1 |
| ∗14·111 | 2 | 2 |
| ∗14·142 | 1 | 2 |
| ∗14·202 | 12 | 16 |
| ∗14·241 | 2 | 3 |
| ∗20·14 | 3 | 4 |
| ∗21·13 | 3 | 4 |
| ∗21·14 | 3 | 4 |

The increases in EXACT dependants are identical under the printed and combined readings. They overlap, so their sum is not the number of additional routes inheriting PARTIAL.

I also reproduced the four sensitivity CSVs and `SENSITIVITY.md` in memory from the graph inputs. They agree with the committed outputs.

### Code changes

| File | Verdict |
|---|---|
| `build_graph.py` | Sound addition of the section, inventory, definitions and audit source. Extend the citation cross-check as described above. |
| `impact.py` | Sound. The change updates the coverage description. |
| `inherited.py` | Sound. Preserves the previous range's figures separately. |
| `printed_citations.py` | Sound section extension. The resulting ∗30 citation index agrees with the submitted records. |

**Sources:** `beb67c17`, `Research/Dependencies/graph/`, particularly the four Python files, `sources.json`, `printed-citations.csv`, `audit-steps.csv`, `edges.csv`, `fidelity.csv`, `inheritance-readings.csv`, the impact and sensitivity tables and generated reports. Compared with `1e34e7fb` and `fc10eb3a`, `handover/star30/{STATEMENT-FIDELITY,ROUTE-CLASSES,TACIT-STEPS,INHERITED-FIDELITY}.csv`.

## 2. Consequences of making ∗30·22 and ∗30·37 PARTIAL

**Verdict: the local totals and exposure figures change. No inherited class or deciding source changes.**

The following assumes that the two local classes change while the printed citations remain as recorded.

| Figure including ∗30 | Current | Revised |
|---|---:|---:|
| Classified routes | 465 | 465 |
| EXACT | 220 | **218** |
| PARTIAL | 95 | **97** |
| EXACT compared on lines | 87 | **86** |
| EXACT compared on references | 133 | **132** |
| EXACT inheriting PARTIAL, printed | 129 | **129** |
| EXACT inheriting PARTIAL, expanded | 152 | **152** |
| EXACT inheriting nothing PARTIAL, printed | 91 | **89** |
| EXACT inheriting nothing PARTIAL, expanded | 68 | **66** |
| PARTIAL routes behind no other classed route | 44 | **46** |

The revised headline figures are therefore **129 of 218 and 152 of 218**. The historical figures through ∗25 remain 114 and 137 of 193.

The two changed routes inherit EXACT themselves. Neither stands behind another numbered route.

### Sensitivity

I changed the two local classes in memory and reran the sensitivity calculation.

| Exposure | Current | Revised |
|---|---:|---:|
| ∗14·1 | 25 | 23 |
| ∗14·11 | 15 | 13 |
| ∗14·28 | 2 | 0 |

These changes apply to both readings. The ∗14·28 row disappears from `sensitivity-exposure.csv` because its exposure becomes zero.

The sensitivity pairs, jointly necessary sets and critical-citation tables remain identical in this simulation.

### Files affected in PR 230

Under `Research/Dependencies/graph/`:

| Files | Change |
|---|---|
| `nodes.csv`, `fidelity.csv`, `inheritance-readings.csv`, `impact-routes.csv` | Local classes of the two routes |
| `impact-partial.csv` | Two additional PARTIAL entries with zero downstream impact, and any resulting rank changes |
| `sensitivity-exposure.csv` | The three exposure changes above |
| `GRAPH.md`, `INHERITED-FIGURES.md`, `IMPACT.md`, `SENSITIVITY.md` | Revised totals and dependent figures |
| `README.md` | Update the explicit 220 EXACT figure |
| `sources.json` | Pin the corrected PR 229 commit when available |

An additional distinction matters here. If the corrected audit also adds numbered uncited dependencies or T3 records for `two_28`, regenerate `edges.csv` and, where applicable, `audit-steps.csv` and the corresponding narrative counts. Those changes depend on how the historical correction is recorded.

There is no reason to change `printed-citations.csv` merely because a local class changes.

**Sources:** `beb67c17`, the graph files listed above, especially `sensitivity.py`, `impact.py`, `inherited.py` and `build_graph.py`. The sensitivity results are from my in-memory simulation. The remaining file consequences follow from inspection of the generators and the previously verified absence of downstream citations to the two routes.

## 3. PR 227 — additional commit

**Verdict: yes, the diff changes only the record of GitHub's results.**

I compared `52f7a181` with `707f9a1e`. Exactly two files changed.

| File | Change |
|---|---|
| `handover/cc-190/CC-190-REVIEW-PACKAGE.md` | Replaces the earlier account of outstanding jobs with the report that all 37 succeeded. |
| `handover/cc-190/CI-EVIDENCE.csv` | Ten jobs move from `in_progress` to `success`, with completion timestamps supplied. |

I compared all 37 CSV rows field by field. Twenty-seven are unchanged. In the remaining ten, only `result` and `completed_at` differ.

No mathematical, historical, procedural or classification change appears in this diff.

## Verification boundary

I examined the two new commit diffs, compared the relevant committed tables, checked the ∗30 import against PR 229, and ran the sensitivity calculations in memory.

I did not reopen PM, repeat the Lean review, run Lean or Lake, regenerate the full dependency graph, run the complete test suite, or independently consult GitHub to confirm the reported CI results.

No files were changed and nothing was pushed, merged, commented on or published.

**My recommendation to Jack:** retain PR 230 as the provisional graph integration. Refresh it from the corrected ∗30 audit when available, with the revised figures above. This review supplies no approval on Jack's behalf.
