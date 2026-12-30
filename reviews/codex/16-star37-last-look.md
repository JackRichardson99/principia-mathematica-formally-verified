# Last review for Jack — ∗37 and its dependency graph

**I support merging PRs 245 and 246 as provisional work, subject to successful final checks.** The correction to ∗37·111 meets my objection. Its EXACT-ANALOGUE classification can stand. The graph figures reproduce, including the unchanged figures through ∗36.

I found two further weaknesses in the graph's evidence checks. One allows `canonical` to identify genuinely different expressions. The other allows a turned demonstration to disagree with the proposition quoted alongside it. Neither affects the submitted ∗37 endings. I would correct both before relying on the checks for further chapters.

This is a review for Jack, not an approval on Jack's behalf. I have not assumed that either pending GitHub check has passed.

## A. Corrections to ∗37

I compared PR 245 at `b7be7ddc` with `4304d724`.

| Requested correction | Verdict |
|---|---|
| ∗37·111 | **Resolved.** `Star37G.lean` now takes the equation from `k37_11` and obtains existence by `k14_21`. |
| ∗37·106 | **Resolved.** `DERIVABILITY.csv` now requires the predicative representative of R for the order proof, and `TACIT-STEPS.csv` has yRx. |
| ∗37·13 and ·65 | **Resolved.** The final operations are now correctly identified as T3-02 and T3-03 respectively. |
| ∗37·6 ·61 ·63 | **Resolved.** The printed operations and the different implementation in Lean have separate entries. The changes at ·353 ·501 ·502 also improve the endpoints. |
| The two groups of 66 | **Resolved.** `ROUTES.md` §5, `Star37Premisses.lean` and the handover distinguish what was proved from what was not examined. Both lists contain the correct 66 numbers. |
| Records and hashes | **Resolved in the submitted files.** All recorded hashes match. The common fields of the combined register agree with the individual registers. I counted 108 PM T3 rows and six additional Lean-only rows. |

I found no new mathematical error in these corrections. The change to the account of `k37_45` appropriately acknowledges its independent proof.

The revised historical figures of record can therefore remain **35 EXACT, 28 EXACT-ANALOGUE and 69 PARTIAL**.

**Files verified:** PR 245 `b7be7ddc`, the changed `Research/M3/Star37*.lean` files, particularly `Star37G.lean` and `Star37Premisses.lean`, `handover/star37/` including `ROUTES.md` §§2, 5 and 9, the changed tables and `SHA256SUMS`, and `CLAUDE-HANDOVER.md`.

## B. The seven graph questions

The following refers to PR 246 at `1bb2f87b`, compared with `37bf453e`, and to `../star37-graph-questions.md`.

### 1. ∗37·111 — resolved

**Yes, my §2.2 objection is met.**

The new proof has the required structure.

- `l1` obtains the description equality from `k37_11`.
- `l2` applies `k14_21` at precisely the property of that description asserted in `l1`.
- `at_DV` aligns the expressions, and detachment yields existence.

The construction of a representative is no longer repeated in the local inference. The difficulty with that construction remains properly attributed to ·11 and is inherited by ·111.

I verified the direct graph edge from `M3.k37_111` to `M3.k37_11`, as well as the corresponding indirect edge from `M3.p37_111`. Both printed references are present.

**“Not used under its number” is fair** for ∗14·21 in the graph's technical sense. The proof uses a higher-type implementation of the proposition, `M3.k14_21`, which is not assigned to the numbered ∗14·21 entry. I would retain that wording and make sure it is understood as a statement about declaration attribution. The mathematical inference is used.

**Verdict:** EXACT-ANALOGUE locally, PARTIAL inherited.

**Files verified:** PR 245 `b7be7ddc`, `Star37G.lean`, `Star37De.lean:159–161`, `VERIFIED-DECLARATIONS.csv`; PR 246 `1bb2f87b`, `build_graph.py`, `edges.csv`, `declarations.csv`, `citation-status.csv`.

### 2. `operand` — acceptable for the submitted uses

I tested the actual evidence rows and altered copies through the table-reading and evidence-record path to `permits`, in memory.

| Test | Result |
|---|---|
| Submitted ·8 and ·81 | Both permitted ∗11·11 and ∗21·43 |
| `R“β` with the correct existential expansion | Accepted |
| Correctly renamed bound letter | Accepted |
| `P“Q“γ` with the nested image expansion | Accepted |
| `α↑S̆“β` with the converse preserved | Accepted |
| Changing the converse application to the reversed ordinary relation | Refused |
| Changing β to α within the expansion | Refused |
| Replacing the existential by a universal | Refused |
| Leaving the old bound letter free | Refused |
| Capturing an existing bound letter | Refused |
| `R“α↑β` without the required brackets | Refused |
| `(R“α)↑β` | Accepted |
| `R“DʻS`, `R\|S“β`, `R“−α` | Refused by `operand` |

The distinction concerning the converse is particularly important. Expanding the plural by ∗37·01 leaves the converse sign in place. Removing it by exchanging arguments would use an additional theorem.

**Limitation affecting correct records.** The comparison remains deliberately restrictive about redundant brackets. For example, I obtained acceptance of the expansion of `R“(β∩γ)` with `y∈β∩γ`, and refusal with the equivalent `y∈(β∩γ)`. This is a false negative that can be handled by normalization. It does not authorize a false inference.

I found no defect in the expansion of the two submitted plural-image endings themselves.

**Files verified:** PR 246 `1bb2f87b`, `inherited.py:345–451`, `build_graph.py` `readings`, `Tests/test_dependency_graph.py`; PR 245 `b7be7ddc`, `T4-STEPS.csv` and `P272-ENDINGS.csv`.

### 3. `canonical` — a new counterexample

**No, the comparison is not sound in complete generality.** It works for the submitted expansions of ∗37·01, but I found a collision involving the fixed relation names `sg` and `gs`.

Consider these two class abstracts:

```text
ĝ((∃s).sRg.sg=S)
ŝ((∃g).gRs.gs=S)
```

They agree after the appropriate renaming of the bound arguments **except that the fixed relation name `sg` has become `gs`**. Those are different relations in PM.

`canonical` returns equal values. It replaces the individual characters of the relation names as though they were occurrences of the bound letters.

I also reproduced this through the complete evidence path. With the first class as the argument of a plural image in the quoted proposition, I supplied the expansion using the second class in the normalized proposition and its last line. The result permitted **both ∗10·11 and ∗20·43** under N24. The corresponding rectangle test permitted both relation-ending references too.

There is a converse failure. A legitimate renaming to fresh letters while retaining the same fixed `sg` can be refused.

This is a defect that **well-formed expressions can meet**. It does not require broken parentheses, an invented character or a malformed quantifier. The particular combination of letters is unusual, and neither reviewed ending contains `sg` or `gs`.

The smallest repair is to recognize fixed names as indivisible tokens before replacing occurrences of bound letters. A conservative refusal of cases where the distinction cannot be made would also suffice. Add the positive and negative tests through `readings` and `permits`.

**Files verified:** PR 246 `1bb2f87b`, `inherited.py:310–343`, `term`, `written_out`, `equality_ending`, `permits`; `build_graph.py` `readings`. This finding is from my own in-memory tests.

### 4. P. 308 and `IN_THE_TEXT` — correct entries, incomplete validation

**I accept the ten entries and their treatment for inheritance.**

I verified the five applications of ∗32·12 and the five of ∗32·121 against the corrected audit. The eight class-dependent uses and the two uses at routes already PARTIAL are correctly distinguished.

The public-transcription index records the two references in the prose following ·69. The graph does not make them dependencies of ·69's demonstration. It supplies them to the ten intended applications with their distinct place, `running text, before the entry`.

I verified all ten resulting printed edges. The citation-status table also reports all ten as used on the printed route.

The audit's generated `text-citations.csv` agrees with what `text_citations` returns on the supplied data.

There are, however, limits to the claim that disagreement stops the build.

| Alteration to the audit in memory | Result |
|---|---|
| Wrong first reference | Stopped |
| Missing route | Stopped |
| Wrong principal class | Stopped |
| Wrong yes/no dependence in an affected case | Stopped |
| Contradictory duplicate followed by the correct row | Passed |
| Empty class without the sentence | Passed |
| Changing that counterfactual class to EXACT | Passed |
| Appending another, wrong reference after the right one | Passed |

The dictionary construction loses earlier duplicates, the reference test examines the first extracted number, and the counterfactual test largely establishes that the classes differ when they are said to differ.

I would strengthen these checks. In particular, refusal of the sentence cannot improve the historical class.

I would also make `REVIEWED_TEXT` an explicit list of the ten reviewed numbers. Its present construction from `IN_THE_TEXT` would automatically label a future addition as reviewed by Codex.

These are prospective weaknesses. I found no wrong entry in the submitted table.

**Files verified:** PR 246 `1bb2f87b`, `build_graph.py:794–826`, `cited_by`, `audited_citations`, `printed-citations.csv`, `text-citations.csv`, `edges.csv`, `citation-status.csv`; PR 245 `b7be7ddc`, `P308-CITATIONS.csv`.

### 5. Corrections after the second look at ∗36

| Finding | Verdict |
|---|---|
| `∸S \| R↾β` | **Resolved for the reported example.** Both disputed unbracketed readings were refused through the evidence path. `(∸S) \| R↾β` with the proper expansion passed. |
| Hypothesis of a turned line | **Resolved for the reported cases.** A changed or missing hypothesis was refused, while the matching explicit hypothesis and `Hp` were accepted. |
| Argument letters of a turned line | **Resolved for the reported cases.** Reversing or changing the argument pair was refused. |
| Existential versus universal exchange | **Partly resolved.** The new check rejects the wrong kind for `order_before`. It does not establish that `order_after` has the same kind or is actually the required permutation. |
| Missing `EXCHANGES.csv` | **Resolved for the recorded gap.** Suppressing the file in memory stopped the build at ·171. The code enforces the presence of the recorded uncited exchange, rather than requiring a file in every possible case. |
| `whole_proofs` | **Resolved as a qualification.** Its limitation is now stated. It remains a heuristic for identifying complete proofs. |

There is a further weakness in `written_out`.

Where both a turned line and a quoted proposition are supplied, the check compares the hypothesis of the quoted proposition but takes the two sides from the turned line. I changed the quoted proposition of ·81 from

```text
R | (α↑β) = (R“α)↑β
```

to

```text
R | (α↑β) = (R“β)↑β
```

while leaving the turned line and normalized record unchanged. The check still authorized both omitted references. Changing the final β alone produced the same result.

Unlike the `canonical` collision, this requires an **inconsistent evidence record**. It does not show that the present ·81 is wrong. The appropriate repair is to compare the expanded sides of the quoted proposition as well as those extracted from the turned line.

For `exchange`, I also tested a purported existential exchange whose `order_after` was universal, and an unchanged universal order. Both passed with a suitable reported reference. Those are malformed records. The present ten ∗37 exchange entries have no such change of quantifier kind.

**Files verified:** PR 246 `1bb2f87b`, `inherited.py` `operand` and `written_out`, `build_graph.py:565–670,911–920`, and `Tests/test_dependency_graph.py`. PR 245 `b7be7ddc`, `EXCHANGES.csv`.

### 6. PR 192 as an external pinned input

**Yes, for the proposed graph and merge scope, with a reproducibility qualification.**

I verified that `sources.json` pins `ad5fc30f52b0f3c40cc0beac605fefbc499ed37e`, matching the fetched PR 192 head here.

Comparing the file inventories of the pinned sources, I confirmed the two additional Lean modules and the following declaration counts.

| External module | Axiom-report entries |
|---|---:|
| `Research/M2/TracePerm.lean` | 11 |
| `Research/M3/CaseRuleForms.lean` | 7 |
| **Total** | **18** |

I found none of those 18 declaration names in the graph's numbered declaration, node or edge tables.

The workflow fetches the pull-request reference, while `assemble.py` uses the fixed commit and checks its availability and ancestry. A changed remote head cannot silently substitute different contents for that commit.

The remaining weakness is availability. The workflow fetches a remote reference whose future availability and accessibility I have not verified. A future change to that reference could make reconstruction fail even though the recorded commit remains unambiguous. A durable archival reference or separately preserved snapshot would be preferable.

I would leave PR 192 out of the merge as planned. Its inclusion as a declared external input does not constitute an endorsement of the experimental work in it.

**Files verified:** PR 246 `1bb2f87b`, `sources.json`, `assemble.py`, `.github/workflows/dependency-graph.yml`, `README.md`, generated declaration, node and edge tables. I inspected the file inventory and `handover/cc-137/VERIFIED-DECLARATIONS.csv` at the external pin for this question. I did not reopen the two experimental Lean proofs.

### 7. Support for merging PR 246

**Yes, as provisional work, subject to successful checks.**

I independently reproduced these counts from the committed graph tables.

| Measure | Through ∗36 | ∗37 added | Through ∗37 |
|---|---:|---:|---:|
| Routes | 770 | 132 | 902 |
| EXACT | 287 | 35 | 322 |
| EXACT inheriting PARTIAL, printed | 161 | 24 | 185 |
| EXACT inheriting PARTIAL, expanded | 187 | 27 | 214 |
| EXACT inheriting UNRESOLVED | 23 | 2 | 25 |
| EXACT going back to PARTIAL, printed | 180 | 25 | 205 |
| EXACT going back to PARTIAL, expanded | 208 | 29 | 237 |

The earlier 770 rows of `inheritance-readings.csv` are unchanged against `37bf453e`. The corresponding earlier `fidelity.csv` rows are unchanged too.

For all 132 new routes I compared the inherited classes and their named sources with the audit under each of its four readings. **No difference was found.**

The graph also keeps the distinction between the 108 PM steps and the six Lean-only steps. The graph's expanded rows count individual references within a step, so their numbers need not equal the number of audit rows.

I have not independently regenerated the whole graph from Lean. My support concerns the submitted graph, its changed construction and the comparisons described above.

**Files verified:** PR 246 `1bb2f87b`, `inheritance-readings.csv`, `fidelity.csv`, `audit-steps.csv`, `edges.csv`, `INHERITED-FIGURES.md` and the changed graph programs; PR 245 `b7be7ddc`, `INHERITED-FIDELITY.csv` and the associated registers.

## C. Before and after the merge

### Must be done before merging

**I found no further correction to a submitted ∗37 proof, classification, ending or inherited figure that must precede this provisional merge.**

The outstanding requirements are verification of the final state.

1. Obtain successful checks on the actual PR 245 and PR 246 heads, including the graph workflow's external fetch and rebuild.
2. Verify that integration and conflict resolution preserve the reviewed files, pins, records and generated results. Rerun the relevant checks on the integrated tree.
3. Retain the provisional status, inherited weaknesses and external-input qualification. Correct any integration wording that would present the work as personally approved by Jack or independently certified in full.

### Can follow the merge

1. **Correct the `canonical` collision involving `sg` and `gs`.** This is the most important remaining code defect. I would require the correction before extending reliance on this check to new endings.
2. Check the quoted proposition's sides as well as the turned line in `written_out`.
3. Reject duplicate and contradictory p. 308 evidence, validate the counterfactual class, and keep the reviewed-number list independent of future additions.
4. Check the actual exchange in `order_after`, including its quantifier kind.
5. Improve durable availability of the PR 192 pin and, eventually, replace the `whole_proofs` heuristic with an explicit classification of complete proofs.
6. Update dated statements about outstanding Codex review to record this last look.

The first four items should be retained as regression tests. My reason for allowing them to follow is that I examined the current affected evidence individually and found no reliance on the newly demonstrated failures. They limit the reliability of future automatic checking.

---

**Extent of verification.** I read the two requested diffs, the seven questions and the relevant supporting portions of the files at the stated commits. I used independent read-only calculations and in-memory tests of the changed Python functions, including the path from evidence rows through `readings`, evidence serialization and `permits`. I did not reread the earlier mathematical chapters, consult the public transcription again, run Lean or Lake, execute the full repository test suite, rebuild the assembled graph, access GitHub's current results or test an actual merge.

Nothing was changed, pushed, merged, commented on or published.
