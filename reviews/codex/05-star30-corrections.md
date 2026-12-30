# Review for Jack — corrected ∗30 and dependency graph

**Overall verdict: the substantive corrections to ∗30 are sound. I support a provisional start on ∗31.** The remaining issues concern the historical records and the precision of the automated checks, particularly the prospective implementation of the notice on p. 272.

I found no reason to change the revised assessment of **25 EXACT and six PARTIAL**.

I use these commit abbreviations throughout.

| PR | Commit |
|---|---|
| 229 — ∗30 | `1d09ece3` |
| 220 — graph through ∗25 | `73fde535` |
| 230 — graph including ∗30 | `a127a5e3` |
| 227 — review package | `7a7ff70a` |

## 1. Resolution of the previous findings

### 1.1. Historical routes and records of ∗30

| Previous finding | Verdict | Assessment |
|---|---|---|
| ∗30·22 and ·37, double elimination of the repeated description | **Resolved** | Both are PARTIAL. The distinction from `route_28`, the extra ∗10·24 and the objection under §4.1 are correctly explained. |
| ∗30·41, conjectural correction of ∗14·13 | **Resolved** | The printed reference is preserved and the suggested ∗14·131 explicitly identified as the project's conjecture. |
| ∗30·41, alleged misprint ∗10·35 | **Resolved** | The three possible executions are distinguished. The new Lean proof establishes a use for the printed reference. |
| ∗30·41, intermediate equivalence not separately exhibited | **Resolved as a disclosure** | The limitation is acknowledged and the route remains PARTIAL. There is a small error in the new description of the intermediate formula, discussed below. |
| ∗30·41, actual generalization in Lean | **Partly resolved** | Both transformations are now recorded, but their attribution needs correction or explanation. |
| ∗30·501, uncited ∗14·242 and change of scope | **Resolved** | The numbered dependency is present in the audit and graph. |
| ∗30·501, unspecified existential lifts | **Resolved** | The two separate one-variable lifts now have their formulas and the appropriate one-variable rules. |
| ∗30·51, omitted existential transformations | **Resolved** | The inner permutation, outer lift and identity reversal under the existential are separately recorded. |
| ∗30·52, uncited ∗14·13 | **Resolved** | The previous conclusion stands. |
| Definitional discharges | **Resolved** | Seven routes now record them, supported by `dis30_1`, `dis30_2` and `dis30_5`. |
| Individual unaudited dependencies | **Resolved** | The new companion register supplies the missing information for all 31 routes. |
| Combined register described as adding nothing | **Resolved** | It now includes the printed citations and unused citations and explains what remains exclusive to the derivability register. |
| Tacit-step counts | **Resolved numerically** | 17 rows, 19 rule applications, eight routes. The attribution qualification remains. |
| Comments on the fixed arguments of the substitution lemmas | **Resolved** | The corrected comments agree with the theorem types. |
| Qualification concerning `Read.mem` | **Resolved** | The report expressly restricts the mathematical explanation to the project's membership interpretation. |

**Verified from** `1d09ece3`, the diffs of `Research/M3/{Star30.lean,Star30Premisses.lean}` and `handover/star30/{ROUTES.md,SPECIFICATION.md,CONCORDANCE.csv,LOCAL-FIDELITY.csv,ROUTE-CLASSES.csv,STATEMENT-FIDELITY.csv,TACIT-STEPS.csv,INHERITED-FIDELITY.csv,UNAUDITED-DEPENDENCIES.csv}`.

### 1.2. Is `line3_by_35` the argument I gave?

**Yes. The theorem and the historical qualification are both right.**

The main work is in `by_10_35`. It starts from the pointwise implication

\[
u(y)\land p\supset w(y).
\]

It then establishes the universal denial of \(p\land\neg w(y)\) under universal \(u\), uses existential duality, applies ∗10·35 to the fixed proposition \(p\), and obtains universal \(w\) by duality and double-negation elimination.

The separate `ex_dual` proves the required instance of ∗10·01 in the calculus with primitive existential quantification.

`line3_by_35` specializes this construction to the existence, relation equality and descriptive equality formulas of ∗30·41, using `p30_36`. Its hypotheses are appropriate. I found no additional mathematical assumption introduced to make the argument work.

The note correctly distinguishes **demonstrating that the printed reference can be used** from establishing PM's intention. The original `p30_41` still takes its own route, and the new theorem does not remove the independent difficulty with line (2).

**Verified from** `1d09ece3`, `Research/M3/Star30Premisses.lean` §4, `Star30.lean` at `p30_41`, and `handover/star30/ROUTES.md` §3. This is source verification. I did not compile the new theorem.

### 1.3. Inheritance and the follow-up on PR 230

**Resolved.** I compared the corrected ∗30 records with the new graph and worked out their inherited classes and deciding sources again from the supplied audit tables.

All four audit readings agree, as does the combined reading. I found no mismatch.

| Figure | Through ∗25 | Including ∗30 |
|---|---:|---:|
| Classed routes | 434 | 465 |
| EXACT | 193 | 218 |
| PARTIAL | 91 | 97 |
| EXACT inheriting PARTIAL, printed | 114 | 129 |
| EXACT inheriting PARTIAL, expanded | 137 | 152 |

The ∗30 distribution is now exactly the one recommended in the previous review.

| Local | Inherited | Routes |
|---|---|---:|
| EXACT | PARTIAL | 15 |
| EXACT | RECONSTRUCTED | 1 |
| EXACT | EXACT | 8 |
| EXACT | none | 1 |
| PARTIAL | PARTIAL | 4 |
| PARTIAL | EXACT | 2 |

I also verified the following.

- The two changed local classes leave their inherited classes and sources unchanged.
- The exposure figures for ∗14·1 and ∗14·11 become 23 and 13 respectively. ∗14·28 drops out, as predicted.
- The ∗30 reading layer now has 32 T3 dependency occurrences and seven numbered uncited dependencies.
- The graph's 842 counted tacit and omitted dependency occurrences agree with the audit tables.
- The new unaudited-dependency register agrees with my traversal for every ∗30 route, including the separation of definitions. Its counts range from one to 30.
- The graph pins the corrected PR 229 commit.

The only qualification to the T3 figures is who should be credited with particular transformations.

**Verified from** `a127a5e3`, `Research/Dependencies/graph/{sources.json,build_graph.py,edges.csv,audit-steps.csv,fidelity.csv,inheritance-readings.csv,impact-partial.csv,sensitivity-exposure.csv,GRAPH.md,INHERITED-FIGURES.md,IMPACT.md,SENSITIVITY.md}`, compared with `beb67c17`, `73fde535` and the corrected PR 229 tables.

### 1.4. Graph checks

| Previous finding | Verdict | Result |
|---|---|---|
| Missing expanded substituted columns at ∗23 | **Resolved** | I repeated the deletion in memory. `check_columns` now reports both missing columns. |
| N19 requires p. 223 | **Resolved** | The operative page is corrected for ∗22 and the carried-over permission in ∗23. |
| Page-number substring matching | **Resolved** | The new parser rejects the former false matches and recognizes appropriate short ranges. |
| Analogy permission without checking the model | **Resolved for the reported defect** | `not_carried` checks the corresponding model, target, multiplicity and named authority. All 453 current omission occurrences passed. |
| N24 missing the class counterpart ∗10·21 | **Resolved** | It is now included for the conditional class case. |
| N24 equality-ending condition | **Partly resolved** | The intended mathematical condition is good. The string recognizer has an important scope weakness. See §3. |
| PR 230 automated ∗30 citation comparison | **Resolved in substance** | `audited_citations` now compares the numbered citations, including discharged citations, and checks named references where the concordance permits. It found no discrepancy at ∗30. |
| Historical PR 185 checkpoint mapping | **Remains resolved** | The new package diff changes the PR 220 pin. It does not undo the checkpoint correction. |

I ran the nine tests in the new `Notices` test class in memory. All passed.

I also exercised the column and citation checks directly against the audit data. Removing a recorded ∗30·12 citation was detected.

**Verified from** `73fde535` and `a127a5e3`, `Research/Dependencies/graph/{build_graph.py,inherited.py,README.md}` and `Tests/test_dependency_graph.py`. Also `7a7ff70a`, `scripts/round_inventory.py` and package §6, rows 30–32.

### 1.5. Remaining errors and new qualifications, most serious first

**1. The prospective N24 recognizer can accept an incorrectly scoped premise.**

This is the most important outstanding checking defect. It is disabled at present and affects no current class. Details follow in §3.

**2. The attribution of ∗30·41 line (3) is questionable.**

Two rows in `TACIT-STEPS.csv` expressly describe the Lean execution of the line in place of the printed references. Both have `asked_by = PM`.

The graph consequently counts the specialization and the generalization, including the ∗10·21 dependency, as PM's tacit steps.

The new `line3_by_35` makes the distinction particularly clear. PM's printed references admit an execution without identifying those additional Lean operations as unstated PM steps.

I would mark these two rows as belonging to the project's execution, or explain why the PM attribution is independently justified. The two rows produce three dependency occurrences. Reattributing them does not change the inherited calculations.

**Sources:** `1d09ece3`, `TACIT-STEPS.csv`, `CONCORDANCE.csv` and `Star30.lean` at `p30_41`. `a127a5e3`, `edges.csv` and `audit-steps.csv`.

**3. The impact report gives an obsolete explanation of changes of scope.**

`IMPACT.md` now correctly includes ∗30·22, ·37 and ·501 among the scope cases, but still explains that category exclusively by reference to ∗12·1 or ∗12·11.

The new ∗30 cases concern repeated descriptions and ∗14·242. Update the explanatory sentence in the generator. I agree that these substantive scope changes should remain separately recognizable when calculating the effect of permitting an omitted citation.

**Sources:** `a127a5e3`, `Research/Dependencies/graph/{impact.py,IMPACT.md}`.

**4. The newly introduced citation and column checks have two small coverage gaps.**

I demonstrated both in memory.

- Removing `inherited_class_substituted_with_omitted` and `inherits_substituted_with_omitted` from ∗30's combined register passed `check_columns`. The new requirement protects model audits but does not require the four readings that ∗30 expressly supplies.
- Removing a citation from `citations_as_printed` alone passed `audited_citations`. The comparison reconstructs its input from `printed_citations` and `discharged_by_definition`.

The current data are correct. I separately compared the new full-citation field with the union of the other two fields in all 31 rows.

I recommend requiring the four pairs where a register expressly undertakes to report them, and checking the new full-citation field for agreement.

**Source:** `a127a5e3`, `build_graph.py`, particularly `check_columns` and `audited_citations`.

**5. Two historical-record details remain.**

- The new description of PM's middle line of ∗30·41 gives the quantifier order as y followed by x. The transcription examined in the preceding review has `(x,y)`. Preserve that order when describing the printed line. The general equivalence of universal quantifier orders does not dispense with historical accuracy here.
- `class_before` remains empty at ·22 and ·37. The decision history is recoverable from §9 and Git, but the natural entry is now EXACT at `fc10eb3a`.

**Sources:** `1d09ece3`, `handover/star30/{ROUTES.md,LOCAL-FIDELITY.csv,ROUTE-CLASSES.csv}`.

I found no new erroneous proposition or inherited classification.

## 2. Holmes's 2018 draft

**Verdict: resolved as a matter of reporting. I accept the entry as now qualified.**

The new entry explains the chronological distinction:

- CC-118 examined selected sections, as the earlier CC-120 register reports.
- CC-138 subsequently read the whole draft.
- The later reading was by one reader, Claude, and its notes are outside the repository.

That is a sufficient explanation for retaining the draft among works read in full. The earlier partial-reading record remains historically accurate.

I cannot independently substantiate the later complete reading. The package now makes exactly that limitation visible. I see no need to move the entry back into the partial-reading category.

I would leave the earlier qualifications concerning independent verification of Laan and Holmes's 2025 draft unchanged.

**Verified from** `7a7ff70a`, `handover/cc-190/CC-190-REVIEW-PACKAGE.md` §6 row 33 and §7.14, compared with the earlier finding. The CC-138 reading itself is reported evidence.

## 3. The notices of pp. 257 and 272

I consulted the [Project Gutenberg transcription of PM I](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm) for both notices and for ∗20·57. I did not consult photographic pages.

### 3.1. Page 257 — N22

**I recommend accepting this permission prospectively from ∗32·14.**

The notice follows ∗32·133. It identifies ∗20·57 and explains its relevance when a descriptive expression has been identified with a class and properties of that class are asserted of the expression.

| Question | Recommended decision |
|---|---|
| Beginning | ∗32·14, after ∗32·133 |
| Reference | ∗20·57 |
| Kind of step | Transfer of a property through an established identity between a class and a descriptive expression for a class |
| Classes | Applicable at the appropriate types, with the identity and the instance of the property established |
| Relations | Applicable where the expression involved denotes a class, including a class determined by a relation. No automatic permission for ∗21·57 or arbitrary relational substitution |
| Local class | An otherwise EXACT route may remain EXACT under T4 |
| Inheritance | Add the actual ∗20·57 dependency to the reading with omissions and to the corresponding combined reading |

The qualification “in general” matters. It gives a convention for leaving out a reference. It does not establish the required identity or license arbitrary substitution through descriptions.

In particular, the permission should not cover a preceding change of scope, an identity reversal requiring a substantive theorem, or an unproved existence assumption.

Each use should name the established identity, the property transferred and the corresponding Lean lemma.

**Important consequence:** ∗20·57 is already PARTIAL under the current audit. An EXACT route legitimately omitting it may therefore inherit PARTIAL under the expanded reading. That is a proper consequence of keeping the two assessments separate.

The current location and target in `inherited.py` are right. Before enabling N22, I would require the audit to document the kind of step, since a page and target alone cannot establish it.

### 3.2. Page 272 — N24

**I agree with the mathematical condition intended by `equality_ending`.**

The notice immediately precedes ∗34·3. PM explain the concluding generalization and extensionality steps that they intend subsequently to suppress. The [transcription, p. 272](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm) also explicitly extends the convention to proofs of class equality.

I would adopt the following rule from **∗34·3 inclusive**.

| Last established line | Proposition concluded | References permitted to be omitted |
|---|---|---|
| \(xRy\equiv xSy\) | \(R=S\) | ∗11·11, ∗21·43 |
| \(H\supset(xRy\equiv xSy)\) | \(H\supset R=S\) | ∗11·11, ∗11·3, ∗21·43 |
| \(x\in\alpha\equiv x\in\beta\) | \(\alpha=\beta\) | ∗10·11, ∗20·43 |
| \(H\supset(x\in\alpha\equiv x\in\beta)\) | \(H\supset\alpha=\beta\) | ∗10·11, ∗10·21, ∗20·43 |

The relation cases are expressly described. The class cases are the corresponding instances of PM's express extension to classes.

I would require:

- The equivalence is the established final mathematical line before the conclusion.
- The two expressions match the two sides of the asserted equality, in the same order.
- The argument letters are the appropriate arbitrary variables, distinct where required.
- They are absent from the undischarged hypothesis and free parameters of the expressions being generalized.
- The hypothesis is preserved, with its scope unchanged.
- The required typing and extensionality premisses hold.

A one-way implication, an inclusion, a reversed equality, an intermediate application of extensionality, or an additional mathematical transformation receives no permission from this notice alone.

As with N22, a compliant omission permits an otherwise EXACT route to retain that class under T4. The expanded inheritance calculation follows the omitted references, including ∗20·43 or ∗21·43. Neither the local class nor the notice clears their inherited weaknesses.

The earlier p. 221 permission for ∗20·43 continues independently. There should be no double counting where both notices authorize the same occurrence.

### 3.3. Why `equality_ending` needs one more correction

The current recognizer removes PM's dots and colons before comparing expressions. That loses scope information.

I supplied this case in memory:

```text
Last line     p .⊃. xRy :≡: xSy
Proposition   p .⊃. R = S
```

The recognizer returned

```text
{11.11, 11.3, 21.43}
```

But the last line has the structure

\[
(p\supset xRy)\equiv xSy,
\]

whereas the required conditional line has the structure

\[
p\supset(xRy\equiv xSy).
\]

These are different formulas.

I would require an explicit parsed or otherwise verified division into hypothesis, left operand and right operand before enabling this permission. A record containing the antecedent and the two expressions in separate fields would be sufficient if its correspondence with the printed line is checked.

Two smaller implementation details also deserve attention.

- Use an inclusive lower bound at `34.3` instead of the artificial predecessor `34.29999`. The current comparison admits such strings as `34.299991` prospectively.
- The graph builder currently calls `permits` without `ending`. Enabling N24 will require supplying the ending evidence at the call site. At present its absence correctly prevents permission.

**Verified from** `73fde535` and `a127a5e3`, `Research/Dependencies/graph/inherited.py`, especially `NOTICES`, `pages_named`, `equality_ending` and `permits`, the corresponding `build_graph.py` calls and `Tests/test_dependency_graph.py`. The historical recommendations are my reading of the transcription.

## 4. Should the project proceed to ∗31?

**Yes. I support a provisional start on ∗31.**

The corrected ∗30 work provides a sufficient basis. The remaining prospective issues do not affect the mathematical statements or current inherited figures, and neither of the two later notices is needed at ∗31.

I recommend the following conditions.

1. Retain the revised ∗30 classifications and their decision history.
2. Correct the ∗30·41 attribution and quantifier-order records, and the obsolete explanation of scope changes in the impact report.
3. Continue the four separate fidelity and derivability records, including individual unaudited dependencies.
4. Begin each ∗31 route from its own printed evidence. Carry forward the existing restrictions on scope changes, identity reversals and unannounced omissions.
5. Preserve the qualifications concerning the experimental calculi, unresolved results and the distinction between transcription and page evidence.
6. Decide and implement N22 before ∗32·14 and N24 before ∗34·3, including the scope-sensitive checks above.

I would allow the small record corrections and prospective graph improvements to proceed alongside ∗31. I would not require their completion as a prerequisite to starting its statement inventory or mathematical work.

**Sources:** `1d09ece3`, `handover/star30/ROUTES.md` §§3–9 and `CLAUDE-HANDOVER.md`. `a127a5e3`, graph `INHERITED-FIGURES.md` and `README.md`. `7a7ff70a`, package §§6–7. The recommendation is mine. Authorization remains a decision for Jack or the coordinator acting within Jack's delegation.

---

## Verification boundary

I confined this review to the changed source, records, graph code and relevant generated outputs, with targeted in-memory comparisons and tests. I verified the revised counts, inherited sources, unaudited dependencies, omission records, column checks, citation comparison and prospective notice behavior. I also read the two notices in the public transcription.

The corrected declaration register contains 129 results, with recorded axiom counts of 23, 13 and 93 in the three existing categories. I verified those register counts.

I did not rerun Lean, Lake, the full graph extraction or the complete test suite. I did not reopen photographic PM pages, earlier mathematical proofs already reviewed, external literature, the private CC-138 notes or GitHub CI. The recorded CI results and kernel axiom reports remain project evidence.

No files were changed, and nothing was pushed, merged, commented on or published.

**Final judgement:** the corrected ∗30 package can stand provisionally. The project has sufficient grounds to begin ∗31 under the conditions above. The p. 272 permission should remain disabled until the scope problem is corrected. This is a review for Jack, not an approval on Jack's behalf.
