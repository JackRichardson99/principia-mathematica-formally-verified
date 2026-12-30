# CC-171 to CC-190 — second review for Jack

**Recommendation: yes, I support a provisional start on ∗30, subject to the six conditions of my first review.** The corrections have addressed the substantive errors I found in the earlier package. I would still require a reconciliation of the expanded dependency records before using them to calculate inheritance for ∗30.

The mathematical conclusions I supported in the first review stand. PR 185's correction is sound. There are remaining problems with the scope of some automated checks, the description of the dependency calculations, and the literature record.

This is my review for Jack. It is not Jack's approval or authorization to proceed.

I verified the checkout at `ab583db658ca50720f18fe7208682e6884619683` and read the saved first review at `../cc-190-reply.md`.

## 1. Findings F1 to F5

### Summary

| Finding | Verdict | Remaining issue |
|---|---|---|
| F1. Substituted inherited classes | **Resolved** | The new automated check covers less than its description suggests. |
| F2. Transcription errors and sensitivity | **Resolved** | A minor ambiguity remains in the graph documentation. |
| F3. T3 and T4 dependencies | **Partly resolved** | The records are corrected. The tests do not establish complete coverage, and the later-notice test still needs refinement. |
| F4. Mathematical summaries | **Partly resolved** | The principal corrections are right. Two qualifications still need attention. |
| F5. Counts and provenance | **Resolved** | All five original points are addressed. |

### F1. Substituted inherited classes — resolved

I independently reconstructed the substituted dependency graph from the route registers, checked the substitution tables, descended through the dependencies and applied the standard's class precedence.

I did this both with and without the announced omissions.

| ∗25 route | Substituted | Substituted with omissions |
|---|---|---|
| ∗25·101 | EXACT-ANALOGUE | PARTIAL |
| ∗25·104 | EXACT-ANALOGUE | EXACT-ANALOGUE |
| ∗25·11 | EXACT-ANALOGUE | EXACT-ANALOGUE |
| ∗25·17 | EXACT-ANALOGUE | PARTIAL |

The deciding dependencies for the first column are, respectively, ∗23·831, ∗21·3, the chain through ∗25·104 and ∗23·1, and ∗23·83.

I also reproduced the changes to the erroneous source lists.

| Correction | Rows |
|---|---:|
| Extraneous ∗20·13 removed, substituted | 41 |
| Extraneous ∗20·13 removed, expanded substituted | 53 |
| Of those, extraneous ∗14·202 also removed | 51 |

**Every substituted class and every recorded deciding-source list agreed with my calculation**, across all 72 routes of ∗23 and 70 of ∗25, under both readings. The separate ∗25 inherited-fidelity register agrees with the combined register.

The counts of 42 and 43 of 47 survive.

There is an important limitation to the new automated check. `check_substituted` checks `inherited_class_substituted` and its associated sources. It never inspects the corresponding `_with_omitted` fields. I confirmed this with an in-memory test described in section 4 below.

That limitation does not invalidate the corrected data, which I checked separately.

**Verified from**

- `71a70375`, `handover/star25/{INHERITED-FIDELITY.csv,ROUTE-CLASSES.csv,SUBSTITUTIONS.csv,T4-STEPS.csv,ROUTES.md}` §4, compared with `b333df3`.
- `2b13fa6d`, `handover/cc-167/{ROUTE-CLASSES.csv,SUBSTITUTIONS.csv,T4-STEPS.csv}` and the ∗22 and ∗24 registers.
- `aa073c27`, `handover/fidelity-standard/{STANDARD.md,ROUTE-CLASSES.csv}`.
- `6aff51ee`, `Research/Dependencies/graph/build_graph.py`, lines 654–669.

### F2. Transcription errors and sensitivity — resolved

Both erroneous citations have been separated from the citations used for calculation.

| Entry | Transcription retained as a variant | Followed in calculations |
|---|---|---|
| ∗24·42 | ∗24·411 | ∗24·41 |
| ∗22·61 | ∗44·58 | ∗22·44 and ∗22·58 |

The graph now gives the erroneous edges a distinct `role_or_place`, and `as_printed` removes them before computing inheritance. The corrected ∗24·42 citation agrees with both its concordance and `p24_42`.

Neither ∗24·42 nor ∗25·42 now has ∗24·411 among its PARTIAL dependencies.

I independently reproduced all four corrected counterfactuals.

| EXACT routes freed | Previous | Corrected | My calculation |
|---|---:|---:|---:|
| Repair ∗20·13 and ∗20·14, printed | 69 | 70 | **70** |
| Same, expanded | 92 | 93 | **93** |
| Allow ∗11·55 and ∗13·16, printed | 90 | 91 | **91** |
| Same, expanded | 113 | 114 | **114** |

For the second pair of calculations, the hypothetical allowance must also cover the PARTIAL routes wanting ∗13·16 alone. Merely repairing the four routes ∗20·13–14 and ∗21·13–14 gives a different result.

The new regression test for the transcription slips passed.

One documentation qualification remains. The introductory definition of the `printed` layer still says that its edges are citations PM make. That now has explicit exceptions. Someone consuming `edges.csv` directly must exclude the transcription-only role. The later explanation in the README gets this right.

**Verified from**

- `6aff51ee`, `Research/Dependencies/graph/{build_graph.py,edges.csv,printed-citations.csv,README.md,IMPACT.md,impact-routes.csv,sensitivity-pairs.csv}` and `Tests/test_dependency_graph.py`, lines 309–319.
- `2b13fa6d`, `handover/star24/CONCORDANCE.csv`, `handover/cc-142-audit/CONCORDANCE.csv`, `Research/M3/{Star24.lean,Star22Rest.lean}`.

I verified agreement between the records and the Lean source. The reading of the actual printed pages remains reported evidence.

### F3. T3 and T4 dependencies — partly resolved

#### F3.1. Provenance of the ∗25 tacit steps — resolved

All 14 rows now identify PM as the source. The graph contains 28 corresponding T3 edges across nine routes. None is labelled as a Lean-only step.

The importer now recognizes both `PM` and `PM, ...`, recognizes the designated `ours` wording, and stops on an unrecognized attribution.

The distinction that these steps are required by the model in ∗24 is preserved in the descriptions.

#### F3.2. Lost T4.1 dependencies — resolved in the data

The 14 affected derivations in each section now identify ∗20·43 or ∗21·43 explicitly.

In each section I found 13 associated with `cEq1` and one with `cEq2`. The descriptions agree with the implementation using one reversal and two joins.

All ten previously missing route-to-proposition dependencies are present, at ·14, ·15, ·45, ·47 and ·481 in each section.

I went further than checking those ten. I compared the multiset of expected source, target and Lean-lemma combinations from the tables with the graph.

| Section | T3 rows | T3 edges | T4 rows | T4 edges |
|---|---:|---:|---:|---:|
| ∗22 | 30 | 43 | 75 | 98 |
| ∗23 | 30 | 51 | 75 | 98 |
| ∗24 | 14 | 28 | 95 | 129 |
| ∗25 | 14 | 28 | 94 | 128 |

I found no missing or extra combinations in these comparisons. The earlier sections' 95 T3 rows likewise accounted for their 207 edges.

#### F3.3. ∗25·313 — resolved

The route now records T1 alone. Both the local register and the combined register omit the unnecessary T4.1 step. There is no corresponding direct T4 edge.

`p25_313` confirms that the argument uses ∗25·311 and ∗23·621 without an equation reversal.

Following the printed model ∗24·313 for the separate historical inheritance calculation remains appropriate.

#### F3.4. Tests — partly resolved

I ran the `Importing` and `Committed` classes of `Tests/test_dependency_graph.py`. **All 17 tests passed.**

| Test requested or relevant | Assessment |
|---|---|
| Reject a derivation with no proposition number | **Resolved.** Implemented and tested. |
| Distinguish PM, PM in the model and Lean-only steps | **Resolved for the reported defect.** Implemented and tested. |
| Check the expected T4 dependencies | **Partly resolved.** The 14 specified target checks are useful, but they do not establish that every step is represented. |
| Check expected T3 dependencies | **Partly resolved.** The comparison checks the set of routes having T3 steps, rather than all their targets and occurrences. |
| Restrict the p. 221 test to the appropriate range | **Not resolved.** The old test still applies to every section numbered 24 or higher, with a special case for ∗25. |

I demonstrated two weaknesses without changing any file. I supplied modified copies of the edge table to the new step-coverage test in memory.

- Removing the ∗25·21 → ∗11·32 edge through `lnA` passed the test.
- Removing the ∗25·103 → ∗21·43 edge through `cEq1` also passed, because another step still supplies that target.

I recommend a comparison using the expected multiplicities of source, target, rule, attribution and lemma. The test should detect a missing step even when another step supplies the same proposition.

The p. 221 test is safe for the current range. It must be made sensitive to the location and authority of each notice before implementing the later permissions.

**Verified from**

- `6aff51ee`, `Research/Dependencies/graph/{build_graph.py,edges.csv,inherited.py}` and `Tests/test_dependency_graph.py`, especially lines 248–258 and 289–334.
- `2b13fa6d`, `Research/M3/Star24Kit.lean`, lines 292–321, and the `TACIT-STEPS.csv` and `T4-STEPS.csv` registers of ∗22–∗24.
- `71a70375`, `Research/M3/Star25.lean` and `handover/star25/{TACIT-STEPS.csv,T4-STEPS.csv,LOCAL-FIDELITY.csv,ROUTE-CLASSES.csv,ROUTES.md}`.

### F4. Mathematical summaries — partly resolved

| Original point | Verdict | Assessment of the correction |
|---|---|---|
| 47 propositions without reducibility | **Resolved** | 30 by the route without the extra restriction, 16 by other proofs, and ∗25·37 separately with equal argument orders. |
| 23 propositions need ∗12·11 | **Resolved in substance** | The corrected account specifies counterexample instances, higher-order binary letters on individuals and the relevant `Hist` family. One description of the substitutions needs refinement. |
| `ap_not_enough` | **Resolved** | It satisfies the earlier condition `Ap` and breaks the newer `prac_two` bound. |
| `own_three` | **Resolved** | The text correctly describes a family of witnesses using `tower n`. |
| `prac_trace` | **Resolved in the substantive statement** | Both `GenX.Supply G` and `Fine G p` are supplied. Proper inclusion is exhibited in `Obs.ctxO`. |
| `contract_finite` | **Partly resolved** | The theorem and detailed report are correctly restricted. The package still sometimes states the semantic conclusion too categorically. |

Two details deserve attention.

**The 23 counterexamples.** I counted 23 affected propositions in the derivability register. `star25_not_free` gives 27 individual nonderivability assertions, since four propositions are tested at two positions.

The statement in `star25/ROUTES.md` §5 that the other letters are the universal relation, null relation, the same relation or any relation does not describe every substitution. For example, the first counterexample for ∗25·47 puts the composite relation \(R\cup w\) in the result position. It depends on the other arguments.

The theorem supports the existential counterexample claim. I would describe the remaining substitutions as those specified in `star25_not_free`, or give their full table.

**The finite-model claim.** `TRACE-COMPARISON.md` §2 now gives the qualification I requested particularly well. An application to separating models requires an interpretation of formulas into the structure, with the appropriate elementary and `Built` values and validity of the `XTrace` theorems.

The package's §§2, 5 and 7.12 still occasionally conclude directly that such structures cannot separate the calculi. Section 5 acknowledges the missing link immediately afterwards. I would make the conclusion expressly conditional wherever it occurs.

The Lean result itself is clear. Given the `PValues` laws, finitely many values and contraction on P, contraction extends to the values generated by `Built`. That inductive definition covers its base and the two quantifier constructors with their `Fam` conditions.

**Verified from**

- `71a70375`, `Research/M3/Star25Premisses.lean`, particularly lines 55–113 and 184–185, `handover/star25/{DERIVABILITY.csv,ROUTES.md,SPECIFICATION.md}`.
- `712434ce`, `Research/M2/StrengthLimits.lean`, `handover/cc-177/STRENGTH-LIMITS.md` §§1–3.
- `c28a21d7`, `Research/M2/PracticeInTrace.lean`, lines 502–521, `Research/M3/FiniteValues.lean`, lines 24–47 and 125–155, `handover/cc-189/TRACE-COMPARISON.md` §§1–2.
- `ab583db6`, package §§2, 4–5 and 7.12, and `handover/cc-190/EVIDENCE.csv` V61 and V68–V73.

### F5. Counts and provenance — resolved

| Point | Verification |
|---|---|
| Omission notices | **35** rows. The addition of five on 29 December is documented. V67 now says 35. |
| Notice of p. 272 | **N24** in both the register and the corrected page report. N21 is the p. 241 notice. |
| Inventory of ∗9·1 and ∗9·11 | **124** rows, comprising 123 for ∗9·1 and one for ∗9·11. The former include eight explicit and 115 implicit uses. |
| ∗22·95 | ∗20·6 is now correctly acknowledged as EXACT. |
| Graph README | Version **2.3** is named as operative. The audit and transcription figures for ∗23 are explicitly distinguished. |

I independently recovered the five differences between the audit and transcription-derived inheritance calculations, at ∗20·631, ∗22·391, ∗22·392, ∗23·391 and ∗23·392.

The distinction between their totals remains important.

| Population | Printed | Expanded |
|---|---:|---:|
| All 193 EXACT routes, audit | 114 | 137 |
| ∗23, 61 EXACT-ANALOGUE routes, audit | 33 | 55 |
| ∗23, same population, transcription-derived calculation | 31 | 53 |
| ∗25, 47 EXACT-ANALOGUE routes | 42 | 43 |

I also independently obtained 137 by adding only the four references named on p. 221.

**Verified from**

- `aa073c27`, `handover/omissions/{NOTICES.csv,CONVENTIONS.md}` and `handover/fidelity-standard/ROUTE-CLASSES.csv`.
- `b52f9008`, `handover/page-readings/CC-186-187-PAGE-REVIEW.md` §7.
- `712434ce`, `handover/cc-177/{STAR-9-1-USES-CORRECTED.csv,STRENGTH-LIMITS.md}` §5.
- `2b13fa6d`, `handover/cc-142-audit/ROUTE-CLASSES.csv`.
- `6aff51ee`, graph `README.md`, `GRAPH.md`, `INHERITED-FIGURES.md`, `fidelity.csv` and `edges.csv`.
- `ab583db6`, package §§2, 4–5 and `EVIDENCE.csv` V67.

## 2. Follow-up on A, C and E

### A. T5 and the seven applications

#### Condition 3 at each use — resolved

The amendment to §4.6 is good. It expressly distinguishes proving a well-typed schema from establishing the side conditions of its instantiation. It requires the register to identify the substitutions and the Lean route to implement them.

I compared all seven new `condition_3_at_this_use` entries with the source.

| Route | What I verified |
|---|---|
| ∗21·13 | The common-left pattern uses ψ, χ and the predicative witness supplied by reducibility. The existential elimination provides the required fresh name. |
| ∗21·14 | The common-right pattern uses the existential witness with ψ and χ. The implementation accounts for the orientation of the equivalences. |
| ∗23·351 | The predicate is the equivalence between membership in the complement and membership in the original relation. |
| ∗23·45 | The antecedent is fixed. The consequent changes from the conjunction to membership in the intersection. |
| ∗23·551 | The second disjunct is the same relation on both sides. |
| ∗23·59 | The antecedent changes from the disjunction to union membership. The consequent is fixed. |
| ∗23·73 | Both disjuncts are replaced according to the two hypotheses, in the original order. |

The two-variable forms bind x first, with y inside. The relation arguments are appropriately typed.

At ∗21·13–14, the freshness justification can be traced through `red_some` and `exE`. In particular, `exE` selects a name beyond the bounds of the relevant formulas using `Rich` and `top_fresh`.

One nuance is worth preserving. The existing implementations establish the two ∗21 inferences through symmetry and transitivity in their chosen orientation. The standalone `xy_10_321` and `xy_10_322` establish the corresponding schemas. The historical identification of those inferences with the quoted schemas is a comparison I support. Lean has not independently adjudicated that historical identification.

#### Three or more variables — resolved

Section 4.6 now restricts the operative rule to two variables and requires extension before applying it at higher arities, including the order of every binder.

It correctly identifies the p. 157 notice, N10, as relevant evidence still requiring an operational decision.

#### T3-01 records — resolved

All six route records, six tacit-step records and corresponding graph edges are present.

- ∗22·45, ·551 and ·59 use ∗10·11.
- ∗23·45, ·551 and ·59 use ∗11·11.

These agree with the generalization in `sm_refl`. The corresponding ∗4·2 is covered by T1.

There is a small error in package §6 row 20, which describes all six as uses of ∗10·11. The underlying records correctly distinguish the two forms.

#### Attribution of the p. 212 application — resolved

The graph README, the audit, the package and evidence V76 now correctly distinguish the original ruling concerning pp. 161 and 226 from the project's subsequent application through p. 212.

I continue to support that application. ∗21·13 and ∗21·14 remain PARTIAL on the other two grounds.

I verified seven distinct T5 edges, all in the `reading` layer, directed to actual ∗10 propositions.

**Sources verified**

- `aa073c27`, `handover/fidelity-standard/{STANDARD.md,AUDIT.md,UNNUMBERED-ANALOGUES.csv,ROUTE-CLASSES.csv,T3-RULES.csv}`, `handover/omissions/NOTICES.csv`, `Research/M3/{Analogues21,Star20Thirteen,Star20Printed,PrintedLines}.lean`.
- `2b13fa6d`, `Research/M3/{Analogues23,Star22,Star22Rest,Star23}.lean`, both `TACIT-STEPS.csv` registers, `handover/cc-167/{UNNUMBERED-ANALOGUES.csv,ROUTE-CLASSES.csv,ROUTES.md}`.
- `6aff51ee`, graph `README.md` §1 and `edges.csv`.
- `ab583db6`, package §§4 and 6 and evidence V76.

**Overall A verdict: resolved.** I retain my recommendation for the five EXACT-ANALOGUE restorations.

### C. The register, PR 185 and `Own`

#### ∗20·631 — resolved

The register now identifies ∗20·151, ∗20·01 and ∗10·121 and expressly marks all three as prose references.

The additional corrections are justified too.

- ∗20·632 records ∗10·122 in prose, with ∗20·01 separately discharged.
- ∗14·27 records ∗10·23 and accounts for ∗14·11 through `def_14_11`.

For ∗14·27, `p14_27_lines` uses `exE` and unfolds the existence expression, consistent with that division.

The new comparison in `check_fidelity_tables.py` is useful. It checks citations on concordance lines against the appropriate route fields, subject to its exclusions. It does not establish the completeness of the underlying page readings.

I retain RECONSTRUCTED for ∗20·81 and PARTIAL for ∗20·631. The distinction between constructing a counterpart of the significance argument and directly reassembling typing evidence remains defensible.

**Verified from** `aa073c27`, `handover/fidelity-standard/{AUDIT.md,CONCORDANCE.csv,ROUTE-CLASSES.csv,DISCHARGED.csv}`, `scripts/check_fidelity_tables.py`, `Research/M3/{ClassTheorems,Star14Audited,FidelityStandard,Star20AuditedC}.lean`.

#### PR 185 — resolved

The three requested corrections are present and mathematically right. See section 3 below.

#### `Own` — resolved as a matter of status

The new §6 of `PRAC-ADOPTED.md` addresses all the reservations I raised.

It acknowledges the separate bounds on constituents in `TF`, the additional patterns in `Fn`, the different restriction on ∗9·11, the limitation of `Own 0`, and the tension with the simultaneous replacement passage.

It also corrects the earlier assertion that PM do not discuss simultaneous replacement.

The distinction between a sufficient number of repetitions in PM and a least number in the chosen calculus is now explicit.

`Prac` remains the provisional working choice. `Own` is retained for comparison. I support that treatment. The historical question of exactly which functions PM allow remains open.

**Verified from** `712434ce`, `handover/cc-177/{PRAC-ADOPTED.md,STRENGTH-LIMITS.md}` and `Research/M2/{LetterMeasure,StrengthLimits}.lean`, together with `ab583db6`, package §7.9.

### E. Literature, credit and comparison

#### Unread literature — partly resolved

The revised list now accounts for the works I specifically identified in my first review.

It also distinguishes the Church extract, the partial examination of O'Leary, the Soames manuscript, works known at second hand, and the access encountered by the reviewer. Landini 2000 is presented as a research priority without the previous claim of demonstrated importance.

I accept those improvements.

There are two remaining issues.

**The list calls itself cumulative.** It is still incomplete on that description. Earlier records include, among others,

- Bernays 1926, explicitly left unread in CC-044;
- Wahl 2011, recorded as read in full;
- Urquhart 1988, read in part;
- Palmgren and Dean–Walsh, examined in part;
- Holmes's 2018 draft, examined in part in CC-120.

The list could instead be described as a selection of outstanding and newly examined literature, with the earlier registers incorporated by reference. If it remains cumulative, account for those works and identify Myhill's consistency report by title as well as date.

**Some newly reported readings cannot be verified from the supplied files.** I take the new status of Klement, Giaretta and Soames from the package. The previous register explicitly had them unread. That is a change in reported evidence, and I have no reason to reject it, but I cannot independently substantiate it.

**Verified from** `932faa58`, `handover/cc-044/LITERATURE-REVIEW.md` §§1–6, `cc-065/LITERATURE-REVIEW.md` §§1–4, `cc-090/LITERATURE-COMPARISON.md` §1 and `cc-120/LITERATURE-COMPARISON.md` §§1–2, compared with `ab583db6`, package §7.14.

#### Laan and Holmes — partly resolved

The revised comparison with Laan now explicitly identifies the two features I asked about.

1. The order immediately above the greatest argument order.
2. Recursive predicativity of the arguments.

It also identifies differences concerning propositions and the arrangement of arguments. This is the right kind of comparison.

The project definition has both conditions. `Predicative` and `PredicativeA` are mutually recursive, and the order equation is explicit.

The previous reading of Holmes 2011 supports the claim concerning predicative components. It is particularly useful that the package now gives him credit.

**I still cannot confirm the primary-source comparison with Laan 1994, or the new attribution to a December 2025 Holmes draft.** The repository evidence I found for Holmes's other draft identifies a 2018 version. The two versions should be identified separately, ideally with a bibliographical reference and the relevant passage or a short comparison record.

There is also a small precision issue with the order convention. The Lean representation permits different orders for nullary predicate types. Its *predicative* nullary predicate has order 1. That is the precise comparison to make when discussing the order of propositions.

The package appropriately disclaims priority and retains A28 as experimental. Earlier occurrences of the definition would not establish earlier occurrences of `hereditary_largest` or the project's other separate results.

**Verified from** `932faa58`, `Research/M3/{RamifiedTypes,NonHereditary}.lean`, `handover/cc-065/LITERATURE-REVIEW.md` §2, `cc-090/HISTORICAL-CALCULUS.md` §3, `cc-120/{LITERATURE-COMPARISON.md,PREDICATIVITY.md,ASSUMPTION-REGISTER.csv}`, and `ab583db6`, package §§6.11 and 7.15.

The readings of Laan and Holmes 2025 are package evidence.

#### Linsky — resolved

The correction to the substantive comparison is right.

The package recognizes the previous comparison, restores Linsky's tentative wording and confines the separation theorem to the relevant theory.

I verified again that `star13_101_not_reducibility` concerns the failure of the specified unary reducibility instance over `ThA` augmented by `Subst13`, at a function letter of order at least two.

The remaining minor issue is chronological. The phrase “since the first review” in §7.14 should identify a **rereading**, if that is what occurred. CC-044 already records the paper as read in full.

**Verified from** `932faa58`, `handover/cc-044/{LITERATURE-REVIEW.md,STAR-13-PROGRESS.md}`, `cc-090/LITERATURE-COMPARISON.md` §3, `Research/M3/Star13Models.lean`, and `ab583db6`, package §7.15.

Neither credit question changes a historical route class.

### What section 6 leaves out

The correction table is useful, but rows 14–23 are not a complete disposition of the first review.

| Earlier point | Current treatment |
|---|---|
| T5 at three or more variables | Correctly addressed in the standard and package §4, absent from the correction rows. |
| Attribution of p. 212 | Correctly addressed elsewhere, including evidence V76. |
| F3 completeness tests and prospective range of the p. 221 test | Partially addressed and not adequately reported in §6. |
| F4 qualification about the 23 counterexample instances | Addressed in §4 and PR 224, omitted from the summary of row 17. |
| F5 graph version and audit versus index counts | Addressed in the graph README, absent from the correction rows. |
| PR 185 and the sufficiency-versus-necessity point | Addressed in row 1 and §7.7. |
| Cumulative literature reconciliation and Holmes attribution | Discussed in §7.14–15, with the remaining limitations above. |

The choices in B are accounted for elsewhere in the package. I found no reason to reopen them.

## 3. PR 185 — detailed review

**Verdict: accept the mathematical correction in all three places, the CC-065 text and the changed Lean comments.**

I examined the diff from `5f04b2aa` to `932faa5883868a4c4ce70a64ff3d83aa6ee4f7b9`.

### The three requested places

| File at `932faa58` | Verdict | Reason |
|---|---|---|
| `handover/cc-090/OPEN-MATHEMATICAL-QUESTIONS.md`, Q16 | Correct | Specifies all arities and the well-formed-context hypothesis of `red_is_literal`. |
| `handover/cc-090/THEORY-HIERARCHY.md` §5 | Correct | Identifies `RedN` for function letters, and distinguishes containment from equality of theorem sets with the extra supply of names. |
| `handover/cc-120/ASSUMPTION-REGISTER.csv`, A32 | Correct | Identifies the all-arity containment result, its context hypothesis and its Lean theorem. |

The distinctions are supported by the actual theorem statements.

| Theorem | What it establishes |
|---|---|
| `red_is_literal` | Given `WFC G`, every `RedN G` axiom is a `LitComp G` axiom. |
| `strict_with_reducibility` | Given well-formedness and sufficient names of every well-formed type, strict and order comprehension with `RedN` have the same theorems. |
| `literal_is_reducibility` | Under those same context conditions, literal comprehension has exactly the theorems of order comprehension with `RedN`. |
| `general_separate` | Under its context and naming hypotheses, the weaker reducibility assumption does not supply the specified three-argument order-comprehension instance. |
| `expressions_separate` | The corresponding positive and negative results in the historical calculus. |

The ternary separation uses a name of a predicative function of four individuals. The corrected CC-065 account acknowledges this.

**Verified from** `932faa58`, `Research/M3/MatrixPredicativity.lean`, lines 343–377, `Ternary.lean`, lines 104–134, `Symmetry.lean`, lines 58–67, `DerivationKit.lean` and `Reducibility.lean`.

### CC-065 and the Lean comments

I compared the entire `handover/cc-065` directory and `Research/M3/MatrixPredicativity.lean` between `838ead7e` and `932faa58`. They are identical.

The wording therefore preserves the correction I previously accepted in PR 184.

The Lean changes are three comment-line replacements. The comments correctly specify every arity. It would be helpful for the header summary to mention the context hypotheses too, although the theorem statements and detailed exposition already make them explicit.

One inherited sentence in `CC-065-HANDOVER.md` says the separation is in PR 185 and “not on this branch”. That was true of the PR 184 handover. On the PR 185 head it is historical wording. `cc-120/CORRECTIONS.md` explicitly explains this, which is sufficient for a preserved handover.

### What else the diff changes

There are **12 changed files, 61 insertions and 24 deletions**.

| Group | Files |
|---|---:|
| Lean comments | 1 |
| CC-065 handover texts | 3 |
| CC-090 handover texts | 3 |
| CC-120 assumption register and corrections | 2 |
| Checksum manifests | 3 |

Beyond the three requested places and the CC-065 carry-over, the substantive changes are appropriate.

- `cc-090/CC-090-HANDOVER.md` removes the claim that all arities have been shown necessary.
- `cc-120/CORRECTIONS.md` documents the corrections and expressly distinguishes sufficiency from necessity.
- The checksum manifests were updated. I recalculated all 50 entries across the three manifests. All matched.

There are **no changes to executable Lean code, theorem statements, definitions, proofs, axiom declarations, tests, workflows or build configuration** in this diff.

The stronger result is sufficient. The specified weaker assumption fails. The universal claim that no other weaker system could suffice has correctly been withdrawn.

## 4. New or remaining errors and inconsistencies

These are in descending order of importance.

### 4.1. The expanded source lists disagree on 57 routes

**Highest priority for the next dependency calculation.**

The substituted records are correct, as established in F1. A different issue arises in the ordinary expanded reading.

I compared the PARTIAL sources in the audit field `inherits_with_omitted` with `partial_behind_it_with_omitted` in `impact-routes.csv`.

| Section | Differences at the previous graph | Differences now |
|---|---:|---:|
| ∗23 | 22 | 22 |
| ∗25 | 30 | 35 |
| Total | 52 | **57** |

In all 57 current cases, the graph has two additional PARTIAL sources, ∗21·13 and ∗21·14.

The five new differences are precisely ∗25·14, ·15, ·45, ·47 and ·481, whose missing T4.1 edges were restored.

For example, at ∗25·14:

| Calculation | PARTIAL sources |
|---|---|
| Audit, printed route with omissions | ∗20·13, ∗20·14 |
| Graph impact, printed route with omissions | ∗20·13, ∗20·14, ∗21·13, ∗21·14 |
| Audit, substituted route with omissions | ∗20·14, ∗21·13, ∗21·14 |

I identified the cause by independently changing the traversal in memory.

The audit's ordinary expanded results are reproduced by following the printed model and its omissions. The graph follows the model and also adds the relation route's own transferred omissions.

For example, the restored ∗25·14 → ∗21·43 edge leads through ∗21·15 to ∗21·13 and ∗21·14.

Both calculations are intelligible, and every affected inherited class remains PARTIAL. The four headline counterfactuals and the reported population totals survive.

**The problem is that the two calculations are described as if they give the same dependency record.** They give the same classes here, but different sources.

I recommend keeping the following three readings explicitly distinct.

1. Printed model with its authorized omissions.
2. Substituted demonstration with its authorized omissions.
3. The combined graph used for impact analysis, if the project wishes to retain it.

Alternatively, choose one definition for each common field and regenerate the records consistently. The test should compare the deciding sources under matching definitions.

**Verified from** `6aff51ee`, `Research/Dependencies/graph/{build_graph.py,impact.py,impact-routes.csv,sensitivity-pairs.csv,INHERITED-FIGURES.md}`, compared with `98b96c2`, `2b13fa6d`, `handover/cc-167/ROUTE-CLASSES.csv`, and `71a70375`, `handover/star25/{INHERITED-FIDELITY.csv,ROUTE-CLASSES.csv,T4-STEPS.csv}`.

### 4.2. The new substituted-inheritance check is described too broadly

`build_graph.py` lines 654–669 check only the ordinary substituted fields.

I tested the function against the five route tables loaded into memory.

| Input | Result |
|---|---|
| Current registers | No differences reported |
| Deliberately incorrect expanded substituted class and sources at ∗25·104 | No differences reported |
| Deliberately incorrect ordinary substituted class at ∗25·104 | Error detected at ∗25·104 |

The first two results are enough to show the limitation.

This matters because **26 routes have different ordinary and expanded substituted classes**, 24 in ∗23 and two in ∗25. The expanded calculation is not redundant.

The function also does not check the separate `INHERITED-FIDELITY.csv` against the combined register. I checked that agreement independently for ∗25.

The description in package §6.19, evidence V80 and the graph README should either specify the current scope or be backed by a wider check.

**Sources:** `6aff51ee`, graph `build_graph.py` and `README.md`; `ab583db6`, package §6.19 and `EVIDENCE.csv` V80.

### 4.3. The completeness regression test is weaker than its name

The test `test_every_step_of_the_audits_has_its_edge` can pass when individual expected edges have disappeared, as my two in-memory examples in F3 show.

The present data pass the stronger independent comparison. This is a weakness in the protection against future regressions.

**Source:** `6aff51ee`, `Tests/test_dependency_graph.py`, lines 320–333.

### 4.4. The status of the coordinator's decisions is described inconsistently

The package preserves the four choices as provisional and explicitly distinguishes my support from Jack's approval. That is appropriate.

The revised standard removes “provisional” from the §4.7 heading and describes the rule as provisional until Codex had checked it. The audit also calls the question about ∗20·81 and ∗20·631 closed.

My first review supported those recommendations. It did not exercise Jack's authority.

I would retain an explicit distinction between:

- the coordinator's decision under the authority Jack delegated;
- the reviewer's concurrence;
- any subsequent final adoption by Jack.

This is a matter of decision history. I have no new mathematical objection to §4.7 or the classifications involved.

**Sources:** `aa073c27`, `handover/fidelity-standard/{STANDARD.md, AUDIT.md}` §§4.7, 10 and 12–13 as applicable, compared with `ab583db6`, package §§6–7.

### 4.5. Some new summary wording is inaccurate

The main qualifications are discussed in F4. There are a few further editorial discrepancies.

- **Package §6.20** calls the six T3-01 steps uses of ∗10·11. Three are the two-variable ∗11·11.
- **Package §3** says three files of PR 221 are counted again in PR 226. I found four identical non-shared files counted again, including `Research/M2/StrengthLimits.lean` and the three files under `handover/cc-177/`. The totals of 130 changes, 106 distinct paths and 42 new files are nevertheless right.
- **The ∗22 audit §7** still asks for review of 14 PM tacit steps. The current table has 19 PM steps and 11 Lean-only steps. Section 3 records the succession from 14 to 16 to 19 correctly.
- **The graph README's opening layer table** omits `star25/` in its enumeration of the audit sources for the `reading` layer.
- **The literature chronology and completeness** need the adjustments described in E.

**Sources:** `ab583db6`, package §§3 and 6 and `CHANGED-FILES.csv`; `712434ce` and `c28a21d7`, the four repeated files; `2b13fa6d`, `handover/cc-142-audit/{AUDIT.md,TACIT-STEPS.csv}`; `6aff51ee`, graph `README.md`.

### 4.6. The inventory script still hard-codes the old PR 185 head for evidence

The new `ROUNDS` entry identifies `932faa58` correctly. However, `evidence()` constructs the map of heads and then overrides PR 185 with `5f04b2aa`.

This preserves the earlier CC-170 evidence record, which cites the earlier commit. It would reject a new evidence row referring to PR 185's corrected head.

There is no current CC-190 evidence row exposing this problem, and the inventory check passed. The appropriate longer-term solution is to associate evidence with its checkpoint or explicitly permitted commit history.

**Source:** `ab583db6`, `scripts/round_inventory.py`, lines 56 and 119–128, and `handover/cc-170/EVIDENCE.csv` V02.

## 5. Is a provisional start on ∗30 justified?

**Yes.**

I would now distinguish permission to begin the provisional mathematical and page-comparison work from treating the dependency infrastructure as finished.

The earlier dependency errors that affected substituted classes and sensitivity figures have been repaired. The remaining discrepancies concern which sources are being reported under which reading. They do not presently alter any route class.

### The six conditions from my first review

| Condition | Present status | Requirement going forward |
|---|---|---|
| **1. Correct the dependency problems and check the regenerated graph against the audits.** | **Substantially met.** The original calculation errors are corrected and independently reproduced. The 57 expanded source differences remain to be reconciled. | Settle and document the distinct readings before calculating ∗30 inheritance. Extend the automated checks. |
| **2. Maintain four separate records.** | **Met through ∗25.** | Continue the same separation at ∗30, including where one proof gives several different historical or mathematical answers. |
| **3. Begin from ∗30's printed demonstrations.** | **Recorded, awaiting implementation.** | Examine each demonstration and its citations on their own evidence. The general analogies of pp. 226 and 241 do not supply authority for ∗30. |
| **4. Keep p. 221 to its four named propositions.** | **Met in the operative standard.** | ∗22·33, ·34, ·35 and ∗20·43 only. An omitted ∗23·33, ·34 or ·35 needs separate authority or a lower class. |
| **5. Register later notices prospectively.** | **Met at the evidence-register level.** | Implement the precise permissions before reaching their respective places, including tests of their boundaries. |
| **6. Carry unresolved questions and assumptions forward.** | **Met in substance.** | Preserve the qualifications on ∗1–∗13, experimental calculi, the remaining derivability questions, single-reader page evidence and incomplete literature comparisons. |

For condition 5, the relevant records are particularly clear.

- **N22, p. 257**, applies after ∗32·133 to ∗20·57, with PM's qualification “in general”.
- **N24, p. 272**, applies from the specified place before ∗34·3 to the stated endings of equality proofs, with the corresponding treatment of classes.

Neither supplies retrospective authority for a missing reference in ∗30.

### What must come first

I would recommend the following sequence to Jack.

1. Jack decides whether to authorize the provisional start.
2. The project begins the ∗30 statement inventory, page comparison and Lean work, maintaining the four records.
3. Before producing its inherited-fidelity results, reconcile the expanded source-list definitions and complete the corresponding checks.
4. Before applying either later notice, implement and test its exact scope.

I would not require settlement of `Own`, acquisition of the entire outstanding literature, a resolution of the unrestricted ∗25·37 problem, or completion of the ∗1–∗13 historical audits as prerequisites to beginning ∗30.

**Verified from** `71a70375`, `handover/star25/{STATEMENT-FIDELITY.csv,LOCAL-FIDELITY.csv,INHERITED-FIDELITY.csv,DERIVABILITY.csv,ROUTES.md,SPECIFICATION.md}`; `aa073c27`, `handover/fidelity-standard/STANDARD.md` §§4.5–4.6 and `handover/omissions/{NOTICES.csv,CONVENTIONS.md}`; `ab583db6`, package §7.

## 6. Verification boundary

### What I verified personally

I checked the pinned files using Git, compared the relevant old and new commits, inspected the selected Lean definitions and proof bodies, and performed separate read-only calculations over the committed CSV records.

The principal independently reproduced figures are:

| Check | Result |
|---|---:|
| Audited routes | 434 |
| EXACT | 193 |
| EXACT-ANALOGUE | 129 |
| RECONSTRUCTED | 20 |
| PARTIAL | 91 |
| UNRESOLVED | 1 |
| Substituted routes checked under both readings | 142 |
| T5 edges | 7 |
| ∗25 statement entries | 73 |
| ∗25 propositions as printed / author-corrected | 68 / 2 |
| New theorem inventory entries | 210 |
| Changed-file entries / distinct paths / new files | 130 / 106 / 42 |
| Current recorded successful CI jobs | 37 |
| PR 185 checksum entries verified | 50 |

I also ran the following read-only checks against the checkout.

```sh
python3 -B scripts/round_inventory.py --check
python3 -B -m unittest Tests.test_dependency_graph.Importing Tests.test_dependency_graph.Committed
```

The inventory check returned successfully. All 17 selected tests passed. I verified that the graph and test files used in the checkout agree with `6aff51ee`.

The independent traversal and the deliberately altered test inputs were in memory only.

### What I took from the package

- The readings of PM's original pages and the errata.
- The newly reported literature examinations.
- The reading of Laan's Definition 8.2 and the December 2025 Holmes draft.
- The reported compilation of 213 modules and successful comparison of 4,781 axiom reports.
- The live execution and outcome of GitHub workflows. I verified the committed CI inventory records.

### What I did not open or run

- Original PM scans, separate errata images, McMaster proofs, external literature or private research notes.
- GitHub, live CI, or the Principia platform.
- Lean, Lake, compilation, the axiom extractor, graph assembly or a complete graph rebuild.
- The complete repository test suite. My selected Python checks ran with the available Python 3.9.6, below the package's specified Python 3.10 minimum for its full verification procedure.
- Every proof body among the 210 new theorems or every earlier historical demonstration.

The environment emitted cache-creation warnings from the Git and Python launchers under its read-only restrictions. The reported checks completed successfully.

No files were changed. Nothing was pushed, merged, commented on or published.

---

**Overall judgement:** the corrected package is materially stronger. The five T5 restorations stand, the PR 185 correction is sound, and the original numerical errors have been repaired. The most important remaining task is to define consistently what the expanded dependency records follow and to test that definition at the level of individual sources. I support a controlled start on ∗30 with that work carried forward explicitly.
