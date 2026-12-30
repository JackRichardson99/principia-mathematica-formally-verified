# Review for Jack — ∗35 and the dependency graph

**My main finding is that the first applications of the p. 272 notice are defensible.** I accept all nine proposed EXACT endings and all seven proposed EXACT-ANALOGUE endings, including the two equations apiece at ·16 and ·17. I also agree with retaining the six UNRESOLVED routes.

I would retain the provisional local totals of **20 EXACT, 13 EXACT-ANALOGUE, 58 PARTIAL and 6 UNRESOLVED**. There are, however, corrections to make before treating the audit and its graph as complete.

The most important are these.

1. **The N24 checker accepts descriptions in the hypothesis**, contrary to the present standard. I reproduced this through the evidence-table-to-verdict path, including the actual mathematical form of ∗35·48. The submitted classifications correctly refuse this permission.
2. **The alternative inheritance calculation for ·101–·103 omits a dependency.** If those three receive the proof of ·1, they acquire ∗21·3 as an ancestor. The published alternative figures then need changing.
3. **Several PARTIAL routes have incomplete accounts of what is missing**, especially ·15, ·18, ·75, ·9 and ·92. Some of these omissions also escape the graph's assessment of which repairs would suffice.
4. The analogy calculations reproduce under the project's present graph convention. That convention continues to omit some actual dependencies of the corresponding demonstrations.
5. The statements about the use of definition ·05 and the parameter names in two premise theorems require small corrections.

I support a provisional start on ∗36 under the conditions in §8.

This is a review for Jack. The coordinator's decisions remain decisions under delegated authority. I am not approving anything on Jack's behalf.

## Sources and extent of verification

I use these abbreviations throughout.

| Reference | Commit | Material |
|---|---|---|
| S35 | `c3a4752e` | `Research/M3/Star35.lean`, `Star35Kit.lean`, `Star35Premisses.lean`, and `handover/star35/` |
| S34 | `28a7c3d4` | Correction diff from `7ae853e2` and corrected ∗34 records |
| G35 | `22a82515` | `Research/Dependencies/graph/`, including its Python code, registers, generated edges and notice records |
| G34 | `92a10a13` | Graph correction diff from `33bdfef3`, including the regression tests |
| Standard | `b70a543d` | `handover/fidelity-standard/STANDARD.md` and `handover/omissions/NOTICES.csv` |
| Package | `01757044` | Tenth edition of `handover/cc-190/CC-190-REVIEW-PACKAGE.md` |

**Independent checks.** I read the public transcription of pp. 278–290 and its Volume I errata, compared the new Lean statements and relevant proof executions with the registers, recomputed the inheritance readings, compared the generated reading edges, and exercised the changed graph code in memory. I read the other commits through `git show`.

**Limits.** I did not see the page images, the independent copy of the 1912 corrections, or the results of the outstanding GitHub checks. I did not run Lean, Lake, the complete test suite, the axiom checker or the file-generating graph build. Successful elaboration, the reported axiom distribution and the page-image readings remain project results.

Nothing was changed, pushed, commented on, merged or published.

---

## 1. Findings of the ∗34 review

| Previous finding | Verdict |
|---|---|
| ∗34·83, erroneous ∗20·59 | **Resolved.** Both ∗20·57 transfers remain, the false ∗20·59 edge is gone, and the Lean-only transport has its own record. |
| ∗34·63, missing printed breve expression | **Resolved.** The revised Lean proof passes through the two breves and then reaches the descriptive expressions. ∗31·11 is recorded as wanting. |
| ∗34·4, missing existential introduction | **Resolved.** T3-05 and the edge to ∗10·24 are present. |
| ∗34·51, existential exchange through the cited universal rule | **Resolved.** The duality explanation and T3-07 record are supplied. |
| ∗34·28, incomplete account of the permutation | **Resolved.** The successive permutations and the alternative generalization order are explained. |
| ∗34·302, missing demonstration dot | **Resolved.** Entered among the emendations. |
| ∗34·34, conjectural ∗10·14 and transcription's lost product bars | **Resolved.** The alternative execution is retained and the transcription difference is documented. |
| Qualifications on ∗34 derivability | **Resolved.** The joint premises and scope of the negative theorem are distinguished. |
| Package's 114/137 figures | **Resolved.** Row 42 distinguishes the figures through ∗25 from the agreement through ∗32. |
| Corrected ∗33 N22 alternative counts | **Resolved.** The Standard now gives the subsequent figures including UNRESOLVED. |
| Earlier malformed abstract examples under N24 | **Resolved for those examples.** The new grammar and regression cases reject them. A different defect remains, discussed in §6. |
| Independent accounting for prose references | **Resolved for the identified defect.** The former mutation at ∗34·26 now fails. The coverage limits remain important. |
| Worst-case complexity claim for `best_sets` | **Resolved.** The qualification is present. |
| Independent page-image reading and outstanding checks | **Not independently resolved by this review.** The reported further reading was by Claude. I had access to the transcription. |

I verified the changed ∗34 source, the corresponding structured register entries, the corrected graph edges and the relevant changes to the Standard and Package.

**Sources:** S34, `Star34.lean`, `ROUTES.md` §§3, 5, 9, `SPECIFICATION.md`, `TACIT-STEPS.csv`, `T4-STEPS.csv`, `EXCHANGES.csv`, `ROUTE-CLASSES.csv`; G34, `edges.csv`, `build_graph.py`, `inherited.py`, `impact.py`, `Tests/test_dependency_graph.py`; Standard §4.8; Package §6, rows 42, 45 and 46.

---

## 2. ∗35

### 2.1. The six conditions

| Condition from my preceding §7 | Verdict | Reason |
|---|---|---|
| 1. Correct the historical records of ∗34 | **Met** | The identified corrections are present. |
| 2. Regenerate and check the affected graph records | **Met for ∗34** | The corrected edges and inherited readings agree with the revised audits. |
| 3. Preserve narrow N22 | **Met** | No additional general permission has been adopted. The ∗35 exceptions are presented separately. |
| 4. Control the first use of N24 | **Partly met** | The proposed uses have individual evidence and await review. The checker does not enforce the entire adopted restriction. |
| 5. Strengthen independent review of prose models | **Met for the requested cases** | `prose_references` catches the defect previously demonstrated. See §6 for its limits. |
| 6. Retain mathematical qualifications and obtain independent verification | **Partly met** | The mathematical qualifications are substantially preserved. The second image reading and the outstanding checks do not supply independent verification here. |

### 2.2. Definitions and statements

**Verdict — the eight definitions are correctly understood, and I found no proposition requiring a change to its mathematical conclusion.**

There are seven mathematical definitions or definitional equations represented together in Lean and one rule about the interpretation of brackets.

| Definition | Reading verified |
|---|---|
| ∗35·01 | Restrict the first argument of \(R\) to α. |
| ∗35·02 | Restrict the second argument to β. |
| ∗35·03 | Define the two-sided restriction directly by its three conjuncts. |
| ∗35·04 | Define the relation α↑β by independent membership in α and β. |
| ∗35·05 | Interpret the descriptive expression preceding ↑ as its first operand. |
| ∗35·24 | Group the first restriction before taking the relative product. |
| ∗35·25 | Apply the final restriction to the relative product. |
| ∗35·27 | Group the initial restriction and product before the final restriction. |

Two matters deserve particular attention.

**First, ·03 is a direct definition.** The identity with successive restrictions is proved subsequently at ·21. The separate `bim` implementation preserves this distinction.

**Second, ·05 is used in ∗35.** The opening comment in `Star35.lean`, `SPECIFICATION.md` §2 and the statement register call it unused in the number. At ·881 the expression `DʻR↑β` requires exactly its reading as `(DʻR)↑β`. The Lean expression `upD` has the right interpretation. The claim of non-use should be corrected. There is no need to invent a theorem for a punctuation convention.

I also accept the principal scope and type decisions:

- The restricted relations are abstracts. Their constituent descriptive expressions retain their own scopes.
- The left and right restrictions use the corresponding argument types. The types need not agree.
- Relative products allow a third type for the intermediate argument.
- The square and field propositions have the stated homogeneity requirements.
- At ·7 and ·71 the two descriptions and the inner use of equality are appropriately distinguished.
- At ·93–·942 the homogeneous relation used to realize a given class is α↑α. The qualification to this homogeneous construction should remain explicit. It establishes the reported instances without establishing that the more general heterogeneous formulation is unavailable.
- The change in the placement of negation relative to a description at ·94–·942 is substantive.

I compared the statement register with the 97 `p35_…` declarations. The seven-term sequence of equalities at ·26, the two conditional conclusions at ·89 and the field component at ·9 are represented in Lean.

The statement at ·89 agrees with the corrected public transcription. The proposed correction in the demonstration of ·9 is justified by the two cited propositions and the second case of the demonstration.

**Sources verified:** S35, `Star35Kit.lean:35–51`, `Star35.lean`, particularly `star35_01`, `star35_24`, `p35_26`, `p35_7`, `p35_71`, `p35_89`, `p35_9` and `p35_93`–`p35_942`; `STATEMENT-FIDELITY.csv`, `SPECIFICATION.md` §§1–4; [public transcription, pp. 278–290](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 2.3. All 97 routes

I reproduce the inventory of 38 demonstrations, 24 reference-only routes, 29 directed analogous proofs and six propositions with no printed direction.

The following table gives my assessment. I have included the additional operative omissions I found.

**Key**

- **E** = EXACT, **A** = EXACT-ANALOGUE, **P** = PARTIAL, **U** = UNRESOLVED.
- **Q1–Q9** denote T3-01 through T3-09. These cover generalization, conditional generalization, instantiation, existential elimination and introduction, followed by the four permitted transports through universal and existential quantifiers.
- **N** denotes ∗11·11 and ∗21·43 under p. 272.
- **C** denotes ∗20·43 under p. 221.
- **L** denotes an operation in the Lean execution alone.
- A bare proposition number in the last column is a substantive uncited requirement. The leading ∗ is omitted for compactness.

Ordinary T1 propositional reasoning and T2 definitional expansion are understood throughout where applicable. A dash means that I found no further operative omission beyond those rules and the printed references. For U routes, the mathematical reconstruction is identified separately.

| ∗35 | Class | Permitted or Lean-only steps | Additional requirements or verdict |
|---|---|---|---|
| ·1 | E | T2 | 21·3 with ·01. |
| ·101 | U | — | Conjectural 21·3 with ·02. |
| ·102 | U | — | Conjectural 21·3 with ·03. |
| ·103 | U | — | Conjectural 21·3 with ·04. |
| ·11 | E | N | Accept the ending. |
| ·12 | E | N | Accept the ending. |
| ·13 | E | N | Accept the ending. |
| ·14 | A | N | Corresponding proof of ·13. |
| ·15 | P | Q7 (L) | 21·22, 23·51, 23·52, and substitution inside intersections, 23·481. |
| ·16 | A | N twice | Two corresponding pointwise proofs from ·13. |
| ·17 | A | N twice | As ·16, using ·101. |
| ·18 | P | Q7 (L) | 21·22, 23·5, 23·51, 23·52, 23·481. |
| ·21 | P | Q1 | 21·43. Lean additionally joins the equalities by 21·23. |
| ·22 | E | Q9, N | 10·35 expressly supplies the scope movement. |
| ·23 | A | Q9, N | Corresponding proof of ·22. |
| ·26 | P | Q9, Q1, Q7 (L) | 21·22, 21·43, and replacement of equal relations under the two restriction operators. |
| ·31 | E | N | Accept the ending. |
| ·32 | A | N | Corresponding proof of ·31. |
| ·33 | A | N | Corresponding proof of ·31 using the two-sided restriction. |
| ·34 | A | N | Corresponding proof of ·31 on the other argument. |
| ·35 | P | Q1 | 21·43. Description occurs inside the right-hand abstract. |
| ·351 | P | Q1 | 21·43, as ·35. |
| ·352 | P | Q1 | 21·43, as ·35. |
| ·354 | E | Q9 twice, N | The last printed line supplies the brackets. |
| ·41 | P | Q1 | 21·43, 23·34. |
| ·412 | P | Q1 | 21·43, 23·34. |
| ·413 | P | Q1 | 21·43, 23·34, used for the successive unions. |
| ·42 | P | Q1 | 21·43. No printed ending. |
| ·421 | P | Q1 | 21·43. |
| ·422 | P | Q1 | 21·43. |
| ·43 | E | Q3, Q2 | Inclusion follows by instantiation and conditional generalization. |
| ·431 | A | Q3, Q2 | As ·43. |
| ·432 | A | Q3 on both inclusions, Q2 | As ·43. |
| ·44 | E | Q1 | Generalize the pointwise implication. |
| ·441 | A | Q1 | As ·44. |
| ·442 | A | Q1 | As ·44. |
| ·451 | P | Q3, Q2 | 21·43. The ending has reversed sides and a descriptive hypothesis. |
| ·452 | P | Q3, Q2 | 21·43, as ·451. |
| ·453 | P | Q3, Q2 | 21·43, as ·451. |
| ·454 | P | Q3, Q2 | 21·43, as ·451. |
| ·46 | E | Q3, Q2 | The printed implication and Fact suffice. |
| ·461 | A | Q3, Q2 | Nearest demonstrated model ·46. |
| ·462 | A | Q3, Q2 | Nearest demonstrated model ·46. |
| ·471 | E | Q8 twice, Q9 | Accept the cited argument at the intersection abstract. |
| ·472 | U | — | Conjectural adaptation of ·471 to the other factor. |
| ·473 | U | — | Conjectural adaptation of ·471 to two restrictions. |
| ·474 | U | — | Conjectural adaptation of ·471 to the other product. |
| ·48 | P | Q6 three times, Q1, Q2 | 21·43 under the current restriction on hypotheses. |
| ·481 | P | Q6, Q1, Q2 | 21·43, as ·48. |
| ·51 | P | Q1 | 21·43, 21·57. |
| ·52 | P | Q1 | 21·43, 21·57. |
| ·53 | P | Q1 | 21·43, 21·57. |
| ·61 | P | Q9, Q1, C | 20·57. |
| ·62 | P | Q6 (L) | 20·22, 20·57. |
| ·63 | P | Q6 (L) | 20·22, 20·57, 22·51, 30·37 or its corresponding instance. |
| ·64 | P | Q9, Q1, C | 20·57. |
| ·641 | P | Q6 (L) | 20·22, 20·57. |
| ·642 | P | Q6 (L) | 20·22, 20·57. |
| ·643 | P | — | 21·22, 25·36. |
| ·644 | P | — | 21·22, 25·36. |
| ·65 | P | Q6 (L) | 20·22, 20·57. |
| ·66 | P | Q6 (L) | 20·22, 20·57, 22·51, 30·37 or its corresponding instance. |
| ·671 | P | Q9 four times, Q1, C | 20·57. Exchange expressly cited by 11·23. |
| ·672 | P | Q9 four times, Q1, C | 20·57. Corresponding 11·23 from ·671. |
| ·68 | P | Q6 (L) | 20·57, 22·43, 30·37 or its corresponding instance. |
| ·7 | P | Q2, 22·33 under p. 221 | 20·57, 20·59. |
| ·71 | P | Q6 three times, Q9, 22·33 and 22·34 under p. 221 | 20·57, 20·59. |
| ·75 | P | Q7 (L) | 20·22, 20·57, 21·21, 21·22, 22·51, 24·23, and replacement in inclusion, 23·54. |
| ·76 | P | Q1 | 21·21, 21·22, 21·43. The three numbered lines are joined. |
| ·81 | E | — | ·1 and 25·104 suffice. |
| ·812 | E | — | ·101 and 25·104 suffice. |
| ·82 | E | N | Accept the ending. |
| ·822 | E | N | Accept the ending. |
| ·83 | P | Q3, Q2, Q6 twice | Retain 20·57 on the recorded use of 22·46. See below concerning 11·391. |
| ·831 | E | N | Accept the ending after the cited propositional and complement operations. |
| ·832 | P | — | 21·22, 23·551, 23·57, 23·83. |
| ·834 | P | N | 23·33 still wanting at the initial intersection. |
| ·84 | P | Q1 | 21·43, 21·57. |
| ·85 | P | Q2, C | 20·57. The second citation of 10·35 is idle in this execution. |
| ·86 | P | Q2, C | 20·57, as ·85. |
| ·87 | E | Q9, T2 | 25·03 supplies the relational nonemptiness definition. |
| ·88 | E | T2 | The four printed references suffice. |
| ·881 | P | Q9 twice, Q3, Q2 twice, T2 at ·05 | 21·43. Description in the proposed equality and hypothesis. |
| ·882 | P | Corresponding Q9, Q3, Q2 | 21·43, as ·881. |
| ·89 | P | Q9 twice, Q2 twice, T2 | 21·43, 25·15. Accept the authors' correction. |
| ·891 | P | T2 | 21·21, 24·51. Lean takes the alternative through ·87 and 25·51. |
| ·892 | E | T1, T2 | The indicated substitution and excluded middle suffice. |
| ·895 | P | T2 | 21·22, 34·27, 34·28. |
| ·9 | P | T1 | 20·22, 20·57, 22·56, 25·51, 33·16, and the equality transfer to domains. Correct the repeated D. |
| ·91 | E | Q7 | 33·352 supplies the field equivalence. |
| ·92 | P | Q4 | 20·57, 30·37 or its corresponding instance, and 23·55. |
| ·93 | P | — | 20·22, 20·57, 20·59. |
| ·931 | P | — | 20·22, 20·57, 20·59. |
| ·932 | P | — | 20·57, 20·59. The final component of ·9 is already the required identity. |
| ·94 | P | Q7, T2 | 14·32, 33·12. |
| ·941 | P | Q7, T2 | 14·32, 33·121. |
| ·942 | P | Q7, T2 | 14·32, 33·122. |

**Sources verified:** S35, `Star35.lean`, `Star35Kit.lean`, `LOCAL-FIDELITY.csv`, `CONCORDANCE.csv`, `TACIT-STEPS.csv`, `T4-STEPS.csv`, `EXCHANGES.csv`, `P272-ENDINGS.csv`; Standard §§4–6; [public transcription of ∗35](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 2.4. Corrections and qualifications to the route records

#### A. ∗35·15 and ·18

The recorded commutation, association and joining operations do not exhaust the mathematical work.

The first step of ·15 replaces each factor in an intersection by the equal relation furnished by ·11. The subsequent step does the corresponding thing with ·13 and ·14. PM have an appropriate substitution theorem, ∗23·481. Together with commutation it handles both arguments.

The Lean proof uses the pointwise version of this operation through `eqF`, `fcap` and `mkF`. The use of Q7 in that implementation is reasonable. It does not explain away the historical permission to replace equals within the intersection.

Add the missing substitution requirement to ·15 and its directed counterpart ·18.

**Sources:** S35, `Star35.lean:91–123`, `LOCAL-FIDELITY.csv` at ·15 and ·18; [public transcription, ∗23·481](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

#### B. ∗35·75 and ·92

The earlier propositions of ∗23 provide more precise names for two operations here.

- At ·75, an equality supplied by ·21 is used to replace the left operand of an inclusion. This is the operation of ∗23·54.
- At ·92, the inference from \(P=\alpha↑\alpha\) to the equivalence between the two inclusions with left operand \(R\) is precisely ∗23·55.

The audit already describes the latter in prose. The dependency should be numbered.

The Lean proof at ·92 supplies a separate implementation using extensionality and the two directions of implication. That mathematical implementation is sound.

**Sources:** S35, `Star35.lean:570–580, 969–986`, `LOCAL-FIDELITY.csv`; [public transcription, ∗23·54 and ·55](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

#### C. ∗35·9

The proof requires an additional operation in the empty case.

Having obtained \(\alpha↑\alpha=\dot\Lambda\), the demonstration appeals to ∗33·29, which says something about the domains of the empty relation. To obtain the corresponding assertions about the domains of \(\alpha↑\alpha\), equality must be carried into the domain expressions.

The Lean source actually performs this operation through `domEq`. Its comment at line 904 identifies an uncited identity rule.

Record this requirement in the same manner as the corresponding use of ∗30·37 or its analogue at ·63, ·66, ·68 and ·92. Retain the distinction between that historical requirement and the Lean implementation through the more general identity principle.

The missing field argument and the correction of the repeated D are already identified correctly.

**Sources:** S35, `Star35.lean:902–930`, `CONCORDANCE.csv`, `LOCAL-FIDELITY.csv` at ·9; S34, `handover/star33/STATEMENT-FIDELITY.csv` at ∗33·29.

#### D. ∗35·83

I would retain PARTIAL, although there is a good mathematical case for avoiding the alleged ∗20·57 requirement.

PM cite ∗22·46 at the two descriptive expressions. On the project's present application of the fidelity standard, that is an assertion of a class property at a description without a cited identity. It is consistent to retain ∗20·57 on that interpretation.

There is a direct mathematical execution through the definition of inclusion and instantiation. `Is.leK_at` does exactly this. It requires no new existence assumption and provides the strongest argument for treating the operation as harmless.

There is a further issue in the reverse direction. The two consequences used before ∗33·35 and ·351 amount jointly to the appropriate direction of ∗11·391. The Lean source itself mentions that proposition. The record instead supplies two transports of implication using Q6.

I would distinguish the two individual projections from an application of the full theorem joining or parting universally quantified conjunctions. Each projection can be justified by Q6 and a propositional implication. The audit should exhibit that account explicitly, since §4.1 excludes an uncited parting operation. If the full ∗11·391 is intended, it is an additional gap.

My recommended classification on the submitted historical execution remains P. The proposed promotion using the wider N22 reading presupposes acceptance of those separate projections.

**Sources:** S35, `Star35.lean:582–590`, `Star35Kit.lean:161–164`, `TACIT-STEPS.csv`, `CONCORDANCE.csv`; S34, ∗33·352's concordance; Standard §§4.1, 4.8; [public transcription, ∗11·391 and ∗22·46](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

#### E. Smaller implementation distinctions

- At ·16 and ·17 the concordance carries over ∗22·33 from the model. The executions no longer require an intersection of two restricting classes. Mark that reference as disappearing in the specialization.
- At ·21 the distinction between joining the pointwise equivalences first and Lean's `eq3` is appropriate. Preserve it.
- At ·89 the use of `p24_5` in Lean is compatible with the definitional explanation of nonemptiness. Make the implementation-only use explicit.
- At ·94–·942 the Lean proof uses `n10_252` twice, in addition to the substantial description-scope argument. This is compatible with the historical explanation by definition and Transp. Record that execution separately.
- At ·48 and ·481 the Lean proofs compress the intermediate general propositions into a pointwise argument under existential transport. The concordance should avoid implying that all those intermediate universal lines have individually been proved as standalone Lean results.

These changes do not alter local classes.

### 2.5. Inherited classes

**Verdict — verified on the project's four stated graph readings.**

I recomputed the readings across 747 audited routes. The inherited-class and deciding-source comparisons passed. I also compared the ∗35 entries in `inheritance-readings.csv` with the recomputation and found no differences.

| Local class | Inherit U | Inherit P, printed | Inherit A, printed | Inherit P, with omissions | Inherit A, with omissions | No classified ancestor |
|---|---:|---:|---:|---:|---:|---:|
| E, 20 | 12 | 2 | 6 | 3 | 5 | 0 |
| A, 13 | 3 | 3 | 7 | 4 | 6 | 0 |
| P, 58 | 38 | 20 | 0 | 20 | 0 | 0 |
| U, 6 | 0 | 0 | 0 | 0 | 0 | 6 |

The two substituted readings give the same classes as their respective unsubstituted readings. I verified the deciding sources as well.

The 12 EXACT routes inheriting UNRESOLVED are:

·11, ·12, ·31, ·354, ·812, ·82, ·822, ·831, ·87, ·88, ·892 and ·91.

The 53 inherited UNRESOLVED results come from ·101, ·102 or ·103. Individually those propositions occur among the deciding ancestors of 26, 15 and 26 routes respectively, with overlap.

Following announced omissions changes ·22 and ·23 from inherited EXACT-ANALOGUE to inherited PARTIAL. The additional ∗21·43 dependency explains both changes.

Across the project I reproduce:

| Measure | Printed | With omissions |
|---|---:|---:|
| EXACT routes inheriting PARTIAL | 161 of 275 | 185 of 275 |
| EXACT routes having any PARTIAL ancestor | 170 of 275 | 196 of 275 |

This is another illustration of why the distinction introduced after the ∗33 review is essential.

**Qualification about analogous proofs.** The graph follows an ordinary directed analogy to its model. It does not generally replace every model citation by the corresponding citation of the new execution.

The report acknowledges this correctly. For instance, ·17 uses ·101 where ·13 used ·1. Its historical execution therefore has a dependency on an UNRESOLVED proposition which the printed-model calculation does not expose. Conversely, ·32 follows ·31 in the graph, although the adapted proof uses ·1 in place of ·101.

I would preserve the four existing readings and provide a separate measure following the actual corresponding proposition references. The existing totals should be described with their model-following qualification.

**Sources verified:** S35, `INHERITED-FIDELITY.csv`, `ROUTE-CLASSES.csv`, `ROUTES.md` §4; G35, `build_graph.py`, `followed`, `apart`, `check_inherited`, `check_sources`, `inheritance-readings.csv`, `edges.csv`, `INHERITED-FIGURES.md`.

### 2.6. Derivability

**Verdict — the principal positive and negative results hold as stated, with two presentation qualifications.**

I independently extracted the proposition membership of the premise theorems and compared it to `DERIVABILITY.csv`.

| Theorem | Number | Verified qualification |
|---|---:|---|
| `star35_red` | 84 | Unary and binary expression reducibility, with the relevant argument and context conditions |
| `star35_redC` | 12 | Homogeneous propositions under the same reducibility assumptions |
| `star35_redE` | 1 | ·71, including the required equality operations |
| `star35_order` | 46 | No additional comparison of argument orders |
| `star35_orderC` | 12 | Homogeneous argument types |
| `star35_orderP` | 5 | Middle order no higher than the higher outer order |
| `star35_orderD` | 5 | Second argument order no higher than the first |
| `star35_orderI` | 5 | First argument order no higher than the second |
| `star35_orderE` | 1 | ·71 with equal argument orders |
| `star35_order_same` | 23 | Equal orders of the argument types concerned |
| `star35_not_free` | 1 | Specific counterinstances to the last equality of ·76, hence to the conjunction |

The first three groups give 97. The seven order groups also give 97. Every registered proposition membership in these groups agrees with the source.

The construction through `Cyl11` is especially useful. Lifting membership in either class to a binary function does not require a comparison between the two argument orders beyond what the binary argument type already supplies. The proof of `cyl11_order` supports that claim.

The negative theorem also has the right scope. It uses a rich, well-formed context containing a binary function letter of individuals of order at least two, and reducibility restricted to arities at most one. The equality of the universally restricted relation with that letter implies `hasPhi` through `phi_right`. This contradicts the arity result after lifting to order comprehension.

Two qualifications:

1. The order theorems are bundles with shared arguments and `RdC` assumptions. The smaller premise requirements of individual routes should continue to be attributed to the individual proofs or suitable specializations of the bundles.
2. In both `star35_redC` and `star35_orderC`, the explicit second class is called `α₁`, while the instance of ·895 uses `α'`. These are different Lean identifiers. The latter is apparently being introduced implicitly. The intended parameters should be made explicit or the same identifier used consistently. This does not undermine the individual theorem `p35_895`.

I counted 198 theorem declarations. I did not independently reproduce the claimed axiom distribution.

**Sources verified:** S35, `Star35Premisses.lean:27–70, 76–176, 181–215`, especially lines 107–112 and 164–168; `Star35Kit.lean`, `Cyl11`, `red_and`, `rd_lim`, `rd_rim`, `rd_bim`, `rd_up`; `Star35.lean`, `p35_76`, `p35_895`, `l93`, `l94`; `DERIVABILITY.csv`, `ROUTES.md` §5.

---

## 3. The first sixteen class-changing uses of p. 272

**Verdict — accept all sixteen, with the conditions on directed analogies and normalization explained below.**

I compared the first and last expressions of the relevant printed demonstrations, their model directions, the original-text fields and their normalized forms. I also checked the evidence as carried by the T4 records into the graph.

There are **19 accepted ending records at 17 propositions**. Two propositions each require two endings. The seventeenth proposition, ·834, remains PARTIAL for an independent reason.

For compactness, in this table let:

- \(L_\alpha R\) denote the abstract with matrix \(u\in\alpha.uRv\).
- \(R_\beta\) denote the abstract with matrix \(uRv.v\in\beta\).
- \(B_{\alpha,\beta}R\) denote the abstract with matrix \(u\in\alpha.uRv.v\in\beta\).
- \(U_{\alpha,\beta}\) denote the abstract with matrix \(u\in\alpha.v\in\beta\).

Both abstract variables are bound. These abbreviations describe the normalized terms in `P272-ENDINGS.csv`.

| Route | Verdict | Comparison with the normalized ending |
|---|---|---|
| ·11 | **Accept E** | The two-sided restriction is compared with \(L_\alpha R\cap R_\beta\). The repeated \(xRy\) is handled by the cited propositional rule. |
| ·12 | **Accept E** | \(L_\alpha R\cap S_\beta\) and \(B_{\alpha,\beta}(R\cap S)\) preserve the two limitations and argument positions. |
| ·13 | **Accept E** | The two first-argument restrictions become \(L_{\alpha\cap\beta}(R\cap S)\). Both intersections have the correct types. |
| ·14 | **Accept A** | The directed adaptation of ·13 restricts the second argument instead. The normalized expressions make this substitution correctly. |
| ·16 | **Accept A** | Both equations are represented separately. The first restricts \(R\), the middle restricts the intersection, and the final expression is \(R\cap L_\alpha S\). |
| ·17 | **Accept A** | Both second-argument equations are represented separately, ending in \(R\cap S_\beta\). |
| ·22 | **Accept E** | The first factor is restricted on the left. The endpoint on the right restricts the entire product. The intervening scope movement has the cited 10·35. |
| ·23 | **Accept A** | The restriction applies to the second factor's terminal argument, equivalently to the product's terminal argument. The adapted proof preserves the free factor below the existential. |
| ·31 | **Accept E** | The nested second-argument restrictions use fresh inner bound letters. The result is restriction by the class intersection. |
| ·32 | **Accept A** | The corresponding first-argument nesting and intersection are correct. |
| ·33 | **Accept A** | The original first-argument limitation survives. Only the two second-argument classes are intersected. |
| ·34 | **Accept A** | The new outer first-argument limitation is combined with the existing first-argument limitation. The second argument retains γ. |
| ·354 | **Accept E** | The printed final application groups \(R\mid(\alpha↿S)\). Both normalized sides constrain the same intermediate argument. The external arguments are \(x,z\). |
| ·82 | **Accept E** | The universal relation is correctly dotted. The restriction of its two arguments supplies precisely the independent membership conditions of α↑β. |
| ·822 | **Accept E** | The two-sided restriction is compared with \(R\cap U_{\alpha,\beta}\), with the same argument order throughout. |
| ·831 | **Accept E** | The three summands are exactly the cases outside the rectangle. The complement of the relation and the complements of its constituent classes remain distinct. |

### The brackets at ·354, ·16 and ·17

At ·354 the evidence is particularly strong. The third line of the demonstration explicitly groups the second factor. The introductory explanation on p. 279 identifies the same middle-variable limitation.

The adopted interpretation of ·16 is also strongly supported. Treating α as an operand of the dotted intersection with a relation would give the wrong kinds of arguments.

At ·17 another grouping is syntactically more plausible, since \(R\cap S\) is itself a relation. But reading the final expression as \((R\cap S)↾\beta\) merely repeats the middle member of the chain. Reading it as \(R\cap(S↾\beta)\) gives the corresponding second placement explicitly suggested by ·16 and the direction back to ·13.

I accept the latter interpretation. It should remain identified as the project's reading.

### May a similar proof take its model's ending?

**Yes, where that ending is genuinely preserved under the directed adaptation.**

The distinction is between an express instruction to use a corresponding proof and the existence of a convenient mathematical proof which PM never directed.

The Standard's §4.3 already recognizes corresponding printed lines as evidence for an analogous demonstration. The p. 272 instruction concerns the established pointwise equivalence from which the omitted conclusion follows. An express direction to a model can carry that form of conclusion when the adaptation preserves it.

I would make this application explicit in §4.8, subject to four requirements:

1. PM actually direct the analogous proof.
2. The model supplies a qualifying last equivalence.
3. The adapted equivalence, its arguments and its target are recorded separately and satisfy the notice's conditions.
4. Any additional mathematical work required by the adaptation is accounted for independently.

The record must say that the corresponding line was supplied by the auditor. PM printed no last line of the new proposition in those seven cases.

This also explains the distinction from ·42, ·421 and ·422. A bracket of references alone supplies no qualifying model demonstration.

### ∗35·834

The recorded normalization is correct here too. The initial step needs ∗23·33 for membership in the intersection of the two relations. N24 supplies only the conclusion. PARTIAL remains right.

### The rejected endings at ·48 and ·481

The Standard currently refuses descriptive expressions appearing in the hypothesis. The audit follows that rule.

My mathematical judgment is that **the notice could safely be extended to an unchanged hypothesis containing a description**, subject to a separate decision. The hypothesis is an already formed proposition. Generalization concerns the fresh external argument letters, and extensionality concerns the two ordinary relation terms in the consequent. Neither operation needs to establish the existence of the description in that hypothesis.

That argument would support ·48 becoming E and ·481 becoming A, if the restriction is expressly amended and the corresponding proof is individually reviewed. It supplies no general permission for descriptions inside the two terms being equated.

For the present review I retain their submitted classes.

**Sources verified:** S35, all relevant entries of `P272-ENDINGS.csv`, `T4-STEPS.csv`, `CONCORDANCE.csv`, `Star35.lean`, `p35_11`–`p35_17`, `p35_22`, `p35_23`, `p35_31`–`p35_34`, `p35_354`, `p35_82`, `p35_822`, `p35_831`, `p35_834`; G35, `notice-routes.csv`, `edges.csv`; Standard §§4.3, 4.8; [public transcription, pp. 272 and 280–288](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

---

## 4. Normalizing ↿, ↾ and ↑

**Verdict — acceptable. I would retain the present definitional normalization for this section.**

Each of the three signs and the combined restriction has an express definition in ∗35·01–·04. Expanding those definitions with fresh argument letters is a legitimate means of presenting the same term to the checker.

I verified the following.

- The matrices have the correct direction of restriction.
- The nested abstracts at ·31–·34 have fresh internal letters.
- The product signs survive the evidence serialization intact.
- No accepted normalization introduces a descriptive expression or changes a quantifier's scope.
- The normalized terms in the accepted ending register agree with those supplied to the T4 evidence fields.
- All nineteen accepted records produced precisely the two expected N24 references in my prospective evidence tests.

The restriction at ·03 remains the directly defined abstract throughout. In particular, the normalization does not assume the theorem of ·21.

Adding native rules for the operators would make the evidence easier to read, but would create further obligations concerning precedence, grouping and descriptive arguments. I would do that only alongside explicit grammar and equivalence tests.

One useful improvement now would be a small independent check that the expansion of each named restriction operator agrees with its definition. At present the checker can establish that two supplied expanded expressions agree. A mistaken expansion entered consistently in both fields can pass.

**Sources:** S35, `Star35Kit.lean:35–51`, `Star35.lean`, `star35_01`, `dis35_01` in `Star35Premisses.lean`, `P272-ENDINGS.csv`, `T4-STEPS.csv`; G35, `inherited.py`, `term`, `formula`, `equality_ending`; Standard §§4.8, 5.

---

## 5. The six propositions without printed proofs

**Verdict — retain UNRESOLVED for all six under the present fidelity standard.**

### ∗35·101, ·102 and ·103

The mathematical and historical inference is unusually strong here.

PM give the four definitions together. They then prove the first application law by ∗21·3, with its definition, followed immediately by the other three application laws. Supplying ∗21·3 for each of the remaining three is straightforward, and the Lean implementations confirm that diagnosis.

Nevertheless, the relevant sentence on p. 278 concerns the similarity of the **definitions**. The printed material on p. 280 does not expressly extend the proof reference of ·1 over the following three propositions.

The passage concerning the consequences of ·82 cannot retrospectively supply a proof of ·103. The demonstration of ·82 itself cites ·103.

The distinction made at ∗33·103 was intended to apply to cases of this kind. The confidence with which one can reconstruct a proof and the authority for attributing it to PM are separate questions.

I would retain:

| Route | Present class | Conjectural reconstruction |
|---|---|---|
| ·101 | U | 21·3 with 35·02 |
| ·102 | U | 21·3 with 35·03 |
| ·103 | U | 21·3 with 35·04 |

A future standard could expressly recognize a narrowly defined convention for consecutive application laws of definitions. Such a decision would need its own textual and historical justification. It would also require reconsideration of comparable earlier cases.

### ∗35·472, ·473 and ·474

The same principle applies. The preceding ·471 is an obvious model, and the Lean proofs establish the corresponding mathematical results.

Their transformations involve more choices about direction, argument order and which restrictions are discarded. The case for carrying over the demonstration without an express direction is weaker here than at ·101–·103.

Retain all three as U, with the reconstructed model recorded separately.

### Correction to the alternative inheritance figures

The report's alternative calculation is reproducible if one **changes only the local labels** of ·101–·103, leaving their dependency lists empty.

That explains the following results among the original 20 EXACT routes.

| Alternative | Inherit P | Inherit A | Inherit E |
|---|---:|---:|---:|
| Reported, printed | 10 | 9 | 1 |
| Reported, with omissions | 13 | 6 | 1 |

But if they are actually given the proof of ·1, they also acquire its ∗21·3 dependency. I added those corresponding dependencies in memory and obtained:

| Alternative with the reconstructed citations | Inherit P | Inherit A | Inherit E |
|---|---:|---:|---:|
| Printed | 10 | 10 | 0 |
| With omissions | 13 | 7 | 0 |

**The difference is ·87.** Its ancestry then includes ∗21·3 through ·103. The inherited class is EXACT-ANALOGUE.

These calculations concern the original 20 EXACT routes. If the alternative also adds three new EXACT routes to the population, those three must separately be included in any revised total.

The submitted historical calculation of 53 inherited UNRESOLVED routes remains correct on its present assumptions.

**Sources verified:** S35, `Star35.lean`, `p35_1`, `p35_101`–`p35_103`, `p35_471`–`p35_474`, `p35_87`; `ROUTES.md` §§3–4; `ROUTE-CLASSES.csv`; G35, `build_graph.py:followed`, `apart`; Standard §§2, 4.3, 7; [public transcription, pp. 278, 280 and 284](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

---

## 6. The graph code

### 6.1. `formula` and the complete N24 check

**Verdict — significant improvement, with one operative failure against the adopted rule.**

I tested the path through an in-memory CSV record, `build_graph.py:readings`, the JSON evidence representation, `inherited.py:evidence` and `permits`.

The former `ẑ(12)` and two-variable malformed-abstract examples are refused. Ordinary relation applications, class membership, products and the submitted normalized restrictions are recognized.

#### A. Failure that a correctly transcribed record can meet

The checker accepts a description in the hypothesis.

For example, I obtained N24 permission for the following pair, with the other evidence fields satisfying the advertised conditions:

```text
Hp .⊃: xRy .≡. xSy
ᗡʻP ⊂ α .⊃. R = S
```

The permission included ∗11·11, ∗11·3 and ∗21·43.

I then tested the corresponding normalized form of ·48 itself:

```text
Hp .⊃: x{P|(ûv̂(u∈α.uRv))}z .≡. x(P|R)z
ᗡʻP⊂α .⊃. P|(ûv̂(u∈α.uRv)) = P|R
```

That also obtained all three permissions.

The reason is visible in `equality_ending`. The explicit description test searches the two sides of the concluding equality. The hypothesis is checked for freshness and other structural conditions, but its descriptive operators escape this test.

This is a disagreement between the active program and Standard §4.8. The historical record at ·48 deliberately refuses the permission that the program would grant.

**Required correction:** either enforce the present prohibition across the entire hypothesis as well, or expressly adopt the restricted hypothesis-only exception discussed in §3 and revise the evidence requirements accordingly. Add full-path examples for both ·48 and ·481.

I would not use the present result of `permits` alone to settle such a case.

#### B. Conservative rejection of legitimate expressions

I confirmed that the nested-abstract parentheses limitation remains documented and that the braced equivalent is accepted.

A further inconsistency arises with function letters. `formula` accepts `f(u,v)`, but the outer comma-and-bracket checks can reject that same expression inside an otherwise acceptable abstract. The corresponding `φ(u,v)` passed my test.

This is a coverage limitation. It should be made consistent, especially before accepting more varied normalized expressions.

#### C. Malformed input

The amended recognizer still permits some ill-formed binders. For example, a two-place abstract with the same variable hatted twice passed:

```text
x{ûû(uRu)}y .≡. xSy
ûû(uRu) = S
```

A repeated variable in a quantified list also passed the tests I tried.

These are malformed-input cases. They do not establish that one of the submitted normalized endings is wrong. Reject duplicate binders and add regression tests.

The semantic boundary remains appropriate. `ending_checked` must certify the type, scope, existence and equivalence of the normalization. The program cannot establish those facts from punctuation alone.

**Sources:** G35, `inherited.py`, `formula`, `term`, `lists_only`, `well_formed`, `equality_ending`, `ending_vouched`, `permits`; `build_graph.py:readings`; G34, `Tests/test_dependency_graph.py`; Standard §4.8; S35, `P272-ENDINGS.csv` at ·48 and ·481.

### 6.2. `without`

**Verdict — sound for its present stated counterfactual.**

The function creates a copy of the classification map, assigns PARTIAL to the waiting routes and recomputes the two inherited-PARTIAL counts with the original dependency structures.

I compared it with a separate ancestry-based calculation for eighteen cases: no waiting routes, all sixteen, and each of the sixteen individually.

All agreed.

| Scenario | EXACT | Inherit P, printed | Inherit P, with omissions |
|---|---:|---:|---:|
| Submitted | 275 | 161 | 185 |
| All sixteen waiting classifications made PARTIAL | 266 | 160 | 183 |

The function correctly handles the seven waiting analogues, even though they are outside the local EXACT count, because their changed class may affect descendants.

Two qualifications should be retained.

- This is a change of classification on the existing graph. A wider counterfactual that changes which references count as dependencies needs a corresponding graph change.
- The wrapper assumes that `waiting` correctly records the decisions. `REVIEWED_ENDINGS` currently has no entries and the generated register properly says that the proposed uses await review. Future records should distinguish an accepted application from one reviewed and rejected. A nonempty review description alone should never preserve a rejected classification.

**Sources verified:** G35, `inherited.py`, `without`, `inherits`, `classes_behind`, `page`; `build_graph.py:notice_routes`; `notice-routes.csv`, `INHERITED-FIGURES.md`.

### 6.3. `prose_references`

**Verdict — sound within its expressly limited coverage. The previous demonstrated defect is resolved.**

I repeated the former mutation by adding an unclassified prose reference at ∗34·26. The function reported it. Removing the existing reviewed remark about ∗34·21 was also reported.

An added prose reference at ∗35·101 was reported, as was one at the directed analogous proof ·672.

The distinction between an independently reviewed remark and a model named in the audit now has an actual checking mechanism.

The limitation is that where an ordinary demonstration or reference list already exists, further running-text references are put in the category that is not examined individually. My added references at ·1 and ·471 accordingly passed that filter.

This is disclosed in the function and the table. It is acceptable for the narrower purpose of finding otherwise missing models at the present analogous and undirected proofs. It does not establish completeness of all proof-related prose citations. An express supplementary direction beside a demonstration could be missed.

One stale comment should also be corrected. The new `Entries` documentation says that PM print a demonstration or references for every proposition of the relevant sections. The six U entries in ∗35 and the earlier ∗33 case disprove that description.

**Sources verified:** G35, `build_graph.py:459–468`, `REMARKS`, `prose_references`, `models_in_the_text`, `prose-references.csv`, `printed-citations.csv`; G34 correction diff.

### 6.4. `exchange`

**Verdict — the present ∗35 examples are handled correctly. The classifier is too permissive for a general exchange register.**

I verified the current distinctions.

- ∗34·27, ·28 and ·55 are recognized as exchanges with an uncited gap.
- Cited exchanges do not acquire a second false uncited edge.
- ∗35·671 correctly uses the printed ∗11·23.
- ∗35·672 obtains the same exchange through its model. It does not acquire a spurious direct ∗11·2 edge.

There are three issues.

**First, a correctly recorded future exchange can be misclassified.** The gap set is constructed specifically for ∗11·2, and the emitted exchange edge is hard-coded to ∗11·2. A genuine uncited existential exchange requiring ∗11·23, or another numbered permutation, cannot be represented faithfully by that scheme.

**Second, the classification is stored per route.** A route with multiple exchanges, only one of which is an uncited gap, can have the other exchange assigned the same status.

**Third, malformed direction values are accepted.** I supplied both an empty direction and an arbitrary unrecognized string. Each was classified as an exchange forced by analogy. The literal `none` correctly raised an error when there was no recorded gap.

I recommend explicit structured fields for the actual exchange theorem, its authority and its status, with a per-occurrence identifier. An unknown direction should fail. For an exchange cited in a model, the connection to that model should be available for inspection.

The present ∗35 inventory contains no uncited exchange requiring this change immediately.

**Sources verified:** G35, `build_graph.py:564–617`, `exchange`, `readings`; S35, `EXCHANGES.csv`, `Star35.lean`, `p35_671`, `p35_672`; S34, `EXCHANGES.csv`.

### 6.5. An additional defect in omission-based impact calculations

`uncited_in` assigns an independent residual ground only when no numbered omission is present.

At ·26 the register names ∗21·22 and ∗21·43 and also describes the two unnumbered replacement operations under restrictions. Passing the row through `uncited_in` and `impact.py:grounds` produced only the two numbered grounds.

At ·92 it likewise produced just ∗20·57 and ∗30·37, losing the additional inclusion replacement. The latter can be corrected directly by adding ∗23·55.

A hypothetical permission for all the numbered omissions does not necessarily repair the unnumbered operation at ·26. The assessment should retain residual requirements independently of the presence of numbered ones.

I would add a structured residual-grounds field or equivalent. Recompute the omission-based figures after the route corrections. This defect does not invalidate the reproduced four inherited-class calculations.

**Sources verified:** G35, `build_graph.py:528–550, 1190–1201`, `impact.py:grounds`; S35, `ROUTE-CLASSES.csv` and `LOCAL-FIDELITY.csv` at ·26 and ·92.

---

## 7. Volume I errata and the missing dots

**Verdict — retain the present distinction between an express correction and a warning about similar typographical errors.**

I have now seen the Volume I errata **in the public Project Gutenberg transcription**, in its opening ERRATA section. I have not seen the physical errata page or a photographic reproduction.

The entry explicitly corrects the occurrence on p. 218 and explains that, owing to the fragility of the type, “the same error is liable to occur elsewhere.” [Volume I errata, public transcription](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm)

That is important new historical evidence. It supplies an explanation from the authors for the recurrent loss of the dot.

There are two plausible readings.

**The stronger reading for reclassification.** PM have identified the defect as a recurring typographical failure. Where the type of the expression determines the dotted symbol uniquely, restoration involves no independent mathematical conjecture. The warning makes these restorations particularly secure.

**The stronger reading for retaining the existing classes.** The erratum specifies a correction at one identified place. Its general warning reports the possibility of further instances. It does not identify every affected passage or give an unconditional instruction to restore a dot whenever an editor thinks the type demands it.

I favour the second reading under §4.7 as written.

| Place | Recommended treatment |
|---|---|
| ∗34·301 | Retain the supplied relation dot and the existing PARTIAL class. |
| ∗34·302 | Retain the supplied demonstration dot and PARTIAL. |
| ∗34·32 | Retain RECONSTRUCTED. The two supplied dots remain the project's emendations. |
| ∗33·28 | Retain the supplied dots and PARTIAL. |
| ∗33·29 | Retain the supplied dots and the existing classification. |
| ∗33·32 | Retain the supplied dot and existing classification. |

I would add an authority note at each occurrence saying that the restoration is supported by the authors' warning about the printing defect. That records stronger evidence than an unsupported editorial correction.

A separate prospective rule could recognize uniquely determined typographical restorations of a kind expressly identified by PM. Such a rule would need to specify its conditions and treatment of earlier classifications. It should not be introduced by silently enlarging the existing meaning of “author-corrected”.

For ∗35·89 I accept the project's report of a specific author correction. The public transcription contains the corrected expression. I have not independently inspected the 1912 list establishing its provenance.

**Sources:** Standard §4.7; S34, `SPECIFICATION.md`, `ROUTES.md` §3, `LOCAL-FIDELITY.csv`; the relevant ∗33 statement entries retained in S34; S35, `SPECIFICATION.md` §1; [Volume I errata and text](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

---

## 8. Should ∗36 begin?

**Yes, provisionally.** I recommend the following six conditions.

1. **Correct the ∗35 route records.** Include the missing substitution requirements at ·15, ·18, ·75 and ·92, the transfer into the domains at ·9, the bracket convention at ·881, and the smaller implementation distinctions in §2.4. Clarify the two premise-theorem parameter names.

2. **Correct the graph assessment.** Preserve unnumbered omissions alongside numbered ones, correct the alternative calculation for ·101–·103, and regenerate the affected figures. Continue to distinguish inherited UNRESOLVED from having a PARTIAL ancestor.

3. **Retain the six UNRESOLVED classifications.** Keep the reconstructed proofs and conjectured models available separately. Do not turn adjacency into a general historical authorization without a specific decision.

4. **Retain controlled N24 use.** Record the individual judgments on the sixteen endings, subject to the project's decision-making process. Resolve the hypothesis-only description discrepancy before allowing such an ending to determine a class. Require explicit evidence for each adapted model ending.

5. **Keep N22 narrow pending a separate ruling.** I verify the register's arithmetic of three potential promotions under the first extension and ten under both, subject particularly to the ·83 qualification. Preserve the two hypothetical calculations and the omitted dependencies.

6. **Carry forward the mathematical and historical controls.** Retain type and order qualifications, the distinction between abstracts and descriptions, and separate derivability and fidelity registers. Strengthen the exchange classification before a new uncited existential permutation arises. Check the outstanding CI results and obtain an independent image comparison before representing those checks as complete.

The first two conditions concern corrections to the submitted material. The remaining four principally govern the continuation.

**Sources:** S35, `ROUTES.md` §§3–7, `SPECIFICATION.md` and the associated Lean and audit files; G35, `build_graph.py`, `inherited.py`, `impact.py`; Standard §§4.1, 4.3, 4.7, 4.8, 6 and 7.

---

## Overall judgment

**∗35 can stand as provisional work.** Its principal mathematical results are supported by the source, its submitted inheritance calculations reproduce, and the sixteen proposed class-changing applications of p. 272 withstand individual examination.

The principal outstanding correction is to bring the automated N24 decision into agreement with the actual adopted restriction. The historical dependency corrections and the alternative inheritance calculation should accompany it.

I support proceeding provisionally to ∗36 under the conditions above. The decision remains with the authorized coordinator or Jack. Nothing in this review authorizes merging or publication.
