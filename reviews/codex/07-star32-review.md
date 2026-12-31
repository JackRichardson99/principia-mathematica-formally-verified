# Review for Jack — ∗32 and the dependency graph

**Main finding. I would retain the provisional classification of 6 EXACT, 10 EXACT-ANALOGUE and 22 PARTIAL under the existing standard.** The strongest case for reconsideration concerns ∗32·18 and ·181. PM's own example on p. 257 gives real support to the more permissive interpretation, although I would require a specific amendment before adopting it.

I reproduced the inherited figures and found no incorrect Lean proposition statement. There are omissions in the records of individual proof steps which need correcting.

**I would keep N24 switched off.** I reproduced a new failure involving the ordinary notation for a relative product. It can cause the graph to accept an ending for a different equation.

I support a provisional start on ∗33 under the conditions in §9.

## 1. Findings of the ∗31 review

| Previous finding | Verdict |
|---|---|
| ∗31·34, missing congruence | **Partly resolved.** The mathematical account is corrected. The graph records the alternative ∗21·18 as an additional used dependency. |
| ∗31·14 and ·15, missing specializations | **Resolved.** Four T3-03 records and their graph occurrences have been added. |
| ∗31·23, ·24 and ·4, printed ∗11·33 counted as tacit | **Resolved.** The additional generalization alone is now recorded, as T3-01. |
| p. 247 and the argument concerning CnvʻP | **Resolved as a record.** The passage and the reasons for maintaining PARTIAL are given. |
| `f31_33` and `[RdC Ax P]` | **Resolved.** The retained hypothesis is explicit. |
| `RelFn` interface | **Resolved.** The typing and opening requirements are now given alongside extensionality. |
| ∗31·16, mixed Gutenberg reading | **Resolved.** Both occurrences are distinguished. |
| N24, malformed brackets and empty operands | **Resolved for all five previous counterexamples.** Further defects remain, discussed in §8. |
| N22, evidence that the identity concerns classes | **Substantially resolved.** Explicit attestation and a Lean dependency check have been added. Mathematical verification still belongs to the auditor. |
| Checking differences of inherited sources | **Resolved.** My previous source-only corruption now fails. The actual differences at ∗31·23, ·24 and ·5 are covered by a regression test. |

The remaining ∗31·34 issue is quite specific. `ROUTE-CLASSES.csv` now gives ∗21·21 and ∗21·22, with ∗21·18 in parentheses as an alternative. `impact.py` understands this distinction. `build_graph.py` extracts all three numbers, and `edges.csv` consequently calls ∗21·18 a used, uncited step too.

I would keep the alternative in the explanation and exclude it from the dependencies attributed to the actual execution. No inherited class changes.

**Verified from** `29232542`, the diffs in `Research/M3/Star31.lean` and `handover/star31/{ROUTES.md,SPECIFICATION.md,CONCORDANCE.csv,LOCAL-FIDELITY.csv,ROUTE-CLASSES.csv,TACIT-STEPS.csv}`; `7875963a` and `14095126`, `Research/Dependencies/graph/{build_graph.py,inherited.py,impact.py,edges.csv}` and `Tests/test_dependency_graph.py`; `8296644f`, package §6, rows 36–38.

## 2. ∗32

### 2.1. The six conditions

| Condition | Verdict | Reason |
|---|---|---|
| 1. Retain ∗31's classifications and record the p. 247 evidence | **Met** | The classifications stand and the competing interpretation is recorded. |
| 2. Correct the ∗31 records | **Substantially met** | The corrections are present, subject to the alternative dependency at ·34. |
| 3. Continue the four records, individual unaudited dependencies and separate readings | **Met** | All are present. I reproduced the inherited and unaudited results. |
| 4. Enter N22 before ∗32·14 and require evidence for its use | **Partly met** | The rule and register exist. Some records of its application need more precise evidence. |
| 5. Keep N24 disabled pending review | **Met** | It remains disabled in the graph and the standard. |
| 6. Retain the experimental and historical qualifications and strengthen the graph checks | **Substantially met** | The qualifications remain, and the additional source checks work. There are new checking issues below. |

#### The two commits of the standard

I read the head `bbf9fff9` and compared it with `2ee7eaa`.

The difference matters to the **evidence specification**. It does not change the historical ruling or the resulting classes.

The earlier text said that `derivation` named the proposition proving the identity. The new text correctly reserves that field for the omitted reference, ∗20·57, and puts the identity and citation explanation in `what_is_done`. It also requires `identity_between` to say `classes`, and adds the future N24 field `ending_checked`.

The change therefore goes beyond renaming columns. It brings the standard closer to what the graph and ∗32 register actually implement.

The only substantive file changed between those two commits is `STANDARD.md`, accompanied by its checksum. `NOTICES.csv` is unchanged. PR 235's `sources.json` still pins `2ee7eaa`. I would update that pin and the citation in ∗32's `ROUTES.md` when the evidence corrections are made.

**Sources:** `bbf9fff9`, `handover/fidelity-standard/STANDARD.md` §4.8 and `handover/omissions/NOTICES.csv`; `e52dc595`, `handover/star32/{ROUTES.md,T4-STEPS.csv}`; `14095126`, `Research/Dependencies/graph/sources.json`.

### 2.2. Definitions and statements

**Verdict: the four definitions and 38 proposition statements are satisfactory, subject to the reported page readings at ·31 and ·33.**

I compared them with the [Project Gutenberg transcription of PM, volume I, pp. 255–259](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm), and inspected their Lean formulations.

The important distinctions are preserved.

- `R.arr` relates a class of terms of type \(a\) to a term of type \(b\). `R.arl` relates a class of terms of type \(b\) to a term of type \(a\).
- The use of `R.cnv` to construct the second relation gives the required order of arguments. It does not assume that the relation is homogeneous.
- `SG` and its two instances represent relations between relations. The constructions of `sg` and `gs` respect the differing types of their arguments.
- The descriptions of classes, the descriptions of relations, and the further description in `{sgʻR}ʻy` are distinguished.
- The scopes in inclusion, intersection, union, complement and equality are appropriate to the project's interpretation.
- ·132, ·133 and ·16 use the established conjunction-of-equivalences reading.
- ·4 distinguishes existence of the described term, nonemptiness of the class of referents, and uniqueness.

At ·31 and ·33 Gutenberg repeats the R expression on the right. The Lean statements and registers have S in the second position. That is the mathematically appropriate reading of the similar proof. I accept the reported comparison with the Michigan image provisionally.

#### Two small textual corrections

1. **Pagination of ·01 and ·02.** Gutenberg places their formal repetition on p. 256, before its p. 257 marker. PR 235's `printed-citations.csv` agrees. `STATEMENT-FIDELITY.csv`, `SPECIFICATION.md` and `nodes.csv` put all four definitions on p. 257. Check the image and reconcile the records.
2. The additional page notes in `STATEMENT-FIDELITY.csv` need checking. For example, the existence assertions of ·12 and ·121 occur in the discussion on p. 256 in Gutenberg. I could not substantiate the statement that ·19 also appears in words on p. 256.

These are matters of textual provenance, with no effect on the formulas proved.

**Sources:** `e52dc595`, `Research/M3/{Star32.lean,Star32Kit.lean,Star32Premisses.lean}`, particularly `sectF`, `Kls.arr`, `Kls.arl`, `SG`, `star32_01`–`star32_04`, `RefD`, `SgD`, `SgEq`, `SgY` and `dis32_*`; `handover/star32/{SPECIFICATION.md,STATEMENT-FIDELITY.csv}`. `14095126`, `printed-citations.csv` and `nodes.csv`.

### 2.3. The 38 routes

I give the classifications under §4.8 as it stands.

**E** means EXACT, **A** EXACT-ANALOGUE and **P** PARTIAL.

For compactness:

- **C** denotes the transfer of a property to a class description by ∗20·57.
- **D** denotes the corresponding transfer to a relation description by ∗21·57.
- **Turning** denotes the reversal of a description identity by ∗20·59 or its analogue for relations.
- Ordinary propositional steps and detachment are T1. Definitional expansions are T2. I distinguish the numbered quantifier steps below.

| ∗32 | Class | Printed route and additional steps |
|---|---|---|
| ·1 | A | ∗21·3 with ·01 at the class-to-term type. No further scope change at α. |
| ·101 | A | ∗21·3 with ·02, with the argument types reversed. |
| ·11 | P | ·1, generalization by ∗10·11 (T3-01), ∗30·3. Additional ∗12·1 at the abstracted class. |
| ·111 | P | ·101, T3-01, ∗30·3. The corresponding ∗12·1 at the class of relata. |
| ·12 | A | ·11 and ∗14·21 for a class description. |
| ·121 | A | ·111 and the same analogue of ∗14·21. |
| ·13 | E | ·11 and the expressly cited ∗20·59. |
| ·131 | E | ·111 and ∗20·59. |
| ·132 | P | ·1, ·13, ∗20·57. Turning is missing. The application at arbitrary α also needs the scope argument by ∗12·1. |
| ·133 | P | ·101, ·131, ∗20·57. The corresponding turning and ∗12·1 at β. |
| ·14 | A | ∗21·43, ·1, ∗11·2, ∗20·25, ∗20·15, ∗11·2, ∗21·43. T3-07 at the second, fourth and fifth lines. Both exchanges are cited. |
| ·15 | A | Similar proof with ·101. The same three T3-07 lifts. The final order is already right on paper. The generic Lean execution makes two compensating exchanges. |
| ·16 | E | ·14 and ·15, with propositional composition of the equivalences. |
| ·18 | P | ·13 and ∗20·33. C is permitted under N22. Turning remains uncited. Specialization by ∗10·1 (T3-03). |
| ·181 | P | ·131 and ∗20·33. Same permitted C, missing turning and T3-03. |
| ·182 | E | ·18 and ·181, with propositional composition. |
| ·19 | E | ·18, ·181 and ∗22·1 in the two halves. Expand inclusion. Specialize the universal implication and generalize the required remaining letter, with T3-03 and T3-02. No substantive exchange. See the execution detail below. |
| ·2 | P | ∗21·3 with ·03. Scope change at R by ∗12·11. The existential lift T3-09 belongs to the Lean execution. |
| ·201 | P | ∗21·3 with ·04. Same scope requirement at R and Lean-only lift. |
| ·21 | P | ·2, ∗10·11 (T3-01), ∗30·3. Additional ∗12·11 at the abstracted relation. |
| ·211 | P | ·201, T3-01, ∗30·3. Corresponding ∗12·11. |
| ·22 | A | ·21 and ∗14·21 for a relation description. |
| ·221 | A | ·211 and the same analogue. |
| ·23 | A | ·21, ∗21·2 and ∗21·57. Reflexivity and the transfer are both cited. No additional appeal to symmetry is required. |
| ·231 | A | ·211, ∗21·2 and ∗21·57, as above. |
| ·24 | P | ·23, ·01, ∗21·33, ∗31·11, ∗20·15, ·101, ·211, ∗11·11 and ∗21·43. Add D at the description occurrences, turning for relations, ∗20·25, pointwise specialization and generalization. Two emended argument letters. |
| ·241 | P | Similar proof using ·231, ·1 and ·21. Same relation transfer, turning, ∗20·25 and quantifier operations. |
| ·25 | P | ∗30·4 and ·22. Additional ∗12·11 at the arbitrary relation A to obtain the required scopes. |
| ·251 | P | ∗30·4 and ·221. Same requirement at the corresponding A. |
| ·3 | P | ·23·13, ∗23·33, ∗22·39, ·13. Add D, turning of the relation identity, ∗20·15 and the class-description turning. Generalize the pointwise equivalence. C and the class-equation operations under T4 are discussed below. |
| ·31 | P | Author-corrected similar proof to ·3 with ·231·131. Same additions for the converse argument order. |
| ·32 | P | Similar proof to ·3 with ∗23·34 and ∗22·391. Same additions for union. |
| ·33 | P | Similar proof with ·231·131, ∗23·34 and ∗22·391. Same additions. |
| ·34 | P | Similar proof with ∗23·35 and ∗22·392. Same additions for the single complemented operand. |
| ·35 | P | Corresponding converse proof with ·231·131, ∗23·35 and ∗22·392. Same additions. |
| ·4 | E | ∗30·21 and ·18. Expand ∗24·03. Lift the membership equivalence through the existential quantifier by ∗10·11·281 (T3-09) and through the uniqueness quantifiers by ∗11·11·33 (T3-07). |
| ·41 | P | ∗4·86, ∗5·32, ∗10·11·281, ·18·181, ∗30·3, ∗14·13, ∗14·101, ∗30·2. Add the quantified implication and equivalence lifts, ∗20·43 under p. 221, C with the missing class identities, ∗14·113 and ∗10·35. ·181 appears unused. |
| ·42 | P | ∗30·34 and ·18. T3-07 by ∗10·11·271, and ∗20·43 under p. 221. The transfer to the two descriptions lacks the identity evidence required by §4.8. |

**Total: 6 E, 10 A, 22 P.** I also reproduced the division into five demonstrations, seven similar proofs and 26 sets of references.

I would retain all six EXACT routes and all ten EXACT-ANALOGUE routes, subject to completing the records of their permitted steps.

**Sources for the table:** `e52dc595`, `Research/M3/Star32.lean`, especially `q1_all`, `q11`, `q13_all`, `q132`, `put_33`, `q18`, `q19`, `q14`, `sg_scope`, `g2`, `g21`, `g23`, `g24`, `g25`, `sgY_13`, `lines_3`, `g3`, `g32`, `g34`, `ref_43`, `ref_18`, `g4`, `g41`, `g42` and the `p32_*` instances; `Star32Kit.lean`; `handover/star32/{LOCAL-FIDELITY.csv,CONCORDANCE.csv,TACIT-STEPS.csv,T4-STEPS.csv}`. `bbf9fff9`, `STANDARD.md` §§3–6. Printed evidence from the [Gutenberg transcription](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 2.4. Route records that need correcting

#### A. Nine routes name T3 steps without corresponding rows

I compared the `tacit_steps` column with `TACIT-STEPS.csv`.

The following routes claim T3 operations but have no entries in that file:

| Routes | Missing records |
|---|---|
| ·24, ·241 | T3-01 and T3-03 |
| ·3, ·31, ·32, ·33, ·34, ·35 | T3-01 |
| ·41 | T3-06 and T3-07 |

The qualification that these routes are PARTIAL anyway does not supply the missing evidence. Section 4 calls for a row for each such step.

At ·24 in particular, distinguish the universal content of ∗21·33 from the pointwise line, and the generalization of the ∗31·11 instance used to compare classes. The printed ∗11·11 at the conclusion is a different occurrence.

At ·41, `g41` also uses `ex_iff` in the transition involving ∗30·3 and ∗14·13. The earlier printed ∗10·11·281 is attached to the preceding transition. Record the second use, explaining whether it is being treated as a continuation of the printed operation or as T3-09.

#### B. The T3 records at ·19 conflate two executions

The historical account is defensible. The Lean attribution needs refinement.

`at_y` obtains a universal assertion about x by specializing and generalizing. `at_fst` specializes the outer universal quantifier and leaves the inner universal quantifier intact. It does not itself perform the T3-02 generalization attributed to it.

Both halves subsequently use `q19` and `lnI` to transport the pointwise implication under the remaining quantifier.

I would distinguish the simple historical execution from the actual Lean implementation, with the appropriate quantifier rules and lemmas for each. Both executions are within the permitted list. I would retain EXACT.

#### C. N22 and T4.1 at ·3 to ·35 need more precise evidence

There are eight N22 rows and eight p. 221 rows in `T4-STEPS.csv`. The graph accepts them. That establishes their mechanical eligibility, with the following qualifications.

- At ·3, ·31, ·32 and ·33 the last line changes **two** class expressions. Each row supplies an identity for R alone and gives `uses_in_lean = 1`. The Lean proof uses `q18` for P and Q separately. Record both identities and both applications, or expressly define and document the row as a schema with two instances.
- `q18` establishes the membership equivalence. The final equation also uses `sec_3`, the pointwise equivalence of the compound expressions, and ∗20·15. The evidence should identify the full passage from membership to class equality.
- `lines_3` uses `eqTurn` once and `eqJoin` twice. The six p. 221 rows describe joining equations and name `eqJoin` with three uses. Record the reversal separately, or explain that three counts the reversal and two joins together.
- The last application of `putS_eq` in `lines_3` concerns the further description `{sgʻT}ʻy`. Its identity comes from `sgY_13`. This should be distinguished from the transfers on the right side of the equation.

These details matter particularly because §4.8 now requires evidence for each use.

#### D. The account of ∗32·24 is stronger than the literal Lean correspondence

In `g24`, the proof of the line attributed to ∗21·33 combines `putK_all` with `f21_3`. The latter is an execution of ∗21·3 for the abstracted relation.

There is a reasonable reconstruction of the printed ∗21·33 step here. The record should explain that reconstruction. The code does not visibly invoke a separate ∗21·33 result at that line.

Similarly, the Lean helper for the third line is `sect_ext`, which carries a pointwise equivalence into the enclosing equality. The report rightly identifies the additional mathematical work.

None of A–D requires a new substantive class reduction.

**Sources:** `e52dc595`, `Star32.lean`, especially lines 273–282, 369–380, 545–565, 608–645, 713–755 and `at_fst`; the four route registers above. `14095126`, `build_graph.py`, `edges.csv` and `audit-steps.csv`.

### 2.5. Inheritance

**Verdict: verified for all 38 routes under the submitted classifications.**

I loaded the audit tables from the fetched commits, reconstructed the dependency readings and separately traversed their dependency sets.

| Reading | Inherit PARTIAL | Inherit EXACT-ANALOGUE | Locally EXACT inheriting PARTIAL |
|---|---:|---:|---:|
| Printed | 34 | 4 | 6 |
| With omitted | 34 | 4 | 6 |
| Substituted | 34 | 4 | 6 |
| Substituted with omitted | 34 | 4 | 6 |
| Combined | 34 | 4 | 6 |

The four inheriting EXACT-ANALOGUE are ·1, ·101, ·2 and ·201.

The reported thirteen source differences are correct. Adding the announced omissions adds ∗20·57 to the deciding sources at:

**·18, ·181, ·182, ·19, ·3, ·31, ·32, ·33, ·34, ·35, ·4, ·41 and ·42.**

I found no other difference in the deciding sources among the five readings for ∗32.

The unaudited dependency lists matched my traversal of the reading with omitted references, including the separation of definitions. Their range is **four to 27 unclassed propositions**.

I reproduced the graph totals of **233 EXACT, 142 inheriting PARTIAL by printed citations and 165 by the expanded reading**.

One distinction worth preserving is that the transcription-only `computed_inherited` field in `fidelity.csv` gives `none` at ·15, ·241 and ·31–·34. The audit follows the similar-proof directions, whereas the transcription index alone does not construct those links. The graph report identifies these discrepancies. They are not errors in the four audit readings.

**Sources:** `e52dc595`, `INHERITED-FIDELITY.csv`, `UNAUDITED-DEPENDENCIES.csv` and `ROUTE-CLASSES.csv`; `14095126`, `Research/Dependencies/graph/{build_graph.py,inherited.py,fidelity.csv,inheritance-readings.csv,INHERITED-FIGURES.md,GRAPH.md}`. I used the preceding registers as inputs to the calculation without reopening their historical classifications.

### 2.6. Derivability

**Verdict: the main claims hold with the stated restrictions on the experimental calculus.**

| Claim | Finding |
|---|---|
| `star32_red` | The theorem packages all 38 propositions in `FreeR`, `FreeL`, `FreeB`, `LetR`, `LetL` and `LetB`. It requires unary and binary reducibility in the expressions reading. |
| `star32_orderR` | The right-arrow results require `order b ≤ order a`. The `LetR` results additionally take the indicated predicative letters. |
| `star32_orderL` | The left-arrow results have the reverse order condition, with the corresponding letter restrictions. |
| `star32_orderB` | Equal orders supply the combined results, with the additional letter restriction for ·16. |
| `sg_needs` | The implication recovers `hasPhi R` from `isSg W A R`. Its context includes the existence/reducibility of the defining sg relation. |
| `need_32_14` | With the null relation for S, the assumed equivalence yields reducibility at R under the stated `Cal` and `Arr11` hypotheses. |
| `star32_not_free` | The thirteen indicated instances are covered. Descriptive identities in both orientations are covered by the more general result for `SgD`. |

The thirteen are **·14, ·15, ·16, ·2, ·201, ·21, ·211, ·22, ·221, ·23, ·231, ·24 and ·241**.

The argument uses a binary function letter on individuals of order at least two in a well-formed rich context, with all permitted reducibility arities at most one. It lifts a hypothetical derivation to comprehension by order and invokes `arity_survives` to exclude the recovered binary reducibility instance.

The distinction between ·12 and ·22 is particularly well founded. The former can be obtained under the appropriate order restriction without binary reducibility at R. The latter yields that reducibility through the existence of the described relation.

I would retain two qualifications:

- “Any orders” in the `star32_red` summary concerns arbitrary defining expressions within the typed, predicative-argument framework, with well-formedness and richness. It should not be read as dispensing with those hypotheses.
- The order inequalities are sufficient conditions in this development. Their necessity has not been proved. `SPECIFICATION.md` §5 should avoid suggesting an impossibility result when they fail.

I agree with the division into 19 unrestricted-letter results under one directional order condition, two further results at equal orders, and 17 results with the additional predicative-letter qualifications. The seventeen divide into eight `LetR`, eight `LetL` and one `LetB`.

**Sources:** `e52dc595`, `Research/M3/Star32Premisses.lean`, especially `arr11_order`, `sg11_order`, the six structures or definitions at lines 288–335, the three order theorems, `star32_red`, `no_phi_R`, `need_32_14`, `need_32_15`, `sg_needs`, `sgD_needs`, `need_32_24` and `star32_not_free`; `handover/star32/{DERIVABILITY.csv,ROUTES.md,SPECIFICATION.md}`.

I inspected the source and theorem conditions. I did not independently compile these theorems.

## 3. Does p. 257 cover turning ∗32·13 round?

**My recommendation is to maintain the narrower ruling for now. The case for a specifically limited exception is appreciably stronger than it was before ∗32.**

### The best case for including the turning

PM say that the use of ∗20·57 will generally be tacit. They then describe cases “such as ∗32·13” and explain that properties are transferred from a class to the descriptive expression identified with it.

Their chosen example has the description first. The proposition they name as tacit has the class first.

There is particularly good evidence immediately before the notice. At ·132 and ·133 PM cite the description-first identities and ∗20·57 together, without naming ∗20·59. The pattern is therefore exhibited twice before its compression is announced.

One can reasonably read the notice as authorizing an entire familiar operation of transfer in the orientation in which the identity happens to have been established. On that reading the reversal is internal to the announced operation.

The [transcription of p. 257](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm) supports this argument. It should be given considerable weight.

### The best case for excluding the turning

The notice identifies one proposition. The reversal of an identity involving a description is itself a theorem, ∗20·59. PM have actually cited it at ·13 and ·131, immediately above.

The difference in orientation has mathematical content in this treatment of incomplete symbols. In Lean, `q13_all` goes back through `g20_59` before recovering the equivalence needed for the transfer. This is a genuine operation.

The fact that PM compress two steps in practice does not establish that their announcement about one of those steps explicitly dispenses with the other. Their example can be understood as identifying the sort of identity in question while leaving its conversion to the reader.

I would give relatively little weight to the inherited PARTIAL class of ∗20·59 in deciding what PM meant. That class matters to the resulting historical dependency record. It does not determine the scope of their words.

### My judgment

Under the project's requirement for identifiable textual authority, I would keep §4.8 as written until a further ruling.

I would record the alternative as a **specific possible extension of N22** for the conversion required to apply ∗20·57 to an expressly cited class-description identity. Such an amendment should require that the conversion be exhibited and the dependence on ∗20·59 retained in the expanded reading.

It should have no retrospective effect on ·132 and ·133, and should confer no permission for reversing other identities or for using ∗21·57.

### The count of twelve

I reproduced the graph's twelve recorded routes.

| Group | Routes | Number |
|---|---|---:|
| Before the notice | ·132, ·133 | 2 |
| Class transfer with no other recorded defect | ·18, ·181 | 2 |
| Turning for a description of a relation | ·24, ·241 | 2 |
| The compound operations | ·3, ·31–·35 | 6 |

The count is correct **as a count of routes recorded under that ground**. It is not a count of all individual uses of `g20_59`. The compound-operation proofs contain both relation and class conversions. The implementations of ·41 and ·42 also use `q13_all` through `ref_43` and presently group that work under missing transfer and identity evidence.

If the limited exception were adopted, ·18 and ·181 would become EXACT. I repeated the calculation in memory.

- Local classes would become **8 EXACT, 10 EXACT-ANALOGUE, 20 PARTIAL**.
- Both promoted routes would inherit PARTIAL.
- No inherited class of ∗32 would change.
- The deciding sources would change at ·182, ·19, ·4, ·41 and ·42.
- Across the present graph, the figures would become **144 of 235** and **167 of 235**.

The last calculation changes only the two local classifications, leaving the submitted dependency readings in place.

**Sources:** `bbf9fff9`, `STANDARD.md` §4.8; `e52dc595`, `Star32.lean`, `q11`, `q13`, `q13_all`, `ref_put`, `put_33`, `q18`, `g23_all` and `lines_3`; `Star32Kit.lean`, `g20_59`; `14095126`, `impact.py`, `IMPACT.md` and `inheritance-readings.csv`.

## 4. Must the identity be cited at each use?

**Under the existing standard, yes. The notice itself does not expressly impose that citation requirement.**

The phrase about an identity having been shown can naturally refer to an earlier established result. It does not say that the identity must be quoted afresh in every demonstration.

Nevertheless, the notice announces omission of ∗20·57. It gives no corresponding announcement about omitting the proposition that supplies the identity. The coordinator's requirement is therefore a defensible additional fidelity safeguard.

At ∗32·42 the printed references supply:

1. ∗30·34, allowing the required conclusion from the formal equivalence of the two relational functions.
2. ∗32·18, identifying membership of the two classes with the corresponding relational assertions.

What remains is obtaining the equivalence of membership assertions from the equality of the two described classes.

The p. 221 notice permits ∗20·43. It does not independently establish that the two descriptions can be substituted into its separate occurrences with the required scopes. `ref_43` uses `putS_two`, `put_xall` and the two instances of `q13_all` to supply precisely this work.

There is a mathematical alternative worth distinguishing. The premise of ·42 already asserts an equality of descriptions and hence supplies their existence. One might eliminate its witnesses and prove the required membership implication directly. That would give a different reconstruction whose historical authority would need assessment.

I would **retain PARTIAL at ·42**. I would amend the final sentence of its local register entry. The requirement for citation at the place is the project's §4.8 interpretation. It should not be attributed directly to the wording of p. 257.

**Sources:** `e52dc595`, `Star32.lean`, `ref_43`, `ref_18`, `g42`; `Star32Kit.lean`, `putS_two`; `LOCAL-FIDELITY.csv` and `CONCORDANCE.csv` at ·42; `bbf9fff9`, `STANDARD.md` §4.8; [PM, pp. 257 and 259](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

## 5. Reducibility at ∗32·11, ·111, ·21 and ·211

**Verdict: retain PARTIAL on the stated grounds.**

At ·11, the citation of ∗30·3 suggests the passage from

\[
(\alpha)\bigl(\alpha\overrightarrow R y
\equiv \alpha=\hat x(xRy)\bigr)
\]

to

\[
\hat x(xRy)=\overrightarrow Rʻy.
\]

The first quantity substituted for the letter of ∗30·3 is a class given by a defining function. The adjusted theorem has to establish that the class expression can be used in the separately scoped occurrences of the identity and description.

The Lean proof displays this requirement especially clearly. `g30_3` takes `RedAt G Ax cs q`; its reverse implication uses `some_S` to obtain a representative. At ·11, `q11` supplies this by `s.at_ y hy`. The converse-direction construction at ·111 has the same requirement.

At ·21 and ·211 the corresponding object is a relation, and the required representative is binary.

The counterargument is that p. 206 authorizes quoting higher-type forms by the original numbers. I accept that authority for the analogue itself. A change in the scope of an arbitrary expression substituted for the analogue's letter is a further issue. Under the project's existing treatment of ∗20·25 and ∗31·12, these cases are consistent with the previous decisions.

The order results show that the necessary representative can sometimes be supplied by comprehension by order. They do not convert the historical step into T3 or a definition.

The same distinction supports the PARTIAL classification at ·25 and ·251, where `g30_4` receives the reducibility hypothesis at A.

**Sources:** `e52dc595`, `Star32Kit.lean`, particularly `g30_3` lines 303–318 and `g30_4`; `Star32.lean`, `q1_all`, `q11`, `g2_all`, `g21`, `g25`, `Sec1` and `Arr11`; `Star32Premisses.lean`, `arr11_order` and `arr11_red`; `bbf9fff9`, `STANDARD.md` §§4.1 and 4.8.

## 6. The emendation at ∗32·24

**Verdict: correct. Keep it as a project emendation of the demonstration.**

The relevant part of the demonstration starts with the free arguments α and y.

\[
\alpha(\mathrm{sg}ʻ\breve R)y
\equiv \alpha=\hat x(x\breve R y)
\equiv \alpha=\hat x(yRx).
\]

Here x is bound in the class abstraction. The class on the right consists of the relata of y under R.

The next two expressions must therefore be

\[
\alpha\overleftarrow R y,
\qquad
\alpha(\mathrm{gs}ʻR)y.
\]

Using x introduces a free argument that has no such role in the preceding line. It also prevents the pointwise comparison from having the same arbitrary argument on both sides at the conclusion.

The emendation is forced by the binding structure, the types and ∗32·101. It is minimal and leaves the proposition itself untouched.

I independently confirmed that the [Gutenberg transcription of p. 258](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm) has x in both places. The statement about the uncorrected Michigan printing and the absence of a corresponding 1912 correction rests on the project's inspection.

The emendation by itself would prevent EXACT. The other substantive omissions support the present PARTIAL classification.

**Sources:** `e52dc595`, `SPECIFICATION.md` §1, `CONCORDANCE.csv` and `LOCAL-FIDELITY.csv` at ·24; `Star32.lean`, `g24` and `p32_24`.

## 7. ∗21·57 at ·23, ·231 and ·24, and its bearing on ∗31

**My answer on ∗31 stands. The new evidence strengthens the case for caution.**

At ·23 the proof can be read very precisely. From the established identity of the abstracted relation and its description, apply ∗21·57 to the property of being equal to that abstracted relation. Reflexivity is supplied by ∗21·2. This obtains the identity in the other orientation. The references account for the operation.

At ·24 PM leave ∗21·57 unmentioned even though a relation description is put into a relation position. The surrounding demonstration makes its intended use intelligible.

The juxtaposition supports two conclusions.

- PM understood the transfer theorem to be relevant to these relation descriptions.
- PM sometimes omitted it when a reader could readily supply the step.

The second conclusion is evidence of practice. It does not establish a prospective permission comparable to the notice expressly naming ∗20·57.

The earlier p. 247 passage remains important. It authorizes substitution given existence, and there is also a distinction between the scope of an entire formula and the several smaller scopes required in these applications. Neither difficulty is removed by the new example.

I would add the evidence of ∗32·23–·24 to the historical discussion of ∗31 without changing its classes. Even a future permission for D would leave each of the eight affected ∗32 routes with independent recorded difficulties.

**Sources:** `e52dc595`, `Star32.lean`, `g21_all`, `g23`, `g23_all`, `putK_all`, `putK_43` and `g24`; `29232542`, `handover/star31/ROUTES.md` §3; [PM transcription, pp. 247 and 258](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

## 8. The prospective p. 272 check

**Verdict: no, it is not ready to switch on.** The parser is substantially improved. The most consequential new failure is in the handling of its evidence by the graph.

### 8.1. What has been corrected

I ran thirteen notice tests in memory, excluding the one that creates temporary files. All thirteen passed.

The previous five malformed examples are rejected, including the missing antecedent, mismatched bracket kinds, incorrect bracket order, empty relation expression and incomplete bracketed hypothesis.

The original scope counterexample is still rejected. The simple positive forms returned the expected rule sets. The new requirement for `ending_checked` also operates.

### 8.2. Failures involving legitimate PM notation

#### A. A relative product can be truncated in the evidence

**This is the most serious checking defect.**

I supplied this pair.

| Field | Text |
|---|---|
| Last line | `xRy .≡. xSy` |
| Proposition | `R = S \| T` |

Calling `equality_ending` directly correctly returns the empty set.

I then passed the same evidence through `build_graph.py`'s `readings` in memory, with a p. 272 record and `ending_checked` set to `yes`.

The record contains the proposition `R = S | T`. The function `evidence` splits its input at `" | "`, which is also legitimate notation for a relative product. The recovered proposition becomes `R = S`.

`permits("34.3", "21.43", record, applied=False)` consequently returned **`["N24"]`**.

The two formulas are well formed. Their sides do not match. The corruption occurs between the evidence table and the recognizer.

There is also a converse failure. A legitimate comparison of `x{P | Q}y .≡. xRy` with `P | Q = R` succeeds in `equality_ending` and fails after the evidence is serialized.

This is particularly relevant to ∗34, where relative products are the subject under investigation.

**Required correction:** preserve the fields structurally through validation, or use a lossless encoding. Test the complete path through `readings`, `evidence` and `permits`, with spaces around the product sign.

#### B. Descriptions can require further mathematical work

The recognizer accepts both these pairs.

| Last line | Proposition | Permission returned |
|---|---|---|
| `x∈Rʻu .≡. x∈Sʻv` | `Rʻu = Sʻv` | ∗10·11, ∗20·43 |
| `x(Rʻu)y .≡. x(Sʻv)y` | `Rʻu = Sʻv` | ∗11·11, ∗21·43 |

These can be significant formulas at appropriate types.

The difficulty is that each side can be a description. Pointwise equivalence alone does not establish that the descriptions denote. Two unsuccessful descriptions could make all their positive application assertions false while their equality, with the descriptions eliminated in the equation, fails.

This is exactly the kind of distinction the project has preserved elsewhere in ∗30–∗32.

The p. 272 notice permits the final generalization and extensionality steps. It supplies no further existence or scope theorem. The `ending_checked` attestation currently specifies the last line, types and freshness. It should expressly require verification of the applicability of extensionality to the actual expressions, including any additional description obligations.

The recognizer could conservatively refuse descriptive operands until those obligations are separately recorded.

#### C. Conservative rejections of valid forms

I also found that legitimate forms can be rejected.

- A primed relation letter, as in `xR′y .≡. xSy`.
- A class abstraction with an internal equality, as in `x∈ẑ(z=a) .≡. x∈β`, compared with `ẑ(z=a)=β`.
- The previously recognized case of a letter occurring only bound in the hypothesis.

The abstraction failure comes from splitting on every equality sign, without regard to bracket depth. A top-level equality should be identified structurally.

A conservative refusal can be tolerable if there is a documented procedure for reviewing and recording an equivalent normalized form. The standard currently asks for the expressions as printed, while the code proposes renaming bound variables in the record. Preserve the transcription in a separate field if normalization is needed.

### 8.3. Failures requiring malformed input

I obtained positive permissions for the following additional examples.

| Last line | Proposition |
|---|---|
| `Hp .⊃: xRy .≡. xSy` | `(p,,q) .⊃. R=S` |
| `Hp .⊃: xRy .≡. xSy` | `⊢⊢ .⊃. R=S` |
| `x∈α,,β .≡. x∈γ` | `α,,β=γ` |
| `x{P,R}y .≡. xSy` | `{P,R}=S` |

The grammar permits repeated commas through its treatment of separators and accepts some material whose syntactic role has not been established.

These cases have lower priority than §8.2A. They should still be included in the regression suite.

### 8.4. N22 and the extent of automated verification

The previous counterexample `CnvʻP = Q` is now refused even with the classes attestation. The additional `stands_behind` check is useful.

I could still get `sgʻR = gsʻS` through `class_transfer` by falsely recording the identity as one between classes. The code cannot establish its types. Section 4.8 now says so plainly.

I would accept that limitation for N22, provided the human verification of the identity and its uses is actually completed. The corrections in §2.4 are relevant to that requirement.

### 8.5. Recommendation for N24

Before enabling the notice:

1. Correct the loss of relative-product expressions in the evidence.
2. Add an explicit check for outstanding description and scope obligations.
3. Recognize the top-level equality without splitting internal equalities.
4. Preserve original wording alongside any normalized evidence.
5. Add the positive and negative regression cases above, including tests through the graph builder.
6. Review the first actual proposed applications individually.

The [transcription of p. 272](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm) confirms the intended forms and the inclusion of analogous class endings. ∗34·3 is the inclusive starting point of the notice. Its own conclusion is an equivalence about nonemptiness, so it does not itself require an N24 equality permission.

**Sources:** `14095126`, `Research/Dependencies/graph/inherited.py`, particularly `in_brackets`, `outside`, `well_formed`, `main_connective`, `under_hypothesis`, `equality_ending`, `class_transfer`, `evidence` and `permits`; `build_graph.py`, `readings` and `stands_behind`; `Tests/test_dependency_graph.py`. `bbf9fff9`, `STANDARD.md` §4.8. `8296644f`, package §6, rows 36–37.

## 9. Should the work proceed to ∗33?

**Yes, provisionally.**

I would attach the following conditions.

1. **Retain the submitted ∗32 classifications** pending any specific decision on the orientation of class identities under N22. Preserve both readings and their numerical consequences.
2. **Complete the ∗32 route records**, particularly the missing T3 rows, the two-operand N22 transfers, the account of the joined equations and the distinction between the historical routes and the Lean executions.
3. **Apply N22 individually in ∗33.** Require the established class identity, its actual citation or explicitly authorized substitute, the transferred property, the verified Lean execution and the applicable scopes. Continue to exclude relation descriptions.
4. **Keep N24 disabled** until the defects in §8 are corrected and reviewed. This need not delay ∗33.
5. **Continue all four fidelity and derivability records and the separate inheritance readings.** Correct the ∗31·34 alternative-dependency issue and reconcile the ∗32 page references.
6. **Preserve the historical and mathematical qualifications.** In particular, keep separate the existence of a class, its nonemptiness, the existence of a described term, the existence of a relation description and the restrictions on the orders of argument types. These distinctions will matter immediately in the treatment of domains and fields.

I found no mathematical defect that warrants suspending the programme before ∗33. The evidence corrections should accompany the next stage, and the N22 requirements should be settled before relying on that notice in a new EXACT route.

## Verification boundary

**I verified independently** the relevant correction diffs, the standard at its head, the ∗32 formulations and principal proof constructions, the route registers, the public transcription, the inherited classes and deciding sources, the individual unaudited dependencies, and the in-memory graph checks described above. I also ran selected committed tests concerning the source differences, superseded citations, notice applicability and the correspondence of audit steps to graph edges.

**I take from the project's reports** the readings of the Michigan page images, the 1912 errata, the independently unconfirmed corrections to the transcription at ·31 and ·33, and the reported compilation and axiom results.

I did not open the original page scans or the errata volume. I did not run Lean, Lake, the full graph build, the complete test suite, workflow checks or GitHub CI. I did not repeat the earlier historical audits.

No files were changed. Nothing was pushed, merged, commented on or published.

**Overall judgment:** ∗32 can stand as provisional work, subject to the identified record corrections. The graph's present inherited figures stand. N24 requires further correction. I support proceeding to ∗33 under the conditions above.

The start and the provisional interpretation of the standard remain decisions of the coordinator under Jack's delegated authority. This review confers no approval on Jack's behalf.
