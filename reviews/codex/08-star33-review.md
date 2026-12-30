# Review for Jack — ∗33 and the dependency graph

**My main finding is that ∗33 can stand as provisional mathematical work, but I would change one local classification and correct the account of several routes before accepting its fidelity figures.**

I would give ∗33·103 **UNRESOLVED**, with the proposed reconstruction retained separately. PM's notice on p. 262 does not cover F. This has consequences for the inherited classes of ∗33·5 and ·51, and exposes an assumption in the graph's calculation of its two headline figures.

I would retain the narrow interpretation of p. 257 for the present, although ∗33 strengthens the historical case for allowing the reversal of the identity. I found an additional obstacle to the proposed promotion of ∗33·28.

**I would not switch on the p. 272 notice yet.** The former loss of relative products is corrected. I found a further way for a description to pass the check.

I support a provisional start on ∗34, subject to §8 below.

This is a review for Jack. The decisions to start ∗33 and to adopt the provisional rules remain those of the coordinator exercising delegated authority.

## Sources and extent of verification

I use these abbreviated commit references throughout.

| Reference | PR | Commit |
|---|---:|---|
| S33 | 237 | `7ddb14a6` |
| S32 | 234 | `47b0ca86` |
| G33 | 238 | `3c25831c` |
| G32 | 235 | `2292b9b8` |
| Standard | 222 | `6e547d70` |
| Package | 227 | `e3b031d2` |

I read the new Lean source and registers, the relevant correction diffs and the graph source and tables at the specified commits. I used the [Project Gutenberg transcription of PM, first edition](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm), including pp. 260–268 and the passages relevant to the notices and disputed references.

I independently recomputed the inheritance readings and performed the graph tests described below in memory.

I did not open the Michigan page images or the 1912 errata images. I take the project's account of those images as reported evidence. I did not run Lean, Lake, the complete graph build, the complete test suite or GitHub Actions. I made no changes or external communications.

---

## 1. Findings of the ∗32 review

| Finding | Verdict |
|---|---|
| The alternative dependency at ∗31·34 | **Resolved** in G32 and G33. ∗21·18 remains in the explanation, without an edge asserting that it was used. The corresponding corrections at ∗22·32 and ∗23·32 are present. |
| Pages of ∗32·01 and ·02 | **Resolved.** Both are at p. 256 in the corrected records. |
| Summary references at ∗32·12, ·121 and ·19 | **Resolved.** The first two now name p. 256 and the unsupported reference at ·19 has gone. |
| Nine routes missing T3 records | **Resolved.** I found rows at all nine, including the additional existential transformation at ·41. |
| The two halves of ∗32·19 | **Resolved.** The historical generalization and the Lean use of `at_fst` and `q19` are distinguished. |
| Two operands and the left-hand description at ∗32·3–·35 | **Resolved.** The records now distinguish the individual transfers. |
| Turning and joining those equations | **Resolved.** `eqTurn` and the two uses of `eqJoin` are separately recorded. |
| The reconstruction of ∗32·24 | **Resolved.** The account explains what `putK_all` and `f21_3` actually do. |
| Conditions on orders | **Resolved.** Their sufficiency is explicit. |
| Attribution of the citation requirement at ∗32·42 | **Resolved.** It is identified as a project safeguard. |
| Loss of relative products in N24 evidence | **Resolved.** I reproduced the corrected round trip. |
| Descriptions and malformed evidence under N24 | **Partly resolved.** The previous examples are addressed, with further failures described in §7. |
| Preservation of normalized evidence | **Partly resolved.** The fields exist, but the enforcement admits some incomplete records. |

The package's qualification that PR 220 still contains two old alternative edges matters. My finding of resolution concerns the graph under review here.

**Sources verified:** S32, `handover/star32/{ROUTES.md,STATEMENT-FIDELITY.csv,DERIVABILITY.csv,CONCORDANCE.csv,TACIT-STEPS.csv,T4-STEPS.csv}`; G32 and G33, `Research/Dependencies/graph/{build_graph.py,inherited.py,edges.csv,nodes.csv}`; Standard, `handover/fidelity-standard/STANDARD.md` §4.8; Package, §6 rows 39–41.

---

## 2. ∗33

### 2.1. The six conditions

| Condition from the previous review | Verdict | Reason |
|---|---|---|
| 1. Retain the provisional ∗32 classifications and preserve the alternative reading | **Met** | The classes remain unchanged and the alternative is recorded. |
| 2. Complete the ∗32 records | **Met** | The corrections in §1 are present. |
| 3. Apply N22 individually, with the identity, evidence and scope established | **Partly met** | The four recorded applications are identifiable. There are inconsistencies over what counts as a cited identity, and the Lean evidence needs qualification. |
| 4. Keep N24 disabled pending correction and review | **Met** | It remains disabled and contributes nothing to ∗33. |
| 5. Continue the separate registers and inheritance readings | **Met in structure, partly met in content** | All the registers exist. The chosen model at ·103 and some reading edges need correction. |
| 6. Preserve the distinctions concerning existence, descriptions, types and orders | **Met**, with qualifications below | These distinctions are generally handled well, particularly in `Star33Premisses.lean`. |

**Sources:** S33, `handover/star33/{ROUTES.md,SPECIFICATION.md}` and the registers below; S32, corrected handover; G33, `build_graph.py`, `inherited.py`; Standard §§4.7–4.8.

### 2.2. Definitions and statements

**Verdict — the four definitions and the 69 mathematical statements are sound as formalized, subject to the stated textual qualifications.** I found no additional wrong mathematical statement.

The important checks were as follows.

- **∗33·01–·04.** `DOM` with `mD`, `mI` and `mC`, and `EF`, give the required three relations involving classes and the separate relation F involving a term. The disjunction for the field is within the existential quantifier.
- **Types.** The constructions concerning D and ᗡ allow different argument types. Those involving C and F require homogeneity. The change of argument types under converse is accounted for.
- **Descriptions.** `DoD`, `DoE`, `xIn`, `cupX` and `capX` preserve the distinctions between asserting existence, asserting membership and forming a class whose defining function contains descriptions.
- **∗33·24, ·241, ·272, ·28 and ·29.** The interpretation as a conjunction of consecutive equivalences or equalities is justified.
- **∗33·43–·48.** The distinction between an individual described by a relation and a class of referents is maintained. In particular, `ddF` gives the first description the larger scope in ·45, as the note on p. 268 requires.
- **∗33·6, ·61 and ·62.** The left-hand membership is in a class of relations. The right-hand equation has the appropriate class as its first operand.

I independently confirmed the four definitions in the transcription on p. 260. That also supports the project's reading of ·02 against the erroneous second hat in the transcription on p. 262.

The transcription really does lose the `α =` at ·61 and ·62 and has a defective second occurrence of the union at ·45. The mathematical corrections are compelling. For the assertion that the original page already has the right text, I rely on the project's image reading.

The three dotted statements are discussed in §4.

**Sources:** S33, `Research/M3/Star33.lean`, especially `Mk`, `DOM`, `DoD`, `p33_24`, `p33_241`, `p33_272`, `ddF`, `refEqF`, `EF`, `inL` and `star33_01`–`star33_04`; `Research/M3/Star33Kit.lean`; `handover/star33/{SPECIFICATION.md,STATEMENT-FIDELITY.csv}`; [PM transcription, pp. 260–268](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 2.3. The 69 routes

My proposed present totals are:

| Local class | Submitted | My recommendation |
|---|---:|---:|
| EXACT | 7 | 7 |
| EXACT-ANALOGUE | 7 | 7 |
| RECONSTRUCTED | 6 | 6 |
| PARTIAL | 49 | 48 |
| UNRESOLVED | 0 | 1 |
| **Total** | **69** | **69** |

I retain ·264 as RECONSTRUCTED on the condition that the forced exchange is properly recorded. I discuss that finding below.

#### Reading the table

- **E**, **A**, **R**, **P**, **U** denote the five classes above.
- **Q1–Q9** are T3-01–T3-09 in the standard. Thus Q1 is generalization, Q2 generalization under a hypothesis, Q3 instantiation, Q4 existential elimination, Q6 and Q7 carrying implication and equivalence through a universal quantifier, and Q8 and Q9 their existential counterparts.
- **J** means the authorized use of ∗20·43 under p. 221 to turn, join or carry equations, together with the indicated intermediate quantifier reasoning. **M** means the authorized omission of ∗22·34.
- **57** and **59** mean the substantive requirements of ∗20·57 and ∗20·59, respectively. **N22** marks an authorized omission of the former.
- **L** identifies an additional feature of the Lean execution. Ordinary T1 propositional operations and T2 definitional expansions are understood throughout. I name the definitions where their use is material to the judgment.
- A model named in the table supplies the corresponding references, subject to the changes shown. The p. 262 models are historical inferences from the note, with the qualifications in §5.

The table reports the uncited mathematical steps and the permitted transformations. It does not enumerate the internal proof of every previously established lemma.

| ∗33 | Class | Printed route or model, and uncited work |
|---|---|---|
| ·1 | P | ∗21·3 and ·01. Scope of R requires ∗12·11. |
| ·101 | P | ·1 for ᗡ, with ·02. Same scope change. |
| ·102 | P | ·1 for C, with ·03. Same scope change. |
| ·103 | **U** | No printed route. Proposed ∗21·3 with ·04 for F, plus ∗12·11 at R. The model is ours. |
| ·11 | P | ·1, ∗30·3, ∗20·59. Q1 over α. Scope of the abstracted class requires ∗12·1. |
| ·111 | P | ·11 for ᗡ, using ·101. Q1 and the same ∗12·1. |
| ·112 | P | ·11 for C, using ·102. Q1 and the same ∗12·1. |
| ·12 | A | ·11 and ∗14·21 applied to a class description. No additional substantive inference. |
| ·121 | A | ·12 with ·111. |
| ·122 | A | ·12 with ·112. |
| ·123 | P | ∗30·4, ·12. Scope of arbitrary α requires ∗12·1. |
| ·124 | P | ∗30·4, ·121. Same requirement at β. |
| ·125 | P | ∗30·4, printed ∗32·123. Supply ·122 and ∗12·1 at γ. |
| ·13 | P | ·11, ∗20·3 and ∗20·57. Uncited 59. |
| ·131 | P | ·13 for ᗡ, with ·111. Uncited 59. |
| ·132 | P | ·13 for C, with ·112. Uncited 59. |
| ·14 | E | ∗10·24 twice, ·13 and ·131. Propositional combination. |
| ·15 | E | ∗32·18, ∗10·24, ·13. Q1 and the definition of inclusion. |
| ·151 | A | ·15 with ∗32·181 and ·131. Q1. |
| ·152 | R | Extended ·15. M, both ∗32·18 and ·181, ∗10·24 for the disjunction, ·132 and Q1. |
| ·16 | P | ·132, ∗10·42, ·13/131, author-corrected ∗22·34, ∗10·11 and ∗20·43. Missing 57 at C. |
| ·161 | P | ·16, ∗22·58. Missing 57 at D and ᗡ. J with Q7 twice. L uses Q6. |
| ·17 | E | ·14 and ·161. Q3 twice. |
| ·18 | P | ∗22·56 and ·16. Missing 57. J for reversal, substitution and joining, Q7/Q6/Q7. |
| ·181 | P | ∗22·62 and ·16. Missing 57 and ∗22·57. J with Q7 twice. |
| ·182 | P | ·181 with D and ᗡ exchanged. Missing 57. J with Q7 twice. The order now agrees with ∗22·62. |
| ·2 | P | ∗31·11, ∗10·11/281, ·13/131 and ∗20·43. Missing 57 at the two descriptions. |
| ·21 | P | ·2 with the variables and domains interchanged. Missing 57. |
| ·22 | P | ·16, ·2 and ·21. Missing 57 and ∗22·57. Three J operations with Q6. |
| ·24 | E | ·13/131/132, ∗25·5, ∗11·03, ∗11·2 and ∗11·7. Q9 three times. Nonemptiness expands by ∗24·03. |
| ·241 | P | ·24, Transp, ∗24·51, ∗25·51. Missing 57 at the three class descriptions. |
| ·25 | R | ·13, ∗10·281, ∗10·5, ∗10·11. Supply ∗23·33 and ∗22·33 for the two ∗21·33s. Generalization before ∗10·281. |
| ·251 | R | ·25 for ᗡ, with ·131 and the same emendations and generalization. |
| ·252 | R | ·25 for C. Both orientations of the intersection, propositional implication, ∗10·28 in place of ·281, generalization, ·132 and the corrected class intersection. |
| ·26 | P | ·13, author-corrected ∗23·34, ∗10·281/42, ∗22·34, ∗10·11 and ∗20·43. Generalization before ·281. Missing 57. |
| ·261 | P | ·26 for ᗡ. Same generalization and 57. |
| ·262 | P | ·26/261 and ·16. Missing 57, ∗22·57 and ∗22·7. Three J operations with Q6. |
| ·263 | R | ∗23·1, ∗10·28/27, ·13. Q6 twice. Supply ∗22·1 at the last line. |
| ·264 | R | ·263 for ᗡ. Q6 twice. Record the forced ∗11·2 exchange in the analogous execution. |
| ·265 | P | ·263/264, ·16 and ∗22·72. Missing 57 at the four descriptions. J with Q7 twice. L uses Q6. |
| ·27 | P | ·16, ·2 and ·26. Missing 57. Two J operations with Q6. |
| ·271 | P | ·27 with ·21 and ·261. Missing 57 and ∗22·57. Two J operations with Q6. |
| ·272 | P | ·27/271 and ·16. Missing 57 and ∗22·56. J with Q6 to obtain the consecutive equalities. |
| ·28 | P | ∗10·25, ∗25·104, ·13/131, ∗24·14, ·16, ∗22·56. Missing 57 at ∗24·14, 59 twice, and an exchange in the recorded derivation. Two N22 uses, three J operations, Q6/Q7. Supply the dots. |
| ·29 | P | ·241 and ∗21·2. Obtain three null-class identities and join them by J twice with Q6. Reassess the account of 57 and 59. Supply the dots. |
| ·3 | E | ∗32·181 and ·13. Q9, Q7 twice, ∗24·03 and inclusion by definition. |
| ·31 | A | ·3 with ∗32·18 and ·131. Q9 and Q7 twice. |
| ·32 | P | ∗23·33, ·14, ∗22·33, ∗10·24, Transp, ∗11·11/3 and ∗25·15. Missing ∗24·51. Supply the relational dot. |
| ·33 | P | ·32 for ᗡ. Missing ∗24·51. The statement already has the relational dot. |
| ·34 | P | ·161, ∗22·49, ∗24·13 and ·32. Missing 57 and ∗22·44. L uses Q6 twice. |
| ·35 | E | ·13 and ∗10·23. Q7 twice, with the inclusion expanded. |
| ·351 | A | ·35 with ·131. Q7 twice and the forced ∗11·2 exchange, correctly registered. |
| ·352 | P | ·16, ∗22·59, ·35/351 and ∗11·391. Missing 57. J with Q7. |
| ·4 | P | ·13, ∗32·181, ∗24·5, ∗10·11 and ∗20·33. Q9. Missing 57 at D. |
| ·41 | P | ·4 with ·131 and ∗32·18. Q9. Missing 57 at ᗡ. |
| ·42 | P | ·4/41/16, ∗22·391, ∗24·56 and ∗20·15. Missing ∗22·57, 59 twice and 57 at the two arrow descriptions. Two N22 uses, Q1 and J. |
| ·43 | P | ∗30·32 and ·14. Missing ∗30·18 for substitution of Rʻy. |
| ·431 | A | ·43, Simp and ∗10·11/21 twice. Q3. The class quantifier is the authorized higher-type application. L generalizes earlier, by Q6. |
| ·432 | P | ·43, ∗10·11/27 and ∗24·14. Missing 57. |
| ·44 | P | ·43 at the converse, ·2/21. Missing 57 and ∗30·18. J applied twice, Q3, and existential transport in Lean. |
| ·45 | P | ∗30·11 twice, ∗13·195, ∗10·322, ∗5·32, ·14, ∗4·71, ∗11·11/3 and ∗21·43. Missing ∗13·16. Q9, Q4, Q3 twice and M. |
| ·46 | P | ·45 for the converses. Same missing ∗13·16, plus ∗31·11. Q9, Q4, Q3 twice and M. L uses ∗11·2. |
| ·47 | P | ·41, Transp, ∗13·172, ∗4·83, ∗30·41 and ∗32·14. Missing ∗24·51 and 57. M, Q3 and Q2. Account also for extracting membership from ·41 and the Lean equality argument. |
| ·48 | P | ·47 with ·4 and ∗32·15. Same omissions and tacit steps. |
| ·5 | P | ∗32·1, ·103, ·102, ∗11·11 and ∗21·43. Q1. Missing ∗20·15 and ∗20·25. |
| ·51 | E | ·132 and ·103. Propositional combination only. |
| ·6 | P | ∗32·181 and ·123. Missing scope changes by ∗12·1 at α and ∗12·11 at R. |
| ·61 | P | ·6 for ᗡ, with ·124. Same two scope changes. |
| ·62 | P | ·6 for C, with ·125. Same two scope changes. |

**Sources verified for the table:** S33, `Research/M3/{Star33.lean,Star33Kit.lean}`, `handover/star33/{CONCORDANCE.csv,LOCAL-FIDELITY.csv,TACIT-STEPS.csv,T4-STEPS.csv,EXCHANGES.csv}`; Standard §§3–6; [PM transcription, pp. 262–268](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 2.4. Corrections to the route records

#### A. ∗33·28 contains a prohibited exchange

This is the most consequential error in the analysis of the alternative N22 figures.

The two T3 rows for the second half of the first line say:

1. From `(x,y) . xV̇y` take `yV̇x`.
2. Generalize to `(x,y) . yV̇x`.

Taken together these perform an exchange of the two universal quantifiers. The fact that the variables are of one type does not remove that transformation.

The standard explicitly excludes a chain of permitted steps that accomplishes an exchange (§4.1). This is precisely the situation that clause addresses. The source uses `swapped v1`.

Here PM give a demonstration. There is no direction to an analogous proof authorizing the §6 exception.

**Keep PARTIAL even under the proposed wider N22 reading, on the submitted execution.** A genuinely different execution avoiding the exchange would need to be shown and assessed separately.

**Sources:** S33, `Star33.lean`, `p33_28`, lines 623 onward; `TACIT-STEPS.csv`, ·28 first line; Standard §§4, 4.1, 6; [PM transcription, ∗25·104 and ∗33·28](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

#### B. ∗33·264 needs an exchange record

The source explicitly calls `c11_2`. The record says that the exchange is unnecessary on paper because one can instantiate and generalize again.

That explanation encounters the same prohibition. For the corresponding proof using ∗10·28 and ∗10·27, the quantifier over x must be inside the quantifier over y. The hypothesis expanded by ∗23·1 initially supplies the opposite order.

Here PM *do* direct a similar proof. I would admit the exchange under §6, recording the reason in `EXCHANGES.csv`, as at ·351. The prior emendation still determines the local class.

If the project prefers an execution avoiding the exchange, it must demonstrate how it preserves the directed proof without merely decomposing the exchange.

**Sources:** S33, `Star33.lean:331`, `d263`, `LOCAL-FIDELITY.csv`, `CONCORDANCE.csv` and `EXCHANGES.csv`; Standard §§4.1 and 6.

#### C. ∗33·47 and ·48 omit part of the account

At ·47 the record says no identity with a class is cited for ᗡʻR and ᗡʻS. But the proof cites **∗33·41**, the identity of precisely that description with a class. The corresponding model of ·48 uses ·4.

The Lean execution takes that equation through `Is.eq33`, then instantiates the result. In `l47` it also uses `eqK`, `eq43` and a pointwise equality argument to obtain the effect of ∗13·172.

Record the identity that actually is available, its orientation, the conversion to membership and the distinction between the historical ∗13·172 and the Lean execution. The absent identities for the individual arrow descriptions remain a different question.

Both routes remain PARTIAL in any event, including for ∗24·51.

#### D. Other small record corrections

- In the comment above `d123` the requirement at an arbitrary class α should read **∗12·1**. The comment says ∗12·11. The register has the correct arity.
- At ·44, the second transfer in Lean uses `ex_iff` and an instantiation inside the description. Record that execution separately, as was done after the ∗32 review.
- At ·25/251 and ·26/261, the uncited part preceding the cited ∗10·281 is specifically the generalization. The T3 rows give ∗10·11 but label the whole operation Q9. At ·252 the corresponding issue is Q8. Distinguishing the uncited component from the cited rule would improve these records.
- Where `swapped` is used to implement an application of an already available pointwise theorem, distinguish this implementation from an uncited historical exchange. This distinction matters particularly at ·21, ·251, ·252 and ·261.

**Sources:** S33, `Star33.lean`, `d123`, `p33_44`, `l47`, `p33_47`, `p33_48`; `LOCAL-FIDELITY.csv`, `TACIT-STEPS.csv`, `T4-STEPS.csv`.

### 2.5. Inherited classes

**The submitted inheritance calculations reproduce correctly from the submitted registers.** I checked all 597 routes in the assembled audits, using the fetched overlays and the graph code in memory.

The checks of inherited classes and deciding sources, consistency between registers, audited citations and source differences returned no discrepancies. The correspondence of recorded audit steps to reading edges also passed.

For ∗33 I obtained:

| Reading | PARTIAL | EXACT-ANALOGUE |
|---|---:|---:|
| Printed | 68 | 1 |
| With omitted references | 68 | 1 |
| Substituted | 68 | 1 |
| Substituted with omitted references | 68 | 1 |

The exceptional route is ·1.

The different deciding sources are exactly at the three routes ·6/61/62 for omitted references and the ten routes ·241, ·26/261/262, ·27/271/272, ·32/33/34 for substitution.

The reported overall figures also reproduce, **149 of 240** and **172 of 240** locally EXACT routes inheriting PARTIAL, respectively.

There is an important qualification. These results use the audit's choice that ·103 has ·1 behind it. The transcription's index records no reference at ·103.

#### Effect of my proposed classification at ·103

I repeated the calculation in memory with ·103 UNRESOLVED and without its conjectural model as a printed dependency.

| Inherited class in ∗33 | Revised count |
|---|---:|
| PARTIAL | 65 |
| EXACT-ANALOGUE | 1 |
| UNRESOLVED | 2 |
| None | 1 |

This holds under the four readings.

- ·103 itself has no established inherited class.
- ·5 and ·51 inherit UNRESOLVED through ·103.
- Of the seven locally EXACT routes, six inherit PARTIAL and ·51 inherits UNRESOLVED.

Under the standard's weakest-class calculation the overall headline counts become **148 of 240** and **171 of 240**.

There is a graph issue here. `inherited.py:inherits` counts an EXACT route having *any* PARTIAL ancestor. `apart` computes the weakest inherited class. Those agree in the submitted graph because no classed route depends on an UNRESOLVED route. They cease to agree in this example.

The existing consistency check would detect the difference, which is desirable. The two meanings should be distinguished and the statement that no classed route goes back to an UNRESOLVED one should be generated from the data.

**Sources:** G33, `Research/Dependencies/graph/{build_graph.py,inherited.py,INHERITED-FIGURES.md,inheritance-readings.csv,printed-citations.csv,sources.json}`; S33, `INHERITED-FIDELITY.csv` and `ROUTE-CLASSES.csv`; Standard §§2 and 7.

### 2.6. Derivability

**Verdict — the principal claims hold as statements of the theorems, with their qualifications.**

I compared the numbers appearing in the four sufficient-premiss theorems with the derivability register. The sets agree.

| Theorem | Verified scope |
|---|---|
| `star33_red` | 39 propositions concerning D and ᗡ, with expression reducibility at arities 1 and 2. |
| `star33_redC` | The remaining 30, including C and F, under the corresponding assumptions. |
| `star33_order` | 35 propositions with predicative function letters and equal orders of the two argument types. Excludes ·45, ·46, ·6, ·61. |
| `star33_orderC` | 29 homogeneous propositions with predicative function letters. Excludes ·62. |
| `star33_not_free` | The sixteen specified propositions have counterinstances to derivability with reducibility restricted to arities at most one. |
| `star33_1_not_free` | Three further counterinstances, at ·1, ·101 and ·102, with unary expression reducibility supplied. |
| `DoD_needs` | Under its calculus and definition premises, an assertion with the indicated outer description scope implies `hasPhi R`. |

The important qualifications are these.

- The positive results use well-formed, rich contexts and predicative argument types. The order results concern letters supplied by predicative function names.
- The direction of the sufficient order inequality for D is `order b ≤ order a`. For ᗡ it is reversed. The separate results about the relations D, ᗡ, C and F themselves do not require that equality of argument orders.
- The negative examples use a binary function of individuals of order at least two. Their force is a failure of general derivability in the stated experimental calculi.
- The additional three negative results use `Hist G .order .expressions ks`, with unary reducibility and no higher arity supplied. Preserve that precise formulation.
- `DoD_needs` concerns an assertion of the form `DoD W R h`, with the description having the indicated outer scope. The phrase “anything said of DʻR” should be understood in that technical sense. An arbitrary formula containing the string DʻR need not imply its existence.

I independently counted 153, 65 and 39 theorem declarations in the three Lean files, giving 257. The axiom register has the reported distribution of 5, 1, 55 and 196. I found no `sorry`, `admit` or new axiom declaration in those files. I have not independently reproduced the kernel or axiom-checking results.

**Sources:** S33, `Research/M3/Star33Premisses.lean`, particularly `domL_eq`, `d11_order`, `d1_orderD`, `d1_orderI`, `df11_order`, lines 168–327 and 331–449; `handover/star33/{DERIVABILITY.csv,VERIFIED-DECLARATIONS.csv,ROUTES.md}` §5.

---

## 3. The reach of p. 257

### 3.1. Counts

I reproduced the literal counts from the `uncited` column.

**27 routes naming a missing ∗20·57**

·16, ·161, ·18, ·181, ·182, ·2, ·21, ·22, ·241, ·26, ·261, ·262, ·265, ·27, ·271, ·272, ·28, ·29, ·34, ·352, ·4, ·41, ·42, ·432, ·44, ·47 and ·48.

**Five naming a missing ∗20·59**

·13, ·131, ·132, ·28 and ·42.

There are four recorded N22 transfers, two at ·28 and two at ·42.

The five is a count of expressly recorded independent reversal gaps. It is not a count of every reversal performed in the Lean support for the other transfers. In particular `dIs` makes the reversal a regular part of the construction.

The project's arithmetic of three promotions under the first extension and seventeen more under the second is correct **given its listed grounds**. My objection at ·28 reduces the supported number to nineteen on the current executions.

### 3.2. First extension — turning the identity round

**The best case for it has become appreciably stronger.**

The [notice on p. 257](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm) names ∗32·13 as its example, with the description first. ∗20·57 has the opposite orientation. At ∗33·13 the authors actually cite ∗20·57 together with precisely such a description-first identity, ∗33·11.

This is evidence of how PM understood the application. It suggests that they regarded the orientation change as implicit when transferring a property along an established identity.

**The best case against it** is that ∗20·59 remains an independently numbered proposition. PM have cited it when establishing those identities. The notice names ∗20·57 alone. At ·13, indeed, they have expressly cited ∗20·57, so the omission in dispute there is exclusively the omission of the other proposition.

**My judgment:** retain the present strict rule for now. Record the new passage as affirmative evidence for a carefully limited amendment. It is stronger evidence than we had at ∗32.

If the project adopts that amendment, I would confine it to the orientation required for a particular application of ∗20·57, with the identity expressly available, its conversion demonstrated and ∗20·59 retained as an omitted source.

On that amendment alone, ·13 becomes EXACT and ·131 and ·132 EXACT-ANALOGUE. The same reasoning would apply to ∗32·18 and ·181. Nothing reaches back before the notice.

### 3.3. Second extension — dispensing with citation of the identity

**The best case for it** is PM's requirement that the identity have been shown. The wording admits an earlier proof. The repeated reliance on the results of ·13/131/132, without repeatedly printing ·11/111/112, is substantial evidence of their practice.

**The best case against it** is that an auditor then has to supply a supporting proposition which the particular demonstration has not identified. This matters especially when several representations of a description are available, or when the representation has its own scope or reducibility requirements.

∗33·13 itself shows that the general custom of omission coexists with explicit reference to the identity and to ∗20·57. The assertion that ∗33·11 is *never* cited when a property is asserted needs a qualification for this very application.

**My judgment:** retain the citation safeguard. The evidence supports the historical plausibility of leaving the identity implicit, but it does not yet establish a sufficiently determinate permission for the fidelity standard.

This remains a project rule. It is correctly identified as such in the revised §4.8.

### 3.4. Is the present rule applied evenly?

**Partly.**

The use of N22 at ·28 and ·42 is defensible as a division of the work into an authorized property transfer and an unauthorized reversal. Both routes retain other gaps.

I would correct or clarify three points.

1. **·47 and ·48.** As explained in §2.4, the cited ·41 and its analogue ·4 are description-to-class identities. The register should distinguish the identity available for the domain description from the missing identities of the arrow descriptions.

2. **·29.** The references ·241 and ∗21·2 generate three identities with Λ. The Lean proof explicitly obtains `n1`, `n2`, `n3` before joining them. Explain why that availability differs from the obtained identities at ·28. There is a defensible distinction in that ·28 actually prints the intermediate identities and ·29 prints only the references. If this is the deciding distinction, state it. The orientation and scope of the resulting identities should be accounted for either way.

3. **The Lean evidence at ·28 and ·42.** `Is.toF` and `Is.eq33` are useful verified implementations of the transfers, but their `Is` arguments already contain information about the descriptions. At ·42, for example, the equation ·4 is consumed via an `Is` built through the general domain construction. The records should say that the historical identity and the supporting Lean construction are different levels of evidence. Merely finding the indicated lemma in the dependency tree establishes less than the whole historical explanation.

The comparison with ∗32·42 otherwise supports the continued safeguard. That proof has a membership equivalence available where the class identity has not been cited.

### 3.5. Consequences of the widest reading

With the project's submitted classes as the starting point, and retaining the additional difficulty at ·28, my corresponding hypothetical totals would be:

| Reading | E | A | R | P |
|---|---:|---:|---:|---:|
| Submitted | 7 | 7 | 6 | 49 |
| Orientation extension | 8 | 9 | 6 | 46 |
| Both extensions, retaining ·28 PARTIAL | 19 | 13 | 7 | 30 |

My separate recommendation on ·103 would move one of the PARTIAL entries in each row to UNRESOLVED. Any actual adoption would require recomputation of the deciding sources as well.

**Sources:** S33, `ROUTES.md` §3, `LOCAL-FIDELITY.csv`, `T4-STEPS.csv`, `Star33.lean` (`dIs`, `p33_28`, `p33_29`, `p33_42`, `p33_47`, `p33_48`), `Star33Kit.lean` (`Is.mem`, `Is.eq33`, `Is.eq43`, `Is.toF`); S32, corrected ∗32 records; Standard §4.8; [PM transcription, pp. 257, 262–268](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

---

## 4. Emendations

| Place | Verdict | Reason |
|---|---|---|
| ·28 | **Accept** | D and C take relations as arguments. Their V must be dotted. The demonstration supplies the intended types throughout. |
| ·29 | **Accept** | The Λ occurring as the argument of D and ᗡ must denote the null relation. The final Λ denotes the null class. |
| ·32 | **Accept** | The left-hand intersection of domains is a class. The right-hand intersection of relations requires the null relation. |
| ·125 | **Accept ∗33·122 as the conjectural correction** | ∗32·123 does not exist. The parallel ·123 and ·124 use the corresponding existence theorems. ·122 supplies exactly the required premiss. |
| ·25, second line | **Accept ∗23·33 provisionally** | It gives the membership condition for the relational intersection. The neighbouring author-corrected ·26 strongly supports the diagnosis. |
| ·25, fifth line | **Accept ∗22·33 provisionally** | The line concerns an intersection of classes. ∗21·33 cannot supply it. |
| ·263, last line | **Accept ∗22·1** | The conclusion concerns inclusion of classes. The relevant definitional expansion confirms it. |

The transcription supports the existence of the disputed readings. I have not checked the page images or the completeness of the 1912 errata independently.

### ∗33·25

**I prefer RECONSTRUCTED with the two emendations.**

The two corrected citations give a coherent line-by-line derivation. The alternative account, using ∗21·33 with the definition and an uncited ∗21·2 in the second line, then treating the second ∗21·33 as idle, is mathematically available. It requires a less satisfactory explanation of the pair of references.

The project is right to retain that alternative and its PARTIAL classification in the history.

I would apply the same editorial judgment to ·251 and ·252. In ·252 the change from an equivalence to an implication is essential and correctly recognized.

The author-corrected references at ·16 and ·26 should continue to be distinguished from these conjectures. The corresponding entries in the graph's `CORRECTED` mapping agree with the project's account.

**Sources:** S33, `SPECIFICATION.md` §1, `STATEMENT-FIDELITY.csv`, `CONCORDANCE.csv`, `LOCAL-FIDELITY.csv`, `Star33.lean` (`d25`, `p33_252`, `d263`, `p33_28`, `p33_29`, `p33_32`); G33, `build_graph.py`, `CORRECTED`, `ON_THE_PAGE`, `NOT_IN_PM`; Standard §4.7; [PM transcription, pp. 263–266](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

---

## 5. Other open questions

### 5.1. ∗22·33 and ∗22·34 at descriptions

**I accept the project's historical reading, with a qualification about the Lean proof.**

With the smallest scopes, membership in the indicated union is membership in an abstract whose defining function is the disjunction of the two membership assertions. The intersection works in the same way. Applying ∗20·3 to that whole abstract is a sound reading of the membership law. It does not by itself assert that either operand has an arbitrary property of classes.

Consequently, I would not lower ·25, ·251, ·252 or ·152 on this ground.

There is nevertheless an important distinction in the source:

- `Is.cup34` and `Is.cap33` use `f20_3`.
- The reducibility instances `redCup` and `redCap` use `I.mem` and `J.mem`.
- Those membership lemmas are themselves applications of ∗20·57.

The historical distinction is defensible. An assertion that the Lean derivation nowhere uses the transfer would be too strong. The current explanation should explicitly disclose this supporting use, and distinguish it from transferring the property asserted in PM's demonstration.

This distinction will recur immediately in ∗34.

**Sources:** S33, `Star33Kit.lean`, `cupX`, `capX`, `Is.mem`, `Is.redCup`, `Is.redCap`, `Is.cup34`, `Is.cap33`; `ROUTES.md` §3; `SPECIFICATION.md` §§3 and 6.

### 5.2. ∗33·103

**UNRESOLVED is the better historical classification.**

The proposed proof is a reasonable mathematical reconstruction. It uses ∗21·3 at the relation of a term to a relation, the definition ·04 and a substantive change of scope.

But the question being classified is which demonstration of PM this proof follows. There is no printed demonstration, no reference and no applicable direction to the demonstration of ·1. PM have expressly confined the relevant p. 262 note to ᗡ and C.

The precedent concerning other propositions with nothing printed should be examined separately if necessary. It does not supply the missing historical evidence here.

Retain `p33_103`, the suggested model and the account of the scope change. Label the model conjectural. Remove ·1 from the printed-dependency treatment of ·103.

The proposition remains proved subject to its premises. Its mathematical status is unaffected.

**Sources:** S33, `Star33.lean`, `p33_103`, lines 1004 onward; `LOCAL-FIDELITY.csv`, `ROUTE-CLASSES.csv`, `ROUTES.md` §6; G33, `printed-citations.csv` and `build_graph.py:KNOWN_DIFFERENCES`; Standard §§1–2, 4.3 and 7; `handover/cc-126/CLASSIFICATION.md` §2 at `6e547d70`.

### 5.3. The note of p. 262

**Accept its use at the twelve named routes, as authority to seek the corresponding demonstration.**

The [p. 262 note](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm) expressly identifies the subject matter and states that the proofs are often omitted owing to their similarity to those for D. That is sufficient textual direction for the project to test the analogous routes.

The twelve applications are:

- ·101, ·102
- ·111, ·112
- ·121, ·122
- ·131, ·132
- ·151, ·152
- ·61, ·62

The note does not determine the success of the analogy in every case. In particular, it does not remove the additional work at ·152, erase the scope changes at ·101/102 or ·61/62, or authorize an extension to F.

The submitted classifications of these twelve reflect that limitation reasonably.

**Sources:** S33, `ROUTES.md` §2, `CONCORDANCE.csv`, `LOCAL-FIDELITY.csv`; Standard §4.3.

---

## 6. The change to `audited_citations`

**Verdict — appropriate for the immediate case, insufficient as a general rule. There is also a separate defect in the generated reading edges.**

### 6.1. The changed check

The immediate problem is genuine. At ∗33·34 the concordance says that the uncited step is implemented in Lean by `Syll`. That word must not automatically become a printed citation.

The new expression removes everything from `uncited: ` to the next vertical bar before comparing named propositions. It is applied to the concatenation of the concordance entries and the separately supplied printed list.

I tested the following changes in memory:

- Moving `Transp` after `uncited:` at ·32, while retaining it in the printed list, produced no discrepancy.
- Adding `Syll` in the same uncited portion also produced no discrepancy.
- Putting `Syll` after a vertical bar produced a discrepancy.
- Removing the genuine `Transp` from the printed list as well produced discrepancies against the index and the full audit.

The independent comparisons therefore provide useful protection. The new expression does not, on the present records, conceal a missing indexed citation altogether.

It can, however, conceal the attribution of a printed name within a concordance entry. It also gives the vertical bar a structural meaning in a field that may contain PM's relative product. The earlier N24 correction is a reason to avoid this convention again.

I recommend separate structured fields for printed references, omitted references, supplied steps and Lean implementation notes. At minimum, apply the exclusion to a defined annotation within an individual concordance row.

### 6.2. Spurious “used, not cited” edges

This is a separate and presently observable error.

`build_graph.py:readings` collects numbers from the prose of `uncited`. Consequently, a number identifying **where** an omission occurs can itself become an uncited dependency.

I found these seven overlaps in the ∗33 records and generated edges:

| Route | Also recorded as used but uncited |
|---|---|
| ·271 | ∗33·27 |
| ·28 | ∗24·14 |
| ·34 | ∗22·49 |
| ·352 | ∗22·59 |
| ·42 | ∗24·56 |
| ·45 | ∗13·195 |
| ·46 | ∗33·45 |

For example, ∗13·195 in the phrase explaining that ∗13·16 is needed before ∗13·195 is a location in the proof. PM expressly cite ∗13·195.

The model references at ·271 and ·46 also need their distinct role preserved.

The converse problem occurs when an `uncited` field begins `as in`. The entire field is skipped, even if it expressly names a qualifying omission or a departure from the model. The treatment of ·182 is particularly instructive because its explanation excludes the model's ∗22·57.

These are defects in the explanatory reading layer. They do not invalidate the four submitted inherited-class calculations, which I reproduced separately.

**Sources verified:** G33, `Research/Dependencies/graph/{build_graph.py,edges.csv,printed-citations.csv}`, functions `audited_citations` and `readings`; S33, `CONCORDANCE.csv` and `ROUTE-CLASSES.csv`. I performed the mutation tests in memory.

---

## 7. The p. 272 check

**Verdict — keep N24 switched off pending a short further correction.**

The change since G32 is a substantial improvement. The JSON representation correctly removes the previous ambiguity involving the relative-product sign.

I exercised the complete evidence path using CSV records created in memory, passing them through `build_graph.readings`, `inherited.evidence` and `inherited.permits`. I used `applied=False` to inspect prospective eligibility and checked the ordinary disabled result separately.

### 7.1. Cases now handled correctly

| Evidence or test | Result |
|---|---|
| `xRy .≡. xSy` for `R = S` | Accepts the two appropriate relation references. |
| `Hp .⊃: xRy .≡. xSy` for `p .⊃. R = S` | Also accepts ∗11·3. |
| Unconditional class equality | Accepts ∗10·11 and ∗20·43, rejects ∗10·21. |
| Conditional class equality | Accepts the additional ∗10·21. |
| `xRy .≡. xSy` for `R = S \| T` | Rejects. The complete product survives the round trip. |
| `x(P \| Q)y .≡. xRy` for `P \| Q = R` | Accepts. |
| `xR′y .≡. xSy` for `R′ = S` | Accepts. |
| `x∈ẑ(z=a) .≡. x∈β` for `ẑ(z=a)=β` | Accepts. The nested equality is preserved. |
| Description explicitly marked by `ʻ` or `℩` | Rejects the cases tested. |
| Reversed equation, changed scope of implication, unresolved obligations | Rejects. |
| Previous doubled commas, incompatible relation lists and repeated assertion signs | Rejects. |

The ordinary applied path gave no N24 authorization in these tests.

### 7.2. A failure involving the project's own mathematical notation

The check rejects `℩` and the descriptive-function mark `ʻ`. It does not reject the upright Greek iota `ι`.

That distinction matters because the standard itself writes descriptions with the upright character, including its statement of ∗20·57.

I passed the following pair through the complete prospective evidence path:

```text
x∈(ια)(fα) .≡. x∈(ιβ)(gβ)
(ια)(fα) = (ιβ)(gβ)
```

With the ordinary affirmative attestation and `ending_obligations` set to `none`, it authorized N24 for both ∗10·11 and ∗20·43.

The corresponding expression with `℩` was rejected.

This is the mathematical problem identified in the preceding review. If both descriptions fail to describe, the two membership assertions can agree without the asserted equality following.

The historical typography and the project's transcription conventions should be reconciled explicitly. A correctly intended transcription in notation already used by the project must not bypass the description restriction.

### 7.3. Legitimate expressions conservatively rejected

Two examples:

- A primed relation written with an ASCII apostrophe instead of `′` is refused.
- A bound variable inside an abstract which has the same printed letter as the external membership variable is refused, even when bound-variable renaming would remove the conflict.

The latter is a defensible limitation. The standard now permits a normalized record alongside the original. These are reasons to make normalization precise, and do not by themselves threaten the soundness of an accepted ending.

### 7.4. Malformed evidence and incomplete attestations

I obtained prospective authorization for such pairs as:

```text
x(P=Q)y .≡. xSy
(P=Q)=S
```

and

```text
x∈α∈γ .≡. x∈β
α∈γ=β
```

The expressions put a formula where the comparison requires a relation or a class. Other examples involving a bracketed implication in the place of a class also passed.

These failures require malformed or incorrectly typed evidence. The checker expressly leaves typing to the auditor, so I attach less weight to them than to §7.2.

There is a further attestation issue. The condition requiring original wording detects the literal lowercase string `normalized`. Both `yes, Normalized` and `yes, normalised` passed without the original wording. A record containing an unrelated string in `ending_as_printed` also passes the presence check.

The latter illustrates an unavoidable boundary. Human review must establish that the normalized form preserves the original. The checker can require a proper record of that review.

The similar N22 limitation remains. An identity such as `sgʻR=gsʻS` can still pass if an auditor wrongly labels the expressions as classes. The revised standard properly acknowledges this limitation.

### 7.5. Shortest list before switching on

1. **Recognize all admitted description spellings**, including the project's `ι` notation, or require an unambiguous canonical transcription and reject other spellings.
2. **Make normalization an explicit structured choice**, requiring original wording whenever normalization is selected. Do not infer it from a case-sensitive substring in prose.
3. **Reject obvious formula-for-term substitutions**, or expressly restrict the accepted grammar to the supported equality-ending forms and require the first live examples to be individually checked for type, scope, freshness and existence.
4. Add the above cases to the full-path regression tests and review the first proposed applications individually.

The notice's starting position remains correct. It is available prospectively from ∗34·3 inclusive. The proposition ∗34·3 itself proves a nonemptiness equivalence, so it does not thereby acquire an equality-ending permission.

Before that point, the missing ∗21·43 at ∗34·25, for example, cannot be excused by p. 272.

**Sources:** G33 and G32, `Research/Dependencies/graph/inherited.py`, especially `known_signs`, `shaped`, `sides_of`, `main_connective`, `equality_ending`, `with_evidence`, `parted`, `ending_vouched`, `permits`; `build_graph.py:readings`; `Tests/test_dependency_graph.py`; Standard §4.8; [PM transcription, p. 272](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

---

## 8. Should ∗34 begin?

**Yes, provisionally.** I would attach the following six conditions.

1. **Correct the historical status of ∗33·103.** Retain the reconstruction and its Lean theorem. Separate the conjectured model from the historical dependency graph, and recompute the inherited classes, including ·5 and ·51. Address the distinction between any PARTIAL ancestor and the weakest inherited class.

2. **Complete the route corrections.** In particular, record the exchange at ·264, correct the prohibited exchange treatment at ·28, and distinguish the identities and Lean executions at ·29, ·42, ·47 and ·48. Correct the arity in the comment at `d123`.

3. **Preserve the narrow N22 rule pending a specific decision.** Keep the two possible extensions separately documented. If the orientation exception is adopted, apply it consistently to ∗32 and ∗33 and retain its omitted dependencies.

4. **Keep N24 disabled until §7 is addressed.** This need not delay the beginning of ∗34. Review the first proposed uses of the notice before allowing a class to depend upon it.

5. **Correct the graph's attribution of uncited steps.** Preserve printed, analogous, supplied, omitted and Lean-only dependencies separately. Continue the four inherited readings and the separate mathematical and historical registers.

6. **Preserve the mathematical qualifications in the relative-product work.** Pay particular attention to the type of the middle variable, the order restrictions required for comprehension, the difference between descriptions and class abstracts, and any movement of quantifiers or changes of scope. Continue to report the experimental character of the calculi.

The first two conditions concern corrections to the existing work. The remaining conditions govern both the preparation and conduct of ∗34.

**Sources:** S33, `ROUTES.md` §§3–7 and the Lean files; G33, `build_graph.py`, `inherited.py`, `INHERITED-FIGURES.md`; Standard §§4.1, 4.3, 4.7, 4.8, 6 and 7; Package §6 rows 39–41.

---

## Overall judgment

**∗33 can stand as provisional work.** The mathematical formalization is substantial, the derivability results are carefully qualified, and the submitted inheritance calculations are reproducible.

The principal corrections are historical and evidential. I would change ·103 to UNRESOLVED, correct the exchange records and their consequences, repair the explanatory graph edges, and keep the p. 272 permission disabled until the remaining description check is corrected.

I support proceeding provisionally to ∗34 under the conditions above. The decision belongs to the project's authorized decision-maker.

Nothing in this review authorizes merging or publication.
