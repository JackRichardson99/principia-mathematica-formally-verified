# Review for Jack — ∗34 and the dependency graph

**My main finding is that ∗34 can stand as provisional work.** I found no mathematical statement that needs changing beyond the emendations already adopted. I reproduce the submitted local classification of **15 EXACT, 2 EXACT-ANALOGUE, 4 RECONSTRUCTED and 32 PARTIAL**, subject to corrections to the evidence supporting several of those classifications.

The most important corrections are these.

1. **∗34·83 has a spurious dependency on ∗20·59.** The cited ∗32·111 already has the class first. The mistake occurs in the audit, the Lean commentary and the graph. The proposition remains PARTIAL.
2. **∗34·63 does not follow every printed line as claimed.** The distinction between the converse relation and its descriptive expression matters here. The proposition remains PARTIAL.
3. **The T3 record is incomplete**, particularly at ∗34·4 and ·51. There is also a misleading account of the exchange at ·28.
4. **The new treatment of prose references in `models_in_the_text` gets the present examples right, but can conceal a future omission.**
5. The p. 272 check is substantially improved. I support its prospective use as a check on individually audited evidence, subject to the qualifications in §4.

I support a provisional start on ∗35 under the conditions in §7. This is a review for Jack. It is not an authorization, a merge decision or an approval on Jack's behalf.

## Sources and extent of verification

I use the following abbreviations throughout.

| Reference | Commit | Files inspected |
|---|---|---|
| S34 | `7ae853e2` | `Research/M3/Star34.lean`, `Star34Kit.lean`, `Star34Premisses.lean`, and the new records in `handover/star34/` |
| S33 | `24b063e0` | Correction diff from `7ddb14a6`, corrected ∗33 records and relevant earlier statement records |
| G34 | `33bdfef3` | `Research/Dependencies/graph/` including `build_graph.py`, `inherited.py`, `impact.py`, graph tables and `Tests/test_dependency_graph.py` |
| G33 | `fe313c65` | Graph correction diff from `3c25831c` and the preceding search implementation |
| Standard | `6e788d8f` | `handover/fidelity-standard/STANDARD.md`, including the changes from `6e547d70` |
| Package | `51b149cd` | `handover/cc-190/CC-190-REVIEW-PACKAGE.md`, particularly §6, rows 42–44 |

I also consulted my preceding review in `../star33-review-reply.md`.

**Independent checks.** I compared the new Lean declarations, proof executions and registers, read the public transcription of ∗34, recomputed the graph readings from the audit tables, and exercised the graph code and the replacement search in memory. I used the fetched commits through `git show`.

**Limits.** I did not see the page images or the original errata sheet. I did not run Lean, Lake, the repository's complete test suite, the file-generating graph build or GitHub's checks. I therefore distinguish source-level verification from successful elaboration and kernel checking. I have no independent result for PR 240's outstanding GitHub checks.

Nothing was changed, pushed, commented on, merged or published.

---

## 1. Findings of the ∗33 review

| Finding | Verdict |
|---|---|
| ∗33·103 lacks sufficient evidence for its historical model | **Resolved.** UNRESOLVED, with the conjectured reconstruction retained separately. |
| Consequences at ∗33·5 and ·51 | **Resolved.** Both inherit UNRESOLVED through ·103. |
| A route with both UNRESOLVED and PARTIAL ancestors | **Resolved.** UNRESOLVED is the weakest inherited class. Having a PARTIAL ancestor is now the separate measure used for impact calculations. |
| ∗33·28 performs a prohibited exchange | **Resolved.** ∗11·2 is recorded as wanting. The route remains PARTIAL on the widest proposed reading of p. 257. |
| ∗33·264 needs a record of its forced exchange | **Resolved.** The exchange and its justification are in `EXCHANGES.csv`. |
| ∗33·47 and ·48 use cited domain identities | **Resolved.** Four transfers under p. 257 are recorded, with the further ∗20·59 and ∗20·3 requirements distinguished. |
| ∗33·28, ·29 and ·42 require distinctions between identity, transfer and Lean implementation | **Resolved.** The revised explanations give those distinctions. |
| Generalization preceding cited quantifier rules | **Resolved.** The relevant rows now identify T3-01 as the uncited component. |
| Lean-only exchanges, instantiations and the execution at ·44 | **Resolved.** They are separately recorded. |
| `redCup`, `redCap`, the scope qualification on `DoD_needs`, and the arity in `d123` | **Resolved.** The corrected explanations agree with the source. |
| The two possible extensions of N22 | **Resolved as a record of the alternatives.** Neither extension has been adopted. The corrected widest calculation frees 19 routes. |
| `audited_citations` could lose printed names in explanatory prose | **Resolved for the new structured records.** `printed_here` is compared separately with the index. |
| Seven false uncited overlaps and the treatment of “as in” omissions | **Resolved.** The new `uncited_numbers` records separate operative omissions from explanatory comparisons. |
| Remaining p. 272 defects | **Substantially resolved.** See §4 for the remaining limitations and conditions of use. |

I tested the structured citation check by removing `Transp` from the `printed_here` record at ∗33·32. It reported the discrepancy. Reintroducing ∗24·14 as an uncited dependency at ·28 was also rejected.

### Two counting qualifications

I reproduced the distinction that originally prompted the UNRESOLVED finding.

| Through | EXACT routes | Inherit PARTIAL, printed | Have a PARTIAL ancestor, printed | Inherit PARTIAL, with omissions | Have a PARTIAL ancestor, with omissions |
|---|---:|---:|---:|---:|---:|
| ∗33 | 240 | 148 | 149 | 171 | 172 |
| ∗34 | 255 | 159 | 160 | 182 | 183 |

The difference is one EXACT route, ∗33·51.

Package row 42 needs a small clarification. **114 and 137 are the figures through ∗25.** The two counting methods continue to agree through ∗32, where the corresponding figures are 142 and 165 of 233 EXACT routes. The sentence should distinguish the range of agreement from the range of the quoted figures.

The Standard's N22 alternatives explicitly retain the figures for the originally submitted ∗33 classification. That historical qualification is appropriate. It should now also give, or point directly to, the corrected calculation including UNRESOLVED.

**Sources verified:** S33, `ROUTES.md` §§3, 5, 9, `ROUTE-CLASSES.csv`, `CONCORDANCE.csv`, `TACIT-STEPS.csv`, `T4-STEPS.csv`, `EXCHANGES.csv`; G33 and G34, `build_graph.py`, `impact.py`, `inherited.py`; Standard §§4.8, 7; Package §6, rows 42–44.

## 2. ∗34

### 2.1. The six conditions

| Condition from my preceding §8 | Verdict | Reason |
|---|---|---|
| 1. Correct ∗33·103 and its inheritance | **Met** | The conjectured model is separated and the two counting methods are distinguished. |
| 2. Complete the other ∗33 route corrections | **Met** | The specific corrections are present in S33. |
| 3. Preserve narrow N22 | **Met** | The rule has been preserved. Its application at ∗34·83 needs correction. |
| 4. Keep N24 disabled pending review | **Met** | It remains disabled. No ∗34 classification relies on it. |
| 5. Preserve separate dependency categories and four inherited readings | **Partly met** | The machinery works and the calculations reproduce. Several new historical and implementation steps need correcting or adding. |
| 6. Preserve the mathematical qualifications | **Met in substance** | The types, orders, scopes and experimental calculus qualifications are substantially correct. The exchange and description qualifications below remain important. |

### 2.2. Definitions and statements

**Verdict — the four definitions and the 53 propositions are mathematically acceptable on the recorded readings.**

I checked the definitions against their Lean implementations, including that the definitions of the second and third powers are proved together in `star34_02`.

| Definition | Reading verified |
|---|---|
| ∗34·01 | Relational composition, with the shared middle variable existentially bound |
| ∗34·02 | \(R^2=R\mid R\) |
| ∗34·03 | \(R^3=R^2\mid R\) |
| ∗34·22 | The three-factor product associates to the left by definition |

The principal type and scope decisions are right.

- A product can have three different argument types, with the intermediate type common to the two factors.
- The associative law and the appropriate three-factor propositions allow four argument types.
- Squaring and cubing require a homogeneous relation.
- The field of a product at ·37 requires the outer types to agree. The two individual factors need not both be homogeneous.
- The products with a converse at ·7–·703 are homogeneous even for heterogeneous original relations.
- The descriptive expressions at ·4–·42 retain the nested scopes. In particular, the whole equation falls within the universal hypothesis at ·42.
- The equality chain at ·8 and the descriptive equalities at ·83–·85 have the appropriate conjunctive and scope readings.

The three statement emendations leave **50 propositions as printed and three proved on corrected readings**, as the register says.

I counted 149 theorem declarations in the three new Lean files. I checked the theorem and premise groupings at source level. The reported axiom distribution and successful kernel checks remain project results.

**Sources verified:** S34, `Star34.lean`, especially lines 29–31 and the `p34_…` statements; `Star34Kit.lean`; `SPECIFICATION.md` §§2–6; `STATEMENT-FIDELITY.csv` and `DERIVABILITY.csv`.

### 2.3. All 53 routes

I reproduce the three forms of printed direction, comprising 32 demonstrations, 15 reference-only routes and six directed analogies.

The following is my route-by-route verdict.

- **E** = EXACT, **A** = EXACT-ANALOGUE, **R** = RECONSTRUCTED, **P** = PARTIAL.
- **Q1–Q9** are T3-01 through T3-09 respectively. They cover generalization, conditional generalization, instantiation, existential elimination, existential introduction, and the four transports of implication or equivalence through universal or existential quantification.
- **C** denotes the permitted omission of ∗20·43 under p. 221. **D** denotes the permitted omission of ∗20·57 under p. 257.
- **L** identifies a step belonging to the Lean execution alone.
- Numbers in the rightmost column are substantive omissions unless marked as emendations, cited exchanges or permitted steps. I omit the leading ∗ there for compactness.

Ordinary T1 propositional reasoning and the T2 definitional expansions recorded in `LOCAL-FIDELITY.csv` are accepted throughout. The table identifies the additional operations, including the corrections I require. Repeated uses are indicated where relevant.

| ∗34 | Class | Permitted, uncited or Lean-only steps | Other grounds and verdict |
|---|---|---|---|
| ·1 | E | T2 | Direct application of 21·3 to the product abstract. |
| ·11 | E | Q9 twice | Accept the intersection as the class abstract obtained from the two descriptions. |
| ·12 | R | Q1 | Emend the argument of the second arrow. |
| ·2 | P | Q9 | 21·57 for the converse description. |
| ·202 | E | T2 | The product itself is a relation. The cited 31·131 operates inside it. |
| ·203 | A | As ·202 | The corresponding directed proof works. |
| ·21 | E | Q1 twice | The rearrangement of the middle variables is cited through 11·6. |
| ·23 | E | Q9 | The one-way inclusion follows. |
| ·24 | A | Q9 | Directed analogue of ·23. |
| ·25 | P | Q1 twice | 21·43 at the conclusion, before the notice. |
| ·26 | P | Q1 | Same missing 21·43 as ·25. |
| ·27 | P | Q2, Q6 | 11·2 for the exchange. |
| ·28 | P | Q2, Q6 | 11·2 for the rearrangement of the three quantifiers. Clarify its execution. |
| ·29 | P | T2 | 34·21, 21·21, 21·22. |
| ·3 | E | Q9 four times | 11·24 supplies the permutation, with the direction of equivalence reversed as needed. |
| ·301 | P | T1 | 24·51, 25·51. Also emend Λ to Λ̇. |
| ·302 | P | Q6 (L) | 20·57, 22·44, 22·49, 22·51, 22·58, 24·13. Record the demonstration's missing dot. |
| ·31 | P | T2 | 20·57. The requisite domain consequences of 33·24 are available separately. |
| ·32 | R | T1 | Restore the two missing relation dots. |
| ·33 | E | Q9 twice | Idempotent conjunction and the cited converse proposition suffice. |
| ·34 | R | T2 | Read 10·14 for 10·41. Actual Lean instantiations use 10·1. |
| ·35 | P | Q6, Q8, C | 20·57. |
| ·351 | P | Q6, Q8, C | 20·57, 22·51 in the corresponding proof. |
| ·36 | R | Q9 three times | Exchange cited by 11·23. Correct the second inclusion's target. |
| ·361 | P | Q6 (L) | 20·57, 21·43, 22·44, 34·21. |
| ·37 | P | C, Q6 (L) | 20·57. Read 33·16 for 33·161. |
| ·38 | P | Q6 (L) | 20·57, 22·44. Here 33·161 is appropriate. |
| ·4 | E | Q3/Q2 twice, Q6 three times, **Q5** | Add the missing existential introduction at line 2. |
| ·41 | E | Q4 twice, Q8 | The cited description and uniqueness rules supply the remaining steps. |
| ·42 | P | Q6 twice | 14·131, 14·144. |
| ·5 | E | T2 | Definition of the square and ·1. |
| ·51 | E | Q9, including the factor rearrangements, **Q7 in the duality explanation** | Retain E with the qualification below concerning 11·2 and 11·23. |
| ·52 | E | T2 | Associativity applied to the defined cube. |
| ·53 | P | Q9, C | 20·57, 22·51. |
| ·531 | P | T1 | 24·51, 25·51. |
| ·54 | E | T1 | The existential introduction is expressly cited as 10·24. |
| ·55 | P | Q7 twice | 11·2 to obtain the printed variable order. |
| ·56 | P | C, Q6 (L) | 20·57, 22·56. |
| ·6 | E | Q1 twice | Accept the authors' correction under §4.7. |
| ·62 | P | T2 | 21·21, 21·22, 23·7, 23·73. |
| ·63 | P | Q1 twice | 21·43, 21·57, and the missing account of the breve-to-description passage. |
| ·7 | P | Q7 (L) | 21·21, 21·22, 21·57, 31·12. |
| ·701 | P | Q7 (L) | Same requirements as ·7. |
| ·702 | P | Q8, Q3, C twice, including Q6 in the transport | 20·57, 22·56. |
| ·703 | P | Corresponding Q8, Q3, C twice and Q6 | 20·57, 22·56. |
| ·73 | P | T1 | 21·21, 21·22, 23·73. |
| ·8 | P | Q3 twice | 21·43 within the proof. |
| ·81 | P | T1 | 21·21, 23·41. |
| ·82 | P | Q3 | 21·43 within the proof. |
| ·83 | P | Q3 three times, D twice | 21·43. **Remove 20·59.** Distinguish the Lean equality transport. |
| ·84 | P | T1 | 20·57. |
| ·841 | P | Q7, Q3, C in reversing the equation | 20·57, 21·43. |
| ·85 | E | T1 | The cited implications and domain consequence suffice. |

The permitted quantifier operations are of the listed kinds and, apart from the qualifications below, I found no reason to treat them as concealing an additional exchange, scope movement or existence assumption.

**Sources verified:** S34, `Star34.lean`, `Star34Kit.lean`, `LOCAL-FIDELITY.csv`, `CONCORDANCE.csv`, `TACIT-STEPS.csv`, `T4-STEPS.csv`, `EXCHANGES.csv`, `P272-ENDINGS.csv`; Standard §§4–6.

### 2.4. Corrections to the route evidence

#### A. ∗34·83 — the most definite error

The earlier proposition is:

\[
\ast32\mathbin{\cdot}111\qquad \hat y(xRy)=\overleftarrow Rʻx.
\]

The reverse identity is ∗32·131.

I verified this both in the project's own ∗32 statement register and in the [public transcription of p. 257](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

The two `identity` fields in the new `T4-STEPS.csv` actually give the right orientation. The accompanying explanations incorrectly say that the identity has been reversed.

Consequently:

- Both uses of ∗20·57 are within the present N22 permission.
- Neither requires ∗20·59.
- The earlier use of ∗21·43 remains substantive.
- The local class remains PARTIAL.

I verified that the erroneous ∗20·59 is present as a generated `used, not cited` edge. It should be removed, and the omission-based impact calculations regenerated. The four inheritance classifications do not depend on that edge.

There is a further distinction in the Lean execution. The proof uses `I.mem`, `J.mem`, `lnE`, `k20_43` and one application of `I.eq43 J`. That one application handles both operands. The historical record may have two property transfers, but should explain this implementation and its transport of membership equivalences separately. Any reversal internal to the construction of `rIs` is a different matter from reversing the printed ∗32·111.

**Sources:** S33, `handover/star32/STATEMENT-FIDELITY.csv`, ·111 and ·131; S34, `Star34.lean:918–939`, `ROUTES.md` §3, `CONCORDANCE.csv`, `LOCAL-FIDELITY.csv`, `T4-STEPS.csv`, `ROUTE-CLASSES.csv`; G34, `edges.csv`.

#### B. ∗34·63 — the printed intermediate expression

The printed third line contains

\[
(\exists z)\;x\breve Rz\;.\;z\breve Ry.
\]

The Lean proof instead establishes its intermediate equivalence directly for two occurrences of `cnvM R`, the descriptive relation.

There is a genuine historical difference:

- ∗31·11 supplies the pointwise law for the breve.
- ∗31·131 supplies the pointwise law for the description.
- The printed demonstration cites the latter.

The present concordance acknowledges the replacement in its line text. The assertion in `LOCAL-FIDELITY.csv` that every line is as printed therefore goes too far.

If the printed intermediate line is retained, record the additional converse law and the passage to the descriptive expression, or give an explicit justified alternative reconstruction of that line. The Lean proof of the proposition remains satisfactory.

The existing ∗21·57 problem is sufficient to retain PARTIAL even if N24 becomes available.

**Sources:** S33, `handover/star31/STATEMENT-FIDELITY.csv`, ·11 and ·131; S34, `Star34.lean:704` onwards, `CONCORDANCE.csv`, `LOCAL-FIDELITY.csv`, `P272-ENDINGS.csv`; [public transcription, p. 275](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

#### C. ∗34·4 — an omitted permitted rule

From \(bPc.cQz\), obtaining the existential formula defining \(b(P\mid Q)z\) requires existential introduction with witness \(c\).

`p34_4` explicitly invokes `Th_I`. Its implementation uses `QTrace.exI`.

This is T3-05, ∗10·24. The witness is already available in the printed proof, so the operation is permitted. It should be recorded in `TACIT-STEPS.csv` and the associated register and graph records.

The omission does not justify lowering the route.

**Sources:** S34, `Star34.lean:1027–1033`, `Star34Kit.lean`, `Th_I`, `CONCORDANCE.csv` and `TACIT-STEPS.csv` at ·4; Standard §4.

#### D. ∗34·51 — the direction of the exchange

PM cite ∗11·2 for an exchange of existential quantifiers. The directly corresponding existential theorem is ∗11·23, which the Lean implementation supplies through `ex11_2`.

I accept the historical citation of ∗11·2 if its application is explicitly explained. Expand the two existential quantifiers through their defining negated universal forms. Remove the intervening double negations under the universal quantifier by T1 and T3-07, apply the **cited** universal exchange to the negated matrix, and return to the existential formulation.

The substantive permutation is thus accounted for by the printed reference. The definitional and equivalence transports should be recorded, along with the distinction between that account and the direct Lean invocation of the existential rule.

I would retain EXACT on that explanation. Simply identifying ∗11·2 with ∗11·23 would be inadequate under §4.1.

**Sources:** S34, `Star34.lean:590–605`, `EXCHANGES.csv`, `CONCORDANCE.csv`, `SPECIFICATION.md` §6; Standard §§4, 4.1, 4.3.

#### E. ∗34·28 — the permutation

The exchange record gives the correct problem, from \(y,z,x\) to \(x,z,y\). The Lean comment describes it as exchanging \(x\) and \(y\).

That describes the endpoint permutation, but a proof by ordinary adjacent instances of ∗11·2 requires the intervening rearrangements to be explained. Taking all three variables at names and generalizing in the desired order conceals that detail.

The class remains PARTIAL. It is worth making the record precise because an analogy whose model already has an uncited exchange cannot acquire the forced-exchange exception on that ground.

**Sources:** S34, `Star34.lean`, `p34_27`, `p34_28`; `EXCHANGES.csv`; Standard §§4.1, 6.

### 2.5. Inherited classes

**Verdict — verified for all 53 routes in all four readings, including the submitted deciding sources.**

I loaded the graph code and audit tables in memory and recomputed the ancestry and weakest classes. The inherited-class and deciding-source comparisons reproduced the submitted records across the 650 audited routes.

| Local class | Inherit PARTIAL | Inherit EXACT-ANALOGUE | Total |
|---|---:|---:|---:|
| EXACT | 11 | 4 | 15 |
| EXACT-ANALOGUE | 2 | 0 | 2 |
| RECONSTRUCTED | 3 | 1 | 4 |
| PARTIAL | 31 | 1 | 32 |
| **Total** | **47** | **6** | **53** |

The six inheriting EXACT-ANALOGUE are ·1, ·5, ·51, ·54, ·34 and ·55.

The four readings agree on classes. I also reproduce the reported changes in deciding sources:

- Following omitted references affects ·11, ·12 and ·83.
- Following substituted counterparts affects ·23, ·24, ·25, ·26, ·32, ·6, ·62 and ·73.

Neither ∗33·103 nor ∗14·3 determines an inherited class in ∗34.

The qualification about ∗1–∗13 remains necessary. Ancestors without a fidelity class have not thereby acquired a satisfactory historical classification.

**Sources verified:** G34, `build_graph.py`, `followed`, `apart`, `check_inherited`, `inherited.py`, graph tables; S34, `INHERITED-FIDELITY.csv`, `ROUTE-CLASSES.csv`, `UNAUDITED-DEPENDENCIES.csv`, `ROUTES.md` §4.

### 2.6. Derivability

**Verdict — the main claims hold with the stated experimental-calculus qualifications.**

I checked the proposition lists in the premise theorems against the register.

| Theorem | Verified scope |
|---|---|
| `star34_red` | 29 propositions, with unary and binary expression reducibility |
| `star34_redC` | 21 homogeneous propositions |
| `star34_redE` | The remaining three, ·4, ·41 and ·42, including the needed equality operations |
| `star34_order` | 13 propositions under the intermediate-order conditions |
| `star34_order_same` | All 29 propositions of the first group under equal orders |
| `star34_orderC` | All 21 homogeneous propositions under the supplied predicative-equivalent conditions |
| `star34_orderE` | ·4, ·41 and ·42 with the first two argument orders equal and the third no higher |
| `star34_not_free` | Counterinstances to general derivability of ·702 and ·703 with reducibility restricted to arities at most one |

The first three groups partition the 53 propositions. The order groups cover all 53 as well.

Four details should remain explicit.

1. The product comprehension bound is
   \[
   \operatorname{order}(b)\leq
   \max(\operatorname{order}(a),\operatorname{order}(c)).
   \]
   This is a sufficient condition.
2. `star34_order` bundles several products and therefore carries several simultaneous `Mid` assumptions. Its individual conclusions can be specialized to the smaller relevant configurations. The joint signature should not be quoted as though it literally contains only one bound.
3. The order results require the appropriate `RdC` evidence for the relation letters. Predicative function names provide it. Arbitrary significant functions require further justification.
4. The negative theorem assumes a well-formed rich context containing the stated binary function letter of individuals of order at least two. It proves counterinstances in the specified family of calculi. It does not establish the necessity of every displayed premise for every instance of either proposition.

The proof of the negative result has the right structure. A derivation in the weaker comprehension modes would give a derivation in the order mode. The asserted description equality would then imply `hasPhi` for the selected relation, contradicting the arity result.

The positive results do not settle strict comprehension generally, nor the necessity of binary reducibility elsewhere in ∗34.

**Sources verified:** S34, `Star34Premisses.lean`, especially `prod11_order`, `RB`, `OB`, lines 140–245; `DERIVABILITY.csv`; `ROUTES.md` §5. I verified the source arguments and group membership, without rerunning the Lean kernel.

---

## 3. Open questions and emendations

### 3.1. ∗34·202 and ·203

**Agree with EXACT and EXACT-ANALOGUE.**

The whole expression \((\mathrm{Cnv}ʻ\breve R)\mid S\) is the relational abstract prescribed by ∗34·01. Its matrix contains a descriptive expression, which is dealt with pointwise through ∗31·131. The relation to which the product law and concluding extensionality apply is the abstract.

This agrees with the distinction previously accepted for the class abstracts at ∗22·33 and ·34.

The same consideration supports the executions at ∗34·11 and ·3, provided the reducibility support for the resulting class is retained in the mathematical record.

**Sources:** S34, `Star34.lean`, `p34_202`, `p34_203`, `p34_11`, `p34_3`; `Star34Kit.lean`, `prK`; `SPECIFICATION.md` §§2, 6.

### 3.2. ∗34·27, ·28 and ·55

**Agree that all three are PARTIAL.**

The ordered variables under the connective represent ordered universal binding in the notation adopted through ∗11·01 and its accompanying definitions. Moving the middle variable to the position required by existential transport at ·27 and ·28, or obtaining the printed three-variable implication at ·55, therefore has mathematical content under the fidelity standard.

There is a reasonable historical argument that PM regarded these changes as routine. The standard deliberately requires more specific authority for an exchange. The printed references do not provide it here.

**Sources:** S34, `EXCHANGES.csv`, `Star34.lean`, `p34_27`, `p34_28`, `p34_55`; Standard §§4.1, 6.

### 3.3. ∗34·34 and ∗10·41

**Prefer RECONSTRUCTED, with ∗10·14 as a conjectural correction.**

The printed ∗10·41 concerns a disjunction of general propositions. It has no apparent role in this conjunction of pointwise implications. ∗10·14 is a plausible transposition of the printed digits and is appropriate to the proposed operation.

There is also a valid argument using the printed ∗10·1 repeatedly and leaving ∗10·41 idle. The Lean execution demonstrates the mathematical sufficiency of that alternative.

I would preserve both accounts. On the adopted reconstruction the class is R. The alternative establishes that no new substantive mathematical principle is necessary. It cannot establish which number PM intended.

**Sources:** S34, `Star34.lean:456–457`, `CONCORDANCE.csv`, `LOCAL-FIDELITY.csv`, `ROUTES.md` §3.

### 3.4. ∗34·36

**Agree with RECONSTRUCTED.**

The second half must concern the converse domain of \(Q\). The converse domain of the product is included in that of the second factor. The printed \(P\) can give a false assertion and may even have the wrong argument type.

The proposition itself supplies compelling evidence for the correction. Under the present §4.7, a necessary correction by the project still affects local fidelity when it occurs within a demonstration.

**Sources:** S34, `Star34.lean`, `l36_1`, `l36_2`, `p34_36`; `CONCORDANCE.csv`; Standard §4.7.

### 3.5. The p. 272 endings

**Agree about the present effects.** ·63 is the only new relation-equality ending requiring consideration under this notice. It has a descriptive-expression obligation independently of the missing equality-ending rules.

- ·25 and ·26 precede the notice.
- ·8, ·82, ·83 and ·841 use extensionality internally.
- ·702 and ·703 already have the class-equality permission of p. 221 and the cited generalization.

No class in ∗34 should change when N24 is enabled prospectively.

**Sources:** S34, `P272-ENDINGS.csv`, `CONCORDANCE.csv`, `ROUTES.md` §3; Standard §4.8.

### 3.6. The p. 257 calculation

**The numerical result is correct. The explanation of ·83 is wrong.**

I independently counted thirteen routes with a missing ∗20·57:

·302, ·31, ·35, ·351, ·361, ·37, ·38, ·53, ·56, ·702, ·703, ·84, ·841.

Only four have no other numerical omission. The independent emendation at ·37 remains.

| Reading | E | A | R | P |
|---|---:|---:|---:|---:|
| Present standard | 15 | 2 | 4 | 32 |
| Also permit reversal | 15 | 2 | 4 | 32 |
| Also dispense with citation of an already proved identity | 18 | 2 | 5 | 28 |

The four changes would be ·31, ·35 and ·84 to E, and ·37 to R.

I continue to support the present narrow rule. ∗34 adds evidence that PM were comfortable employing previously established descriptive expressions. It does not supply a sufficiently determinate general permission to identify whichever earlier equation a reader needs for an assertion of a class property.

The orientation-only calculation remains unchanged for the additional reason that **·83 needs no reversal in the first place**.

**Sources:** S34, `LOCAL-FIDELITY.csv`, `T4-STEPS.csv`, `ROUTES.md` §3; S33, `handover/star32/STATEMENT-FIDELITY.csv`; Standard §4.8.

### 3.7. The second reading of pp. 269–277

I read the [Project Gutenberg public transcription of *Principia Mathematica*, volume I, no. 78050](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm), covering the introduction to ∗34 and the numbered material through ∗34·85.

**I did not read a scan of the printed pages.** This gives a second reading of a transcription, with known differences from the edition used by the project. It does not give the independent page-image verification requested in its strongest sense.

| Place | What I found in the transcription | Verdict |
|---|---|---|
| ·12 | The second arrow has \(x\) | Support \(z\), required by the product's terminal argument. |
| ·301 | The product's empty relation lacks its dot | Support Λ̇. |
| ·302 | The first empty product in the concluding proof line lacks its dot | Support Λ̇. Add it to the emendation record. |
| ·32 | The first and final empty relations lack dots | Support both corrections. |
| ·34 | The reference is 10·1·41 | Support the recorded reading of the text and the conjectural correction discussed above. |
| ·36 | The second inclusion's proof line ends with the converse domain of \(P\) | Support \(Q\). The statement supplies the intended result. |
| ·37 | The reference is 33·161 | Support 33·16 in this application. |
| ·38 | The reference to 33·161 occurs where that direction is useful | Retain it. |

At ·37 the inclusions of each domain in the field do not by themselves give the required upper bound on the field of the product. The expression of the field as the union of the domains supplies that direction.

I also confirmed the transcription-side differences already identified at ·2, ·23, ·6, ·7 and ·701. In particular, the transcription has the corrected \(zRy\) at ·6. I take the provenance of that correction in the 1912 errata from the project.

There is **one additional transcription discrepancy worth recording**. At ·34 the formal statement's right-hand product appears as \(PQ\), and the proof also loses product bars in the corresponding applications. The introductory summary on p. 269 supplies the product explicitly. The project's mathematical reading is right. I would add this to the list of transcription differences, subject to comparison with the actual image.

**Sources:** public transcription linked above; S34, `SPECIFICATION.md` §1, `STATEMENT-FIDELITY.csv`, `CONCORDANCE.csv`, `ROUTES.md` §3.

---

## 4. The p. 272 check

**Verdict — suitable for restricted prospective use with individual human review.** It is a substantially better check than the preceding version. It does not establish the grammatical or mathematical validity of arbitrary PM expressions.

### 4.1. What I tested

I generated evidence in memory with the CSV field structure, passed it through the graph's `readings` function, checked recovery of the serialized evidence, and applied `permits` both ordinarily and with the prospective setting.

This exercises the path from the evidence table through the graph record to the permission verdict. I did not rely exclusively on direct calls to `equality_ending`.

| Test | Result |
|---|---|
| Ordinary pointwise relation equality | Accepted prospectively |
| Ordinary pointwise class equality | Accepted prospectively |
| Appropriate conditional endings | Accepted with the corresponding conditional generalization |
| A genuine product on the relevant side | Accepted |
| A product appended to the proposition without a corresponding change in the last line | Rejected |
| Reversed sides or mismatched terms | Rejected |
| Incorrect scope or argument conditions tested | Rejected |
| The former upright-iota description example and the other tested spelling variants | Rejected |
| Formula in place of a term in the examples from the preceding review | Rejected |
| Unstructured attestations such as `yes, Normalized` | Rejected |
| Normalization without original wording | Rejected |
| Open existence or scope obligations | Rejected |
| Actual proposed evidence for ·63 | Rejected |
| Otherwise satisfactory evidence at ·29 | Rejected |
| Otherwise satisfactory evidence at ·3 | Accepted prospectively |
| Ordinary setting with the notice disabled | No N24 permission |

The explicit `ending_form` field and the closed `ending_checked` and `ending_obligations` values correct the earlier defect in interpreting prose. The JSON evidence transport continues to preserve relative product signs.

### 4.2. Correctly transcribed expressions the check can refuse

There remain conservative limitations.

For example, using a two-place abstract, the following comparison failed in my test:

```text
x(ẑŵ(zRw))y .≡. xSy
ẑŵ(zRw) = S
```

The corresponding form with braces around the abstract in the application passed.

The difference arises because `bare` removes only a particularly simple pair of enclosing brackets. Nested parentheses inside the abstract defeat that comparison.

Other restricted forms include powers written with superscript numerals, genuine descriptions, and some harmless uses of bound variables sharing a letter with an external argument.

These refusals can occur with legitimate mathematical expressions. They limit coverage. They do not license an invalid omission.

I would document the accepted forms and allow a genuinely equivalent normalization, retaining the original text and a human verification of the equivalence.

### 4.3. Malformed evidence and the limits of the grammar

The recognizer still accepts some malformed expressions. I obtained prospective permission for examples including:

```text
x∈ẑ(12) .≡. x∈β
ẑ(12) = β
```

and

```text
x{ẑŵ(12)}y .≡. xSy
ẑŵ(12) = S
```

The abstract body `12` is not an established proposition. The current `well_formed` and `term` combination does not establish that it is one.

I also confirmed that an unrelated, nonempty original string can satisfy the presence requirement for normalized evidence. That is a limitation of what the program checks about the auditor's declaration.

These examples require malformed evidence or an incorrect attestation. I did not find a new example of a correctly transcribed, properly typed and appropriately attested ending that receives a substantive permission it should lack.

### 4.4. May it be switched on?

**Yes, from ∗34·3 inclusive, as a controlled permission with the following limits.**

1. Use complete, individually audited evidence for each proposed ending. Check the actual last printed line, the type of each expression, the argument letters, freshness, scope and any existence obligations.
2. Retain the canonical description notation and the current refusal of descriptive expressions pending a separate justified treatment.
3. Review the first class-changing applications individually, including the correspondence between original and normalized text.
4. Add the nested-abstract and malformed-abstract examples above to the regression cases. The conservative rejection of nested parentheses need not delay a valid first application.
5. Amend §4.8 and the notice's activation record together when it is enabled. The Standard's statement that no route has reached ∗34 is now obsolete.

For relations the permission concerns the concluding ∗11·11 and ∗21·43, with ∗11·3 where the conclusion is under the appropriate hypothesis. For classes the corresponding references are ∗10·11 and ∗20·43, with ∗10·21 in the conditional case.

The omission must continue to be recorded and included in the reading that follows omitted dependencies. The notice supplies no intervening equality substitution, no descriptive existence theorem and no change of scope.

**Sources verified:** G34, `inherited.py`, especially `LETTERS`, `known_signs`, `term`, `well_formed`, `main_connective`, `equality_ending`, `ending_vouched`, `permits`; `build_graph.py:readings`; `Tests/test_dependency_graph.py`; S34, `P272-ENDINGS.csv`; Standard §4.8.

---

## 5. `models_in_the_text`

**Verdict — the current two exclusions are right. The general check is incomplete.**

At ∗34·26 the model is ·25. The subsequent parenthetical reference to ·21 concerns associativity. It should not be followed as the model of the analogous proof.

At ∗14·112 the reference to ·111 is the actual model. The reference to ·03 belongs to the explanatory prose.

The new function recovers the three remaining indexed prose-model pairs in the present data:

- ∗22·621 → ∗22·62
- ∗22·69 → ∗22·68
- ∗32·35 → ∗32·3

I checked the corresponding index entries, including the demonstrational model references at ∗14·112 and ∗34·351.

### The vulnerability

The program now makes an audit's agreement a condition of recognizing a model appearing in prose. Consequently it cannot independently detect every model which the audit failed to name.

I injected an additional numbered prose reference at ∗34·26 in memory, leaving its audit unchanged. Neither `models_in_the_text` nor `audited_citations` reported it. Changing the very same synthetic reference to a demonstration reference produced a discrepancy.

That is a useful distinction between the two checks. It also demonstrates the remaining blind spot.

**Recommendation.** Keep the distinction between prose and demonstration, but give prose references at analogous proofs an independently reviewed role. At minimum, maintain the explicit exceptions for known explanatory references and report every otherwise unclassified candidate. The audit and the independent classification can then be compared.

No current inherited figure needs changing on account of the two exclusions I examined.

**Sources verified:** G34, `build_graph.py:1155`, `models_in_the_text`, `audited_citations`, `KNOWN_DIFFERENCES`, `IN_A_NOTE`, `printed-citations.csv`; S34, `LOCAL-FIDELITY.csv`, ·26; [public transcription, p. 271](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

---

## 6. Is `best_sets` exact?

**Yes, for the stated search problem, including ties.**

### 6.1. Reason

For each counted route, let its need be the set of repairs required to remove all its PARTIAL ancestors. A repair set \(S\) earns one point for each counted need contained in \(S\), with repeated needs counted with their multiplicity.

Define

\[
C(S)=\bigcup_{N\subseteq S}N,
\]

where the union ranges over the counted needs satisfied by \(S\).

Three facts establish the algorithm.

1. \(C(S)\subseteq S\), and it satisfies exactly the same counted needs as \(S\).
2. The new search generates every such union of size at most the requested bound.
3. A highest-scoring union of size at most \(k\) can be extended to size \(k\) by arbitrary available repairs. If an extension increased its score, its own union would contradict maximality.

Every winning size-\(k\) set therefore appears among the extensions. Each has a unique union of satisfied needs, so it cannot arise from two distinct maximal cores with the same score. The final sorting restores the ordering of the exhaustive result.

The argument uses the positive multiplicity weights in the implementation.

### 6.2. Independent tests

I compared G34's new function directly with G33's exhaustive implementation in memory.

I tried all 256 families drawn from the eight subsets of a three-repair universe, varying the counted route lists and the bound. This gave **4,608 comparisons**, all equal, including the returned winning sets and their order.

The tests included empty families, empty needs, duplicate occurrences in the count, missing route names, negative and zero bounds, bounds larger than the available universe, ties and winners requiring additional repairs merely to reach the requested size.

I also obtained these results on the actual graph.

| Repairs | Printed maximum | Winning sets | Combined maximum | Winning sets |
|---:|---:|---:|---:|---:|
| 1 | 18 | 1 | 18 | 1 |
| 2 | 74 | 1 | 95 | 1 |
| 3 | 92 | 1 | 113 | 1 |
| 4 | 96 | 2 | 117 | 2 |
| 5 | 110 | 1 | 133 | 1 |
| 6 | 114 | 2 | 137 | 2 |

Here “freed” means freed of every PARTIAL ancestor in the specified reading. The qualifications concerning UNRESOLVED and unaudited ancestors remain in force.

### 6.3. One overstatement

The docstring's claim about growth needs qualification. The replacement often avoids enumerating the full collection of size-\(k\) sets. In the worst case the number of distinct unions, or the number of tied winners that must be returned, can itself be combinatorial. Singleton needs already illustrate the first problem.

This affects the complexity description. The exactness claim survives.

**Sources verified:** G34 and G33, `Research/Dependencies/graph/impact.py`, `best_sets`, `needs`, `freed`; G34, `Tests/test_dependency_graph.py`, `build_graph.py:followed`.

---

## 7. Should ∗35 begin?

**Yes, provisionally.** I recommend the following six conditions.

1. **Correct the ∗34 historical records.** Remove the false ∗20·59 dependency at ·83, account for the printed intermediate relation at ·63, add T3-05 at ·4, explain the dual exchange at ·51 and make the ·28 permutation explicit. Record the ·302 demonstration emendation.

2. **Regenerate and check the affected graph records.** Preserve the distinction between the four inherited readings and the separate uncited-step and impact calculations. Maintain the precedence of UNRESOLVED over PARTIAL in inherited classification.

3. **Preserve narrow N22.** Retain the two broader readings as separate prospective decisions and keep the actual orientation of each cited identity explicit.

4. **Control the first use of N24.** The restricted check may be made available from ∗34·3 under §4 above. Require individual review before the first classification depends upon it. Prospective activation need not delay the beginning of ∗35.

5. **Strengthen the independent review of prose models.** Keep the present correct exclusions and ensure that an omitted model cannot disappear merely because the audit failed to name it.

6. **Continue the mathematical and historical separation.** Carry forward the qualifications on types, orders, predicative equivalents, descriptive scope and quantifier movement. Obtain the outstanding independent page-image comparison and check the actual CI results before representing them as verified.

The first two conditions concern corrections to the submitted work. The others govern the next section and the treatment of its evidence.

**Sources:** S34, `ROUTES.md` §§3–7 and the associated Lean and fidelity records; G34, `build_graph.py`, `inherited.py`, `impact.py`; Standard §§4.1, 4.7, 4.8, 6, 7; Package §6.

## Overall judgment

**∗34 is sufficiently sound to stand as provisional work.** Its principal mathematical results and inherited-class calculations withstand this review. The outstanding corrections concern historical dependency attribution, the completeness of the route evidence and the limits of automated checking.

I would proceed provisionally to ∗35 under the conditions above. The decision belongs to the coordinator acting within Jack's delegated authority, or to Jack directly. Jack's standing instruction against merging and publication remains in force.
