# Review for Jack — ∗31 and the dependency graph

**Main finding. I would retain the provisional classification of 9 EXACT, 2 EXACT-ANALOGUE and 14 PARTIAL.** I found substantial textual support for substituting an existing description for a variable, especially on p. 247. I did not find authority before ∗31 for omitting the mathematical step involved in that substitution.

I reproduced the inherited figures. The principal outstanding defect is in the prospective check of the notice on p. 272. **Keep N24 switched off.** There are also a few corrections to make to the account of uncited steps.

I support a provisional start on ∗32, subject to the conditions in §7 below.

## 1. Findings of the previous review

| Previous finding | Verdict |
|---|---|
| §1.5.1 — N24 accepted an incorrectly scoped premise | **Partly resolved.** The original counterexample is rejected. Other invalid inputs still pass. See §4. |
| §1.5.2 — ∗30·41, line (3), attributed Lean's execution to PM | **Resolved.** Both rows are marked as ours, and all three graph occurrences are classified as Lean only. |
| §1.5.3 — obsolete explanation of changes of scope | **Resolved.** The generator and report now distinguish ∗10·24, ∗12·1, ∗12·11 and ∗14·242. |
| §1.5.4 — missing inherited columns | **Resolved.** I repeated the deletion of the fourth pair from ∗30. Both missing columns were detected. |
| §1.5.4 — unchecked `citations_as_printed` | **Resolved.** Removing that field's citations at ∗30·1 was detected independently of the other citation fields. |
| §1.5.5 — quantifier order at ∗30·41 | **Resolved.** The records now give `(x,y)`. |
| §1.5.5 — missing `class_before` at ∗30·22 and ·37 | **Resolved.** Both now record EXACT at `fc10eb3`. |
| §3.3 — inclusive lower boundary for N24 | **Resolved.** My tests excluded `34.299991` and included `34.3` prospectively. |
| §3.3 — supplying ending evidence to `permits` | **Resolved as plumbing.** The builder now carries the ending and proposition through the record. The quality of the evidence remains a separate issue. |

**Verified from** `429f64f9`, `handover/star30/{ROUTES.md,CONCORDANCE.csv,LOCAL-FIDELITY.csv,ROUTE-CLASSES.csv,TACIT-STEPS.csv}`; `a07f556c`, `0de895bd` and `262f9077`, `Research/Dependencies/graph/{build_graph.py,inherited.py,impact.py,IMPACT.md,edges.csv}`. I also checked the corresponding package changes at `cde381f3`, `handover/cc-190/CC-190-REVIEW-PACKAGE.md`, §6, rows 34–35.

## 2. ∗31

### 2.1. The six conditions

| Condition from the preceding review | Verdict | Reason |
|---|---|---|
| 1. Retain ∗30's revised classifications and history | **Met** | The six PARTIAL routes and the correction history stand. |
| 2. Correct the ∗30·41 records and scope report | **Met** | See §1. |
| 3. Keep the four records and individual unaudited dependencies | **Met** | All four records are present. I reproduced the inherited and unaudited results. |
| 4. Begin from ∗31's own evidence and enforce the restrictions on omissions | **Substantially met** | The classifications respect those restrictions. Some step records need amendment, detailed below. |
| 5. Preserve the qualifications on the calculi, unresolved results and page evidence | **Substantially met** | The qualifications are retained. The comparison with Gutenberg at ·16 needs a specific correction. |
| 6. Decide and implement N22 and N24 before their respective boundaries | **Partly met, on schedule** | Both have provisional decisions. N22 is implemented with a human verification requirement. N24 is disabled and requires further work. Neither boundary has yet been reached. |

**Sources:** `de57673a`, `handover/star31/{ROUTES.md,SPECIFICATION.md}` and the registers discussed below; `cde381f3`, package §7, item 16; the graph commits in §1.

### 2.2. Statements, definitions and scopes

**Verdict: I found no incorrect proposition statement or definition.**

I compared the two definitions and all 25 proposition statements with the [Gutenberg transcription of PM, volume I](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm), pp. 251–254. I inspected their Lean formulations.

The following details are important.

- `CnvR` has a relation of type \(b,a\) as its first argument and one of type \(a,b\) as its second. `P.cnv` reverses the argument types. This agrees with ∗31·01 and ·02.
- The description `CnvʻP` and the abstracted relation \( \breve P \) remain distinct. The former is eliminated in context.
- The treatment of intersection, union and negation puts the descriptions inside the pointwise defining formulas. The nested description at ·33 observes the elimination order of ∗30·02.
- The conjunction of two equivalences at ·132 is a defensible reading of PM's chain. It is appropriately identified as a reading.
- At ·51 and ·52 the two quantified relation types can differ. `RelFn` supplies the required compatibility of its two open formulas and extensionality. `ofF` is important evidence that the construction covers the intended functions.

One qualification concerns the description of `RelFn` in `SPECIFICATION.md` §4. Its interface requires well-typed formulas and the two opening correspondences, in addition to extensionality. I would state those requirements explicitly.

**Sources:** `de57673a`, `Research/M3/Star31.lean`, especially `Kls.cnv`, `CnvF`, `CnvR`, `cnvC`, `CnvD`, `cnvM`, `capD`, `cupD`, `negD`, `cnv2V`, `Cnv2D`, `RelFn` and `ofF`; `handover/star31/{STATEMENT-FIDELITY.csv,SPECIFICATION.md}`.

### 2.3. The 25 routes

The table gives my local verdicts. **E** means EXACT, **A** EXACT-ANALOGUE and **P** PARTIAL.

I use **D** for the substantive application of ∗21·57 to a description of a relation. Ordinary propositional reasoning and detachment are T1 throughout. Definitional expansions are T2. The table identifies the additional mathematical steps, including the quantifier steps.

| ∗31 | Class | Printed route and additional steps |
|---|---|---|
| ·1 | P | ∗21·3 applied to ·01. The change from the joint scope of the relation arguments to their separate occurrences requires ∗12·11 at Q and P. |
| ·101 | E | ·1 twice, ∗11·371, ∗21·43. No further substantive step. |
| ·11 | E | ∗21·3 and definition ·02. |
| ·111 | E | ·1 and ·11. Generalize the pointwise equivalence by ∗11·11, T3-01. |
| ·12 | P | ·101, ·111, ∗10·11, ∗30·31. The application of the last proposition to the abstracted converse requires the additional scope argument by ∗12·11. |
| ·13 | A | ∗14·21 at the relation type, with ·12. The analogy is authorized by the convention of p. 206. |
| ·131 | P | ·11, ·12, ∗21·43. **D**, followed by specialization at x,y by ∗11·1, T3-03. |
| ·132 | P | ∗30·4 with ·13, then ·12. Scope change at Q by ∗12·11 and **D** in the second equivalence. |
| ·14 | P | ·131, ∗21·33 twice with definition ∗23·02, ·131 again, ∗11·11, ∗21·43. Add ∗21·2 at each application of ∗21·33, its pointwise specialization, and **D** at the conclusion. |
| ·15 | P | PM direct the preceding proof. Use ∗23·03 for union, with the corresponding ∗21·2, specialization and **D**. |
| ·16 | P | ·131 and the author-corrected ∗23·35 twice, then ∗11·11 and ∗21·43. **D** remains. |
| ·17 | E | ∗30·3 and ·11. Carry the equivalence through the universal quantifier by ∗10·11·271, T3-07. |
| ·18 | E | ∗30·2 and ·11. The same universal step, then ∗10·11·281 through the existential quantifier, T3-09. |
| ·21 | P | ·131, ∗25·105, ∗11·11, ∗25·15. Specialize ∗25·105 at the reversed arguments by ∗11·1, T3-03. **D** at the conclusion. |
| ·22 | P | Similar proof to ·21, with ∗25·104 and ∗25·14. Same T3-03 and **D**. |
| ·23 | E | ∗25·14, ·11, ∗11·33, ∗11·2, ∗25·14. The pointwise generalization uses ∗11·11. ∗11·33 and the exchange are printed. |
| ·24 | A | PM's similar proof to ·23, using ∗25·15 and negation. Generalization as at ·23. The exchange belongs to the named model. |
| ·32 | E | ∗21·43, ∗4·86·21, ·11, ∗11·2, ∗21·43. Carry the pointwise equivalence through both quantifiers by ∗11·11·33, T3-07. |
| ·33 | P | ·131 twice, ∗11·11 and ∗21·43. **D** for the inner description as argument and again for the outer description at the conclusion. |
| ·34 | P | ·32, ·12·32, ·33. **D** in the description transformations, substitution of equals in the last equality, and ∗21·21 to reverse the final equation. See below. |
| ·4 | P | ·11 and ∗11·33. Generalization by ∗11·11. The additional exchange ∗11·2 is substantive. |
| ·41 | P | ·4, ·33, ·12. **D** to obtain the abstracted double converse, then ∗21·18 to substitute beside inclusion. |
| ·5 | E | ·24, Transp, ∗25·54 on both sides. |
| ·51 | P | ∗10·1 and ∗10·11·21 in each direction, ·12, ·33·12. Add ∗21·17 in the specializations to converses, its reducibility requirement, **D**, and ∗21·18 in `fP`. |
| ·52 | E | ·51 at the negated function, Transp, and ∗10·01 on both sides. The last is the permitted definitional equivalence under §5.1. |

**Total: 9 E, 2 A, 14 P.** I also reproduced the division into ten demonstrations, twelve sets of references and three similar proofs.

#### Corrections to the route records

**1. ∗31·34 needs a fuller account of its last transition.**

In `p31_34`, `k4` uses `cEq2` to carry the double-converse equality into an equality with \( \breve P \) on the left. There is then a separate `eqTurn` to obtain the orientation of the proposition.

The record names ∗21·57 and the final ∗21·21. It should also account for the intervening congruence. At the level of PM's results this is an application of ∗21·18, or an explicitly exhibited argument using symmetry and transitivity, ∗21·21·22. The latter is particularly close to the construction of `cEq2`.

The class remains PARTIAL. The register of uncited dependencies and the graph's reading layer should reflect the additional ground.

**2. ∗31·14 and ·15 need the specialization associated with the reading of ∗21·33 recorded.**

`by_21_33` yields a universally quantified equivalence. The demonstration has pointwise lines. The specialization is visible in the execution through `swapped` and the pointwise use of the resulting formulas.

Under the chosen reading of ∗21·33, this calls for T3-03 entries at the relevant occurrences, including the analogous proof. These are harmless specializations at the displayed arguments. They do not remove the substantive ∗21·2 requirement.

**3. The T3 records at ·23, ·24 and ·4 should distinguish the printed part of the rule.**

The composite T3-07 rule is appropriate, but ∗11·33 is expressly printed at ·23 and ·4. At ·24 it comes from the named model.

The graph consequently has ∗11·33 in both the printed and tacit layers at ·23 and ·4. I would record the extra generalization separately, or distinguish the cited component of T3-07 when emitting edges. A tally of uncited dependency occurrences should not count those printed references as omitted.

**4. The distinction between a pointwise instantiation and an exchange matters.**

I accept the judgments at ·21 and ·22. PM are taking the particular case \(y,x\) of a universal assertion and subsequently generalizing the conclusion by an expressly cited rule. At ·4 they need an equivalence between two quantified formulas in opposite orders. The latter is precisely the exchange that §4.1 excludes.

I found no reason to lower one of the nine EXACT routes.

**Sources:** `de57673a`, `Research/M3/Star31.lean`, especially the `p31_*` proofs, `swapped`, `by_21_33`, `isCnv2`, `r31_33`, `all_v`, `all_w` and `ex_not`; `Research/M3/Star24Kit.lean`, `cEq2`, `eqJoin`, `eqTurn` and `cSub2`; `handover/star31/{CONCORDANCE.csv,LOCAL-FIDELITY.csv,TACIT-STEPS.csv,ROUTE-CLASSES.csv}`. Standard at `5c5f77da`, `handover/fidelity-standard/STANDARD.md`, §§3–6. Graph occurrences at `262f9077`, `edges.csv` and `audit-steps.csv`. Printed evidence from the [Gutenberg transcription, pp. 252–254](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 2.4. Inheritance

**Verdict: verified for the submitted classes and citation readings.**

I reconstructed the four audit readings and the fifth graph reading in memory from the audit tables. I also traversed the resulting dependency sets and compared the stored classes and sources.

| Reading | Inherit PARTIAL | Inherit EXACT-ANALOGUE | Locally EXACT inheriting PARTIAL |
|---|---:|---:|---:|
| Printed | 21 | 4 | 7 |
| With omitted | 21 | 4 | 7 |
| Substituted | 21 | 4 | 7 |
| Substituted with omitted | 21 | 4 | 7 |
| Combined | 21 | 4 | 7 |

The four inheriting EXACT-ANALOGUE are ·1, ·11, ·18 and ·4.

The seven locally EXACT routes inheriting PARTIAL are **·101, ·111, ·17, ·23, ·32, ·5 and ·52**. Both locally EXACT-ANALOGUE routes inherit PARTIAL.

I reproduced the source differences too.

- At ·16, ·21 and ·22 the substituted reading loses ∗20·13.
- At ·23, ·24 and ·5 it loses ∗20·13 and gains ∗21·13 and ∗21·14.
- At those last three the combined reading adds ∗21·13 and ∗21·14 to the sources of `with_omitted`, retaining ∗20·13.

The individual unaudited dependency lists also matched my traversal, including the separation of definitions. The range is four to 25 unclassed propositions.

Across the graph I obtained **227 EXACT, with 136 inheriting PARTIAL by printed citations and 159 with announced omissions**.

The corrections to the historical step records in §2.3 concern the reading layer. They do not change these figures under the present definition of inheritance.

**Sources:** `de57673a`, `handover/star31/{INHERITED-FIDELITY.csv,UNAUDITED-DEPENDENCIES.csv,ROUTE-CLASSES.csv}`; `262f9077`, `Research/Dependencies/graph/{build_graph.py,inherited.py,inheritance-readings.csv,INHERITED-FIGURES.md}`; the underlying audit tables at `5c5f77da`, `5a579903`, `ee3bb33c` and `429f64f9`.

### 2.5. Derivability

**Verdict: the principal claims hold as conditional claims about the project's experimental calculus.** I would retain the qualifications below whenever stating them.

| Claim | Assessment |
|---|---|
| Nine propositions by strict comprehension | Correct. ·11, ·17, ·18, ·23, ·4, ·41, ·5, ·51 and ·52. Five use alternative proofs. |
| ·21 and ·22 by comprehension by order | Correct. The existence of the relation Cnv is supplied at that strength. |
| Remaining fourteen with the indicated reducibility assumptions, or by order for predicative letters | Consistent with the theorem statements. The distinction between arbitrary functions and predicative letters matters. |
| `cnv_needs` | Correct. From `Q Cnvᵣ P` it recovers both `hasPhi P` and `hasCnv a b`. The implication itself does not assume the binary reducibility it recovers. |
| `need_rel` | Correct with its instance qualifications. The theorem uses the universal relation in some cases, the converse of P in another, and a general description-elimination result in several others. |
| `star31_not_free` | Correctly identifies eight nonderivable instances under its stated restrictions. |

The eight are **·1, ·111, ·12, ·13, ·24, ·32, ·33 and ·34**.

`star31_not_free` requires a well-formed rich context, a binary function letter on individuals of order at least two, and a permitted reducibility list whose arities are at most one. Its proof passes to comprehension by order and obtains the forbidden binary reducibility instance through `arity_survives`.

That is strong evidence within the formal systems considered. It does not settle every possible formulation of comprehension or the outstanding necessity questions at the other propositions.

Two qualifications deserve particular attention.

- `need_rel` establishes the necessity of the relevant existence assertion for the indicated instances. It does not establish that strict comprehension cannot prove that assertion. The latter remains open.
- `f31_33` dispenses with Cnv in proving the abstracted double-converse identity, **but retains `[RdC Ax P]`**. The sentence in `ROUTES.md` §5 is true if read narrowly. Its proximity to the statement about strict comprehension makes it easy to read too strongly. I would add that hypothesis expressly.

At ·51 and ·52, strict comprehension is sufficient with the specified `RelFn` data. The theorem accepts a function equipped with the required relational properties.

**Sources:** `de57673a`, `Research/M3/Star31Premisses.lean`, especially `conv11_strict`, `f31_33`, `star31_strict`, `star31_order`, `star31_pred`, `cnv_needs`, `need_rel` and `star31_not_free`; `Research/M3/Star31.lean`, `Conv11`, `Cnv11` and `RelFn`; `handover/star31/{DERIVABILITY.csv,ROUTES.md,SPECIFICATION.md}`.

I checked the source and theorem hypotheses. I did not independently compile these results or rerun the underlying nonderivability development.

## 3. The principal historical question — CnvʻP

**I found no sufficient pre-p. 251 authorization for leaving out ∗21·57 or an equivalent substantive step.**

There is, however, a passage that should be discussed explicitly in the audit. It is the strongest evidence in favour of the more permissive reading.

### 3.1. What PM do authorize

The discussion of ∗30·18 on **p. 247** expressly permits substitution of an existing descriptive function in a universal proposition or in an asserted propositional function. Its antecedent is the existence of the description. PM derive this from ∗14·18.

That is more than an observation that a substitution happens to be mathematically harmless. It is a textual instruction concerning substitution.

There are several supporting passages.

| Passage | What it establishes |
|---|---|
| ∗14·01 and the scope conventions, pp. 181–182 | How a description is eliminated, including the usual smallest scope. |
| ∗14·18 and its surrounding discussion | An existing description has properties established universally. |
| ∗20·57 and ∗21·57 | Transfer of a property from an abstracted class or relation to a description shown equal to it. |
| p. 206 and the corresponding development of ∗21 | Authority for quoting appropriate higher-type analogues by the numbers of their originals. |
| ∗30·18, p. 247 | Substitution of an existing descriptive function for an argument of an assertion. |
| ∗30·19, p. 249 | Transfer through equality with the described object. |

I checked these in the [public transcription](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm). I also searched the introductory discussions of incomplete symbols, substitution and proof abbreviation, the relevant portions of ∗10 and ∗13–∗14, the class and relation conventions of ∗20–∗21, the omission notices in ∗22 and the analogies of ∗23 and ∗25, and the introductory material of ∗30.

### 3.2. Why I would retain PARTIAL

There are two remaining distinctions.

First, ∗30·18 has an existence premiss. The project would need to identify where that premiss is supplied in every application. ∗31·13 establishes the required existence for a single converse, but using an earlier theorem without reference is itself a historical question.

Second, substituting a description in a whole formula and eliminating its occurrences separately in the smaller scopes of that formula need not be the same operation. The point is especially important when a cited relation theorem contains several occurrences of the relation, or an occurrence under quantifiers or negation.

For example, applying ∗21·43 to a descriptive argument with scope over the whole equivalence does not by itself exhibit the separately scoped equality and pointwise assertions used at ·131. The project supplies that work with `isCnv`, `iota_put` and `put_43'`.

The rule of p. 247 gives a serious alternative mathematical explanation of PM's practice. I would record it. I would not silently make it a new category of permitted uncited reasoning under standard 2.3.

The subsequent p. 257 notice is further evidence of the relevance PM attach to this particular kind of transfer. Its prospective wording and its express reference to the class proposition prevent its use as authority for the earlier relation proofs.

### 3.3. Consequences for the routes

My present recommendation changes **no class**.

If a separate ruling eventually permits this operation, with existence and scope established at each use, the five routes whose only substantive ground is D would become:

| Route | Prospective class |
|---|---|
| ∗31·131 | EXACT |
| ∗31·16 | EXACT |
| ∗31·21 | EXACT |
| ∗31·22 | EXACT-ANALOGUE |
| ∗31·33 | EXACT |

That would give **13 EXACT, 3 EXACT-ANALOGUE and 9 PARTIAL**, subject to the individual checks.

The other six affected routes, ·132, ·14, ·15, ·34, ·41 and ·51, would retain their independent grounds for PARTIAL.

**Sources:** PM passages above; `de57673a`, `Research/M3/Star31.lean`, `iota_put`, `isCnv`, `put_43`, `put_43'`, `put_14`, `put_15` and `isCnv2`; `handover/star31/ROUTES.md` §§3 and 6; `5c5f77da`, `STANDARD.md` §§3–5.

## 4. `equality_ending` and `main_connective`

**Verdict: improved substantially, still unsuitable for enabling N24 as an independently sufficient check.**

The implementation is the same in the relevant portion of `inherited.py` at `a07f556c`, `0de895bd` and `262f9077`.

I ran ten of the supplied notice tests in memory, excluding the test that creates temporary files. All ten passed. I also supplied additional inputs.

### 4.1. What now works

The old counterexample is rejected.

| Last line | Proposition | Result |
|---|---|---|
| `p .⊃. xRy :≡: xSy` | `p .⊃. R=S` | Rejected correctly |
| `xRy .≡. xSy` | `R=S` | ∗11·11, ∗21·43 |
| `x∈α .≡. x∈β` | `α=β` | ∗10·11, ∗20·43 |

The conditional rules, the inclusive beginning at ∗34·3, and the disabled state also behaved correctly in the cases tested.

### 4.2. What I could still break

These were actual results of my in-memory tests.

| Last line | Proposition | Incorrect result |
|---|---|---|
| `.⊃: xRy .≡. xSy` | `R=S` | Permits ∗11·11 and ∗21·43 despite the missing antecedent. |
| `Hp .⊃: xRy .≡. xSy` | `(p] .⊃. R=S` | Permits all three relation rules despite mismatched brackets. |
| `p)⊃(q .⊃: xRy .≡. xSy` | `p)⊃(q .⊃. R=S` | Permits all three despite the invalid bracket order. |
| `x()y .≡. xSy` | `()=S` | Accepts an empty expression as a relation. |
| `Hp .⊃: xRy .≡. xSy` | `(p .⊃. ) .⊃. R=S` | Accepts an incomplete hypothesis. |

The first error arises because an empty left operand of implication is subsequently treated as absence of a hypothesis. The bracket scanner counts depth but does not check matching kinds or reject negative intermediate depth. Material inside brackets can conceal an invalid formula.

I also tested a bound occurrence of an argument letter in the hypothesis. The check rejects it because freshness is tested by character occurrence. This is conservative, and can require renaming bound variables before recording evidence.

These failures do not establish a new counterexample involving a well-formed, correctly transcribed PM proposition of the ordinary simple forms. They do establish that the program accepts malformed evidence that it claims to check.

### 4.3. Required remedy

Before enabling N24 I would require:

1. A proper bracket stack, with matching delimiters and no negative depth.
2. Nonempty, well-formed operands at each recognized main connective.
3. Rejection of empty bracketed expressions and ambiguous or incomplete evidence.
4. An audit requirement to verify the typed argument letters, their freedom from the undischarged hypothesis, and correspondence to the actual last line.
5. Regression tests for the cases above.

The proposal in my earlier review to record the hypothesis and the two operands separately remains useful. A restricted recognizer can be satisfactory if its accepted grammar and the remaining human checks are expressly stated.

### 4.4. N22

The p. 257 switch has the intended starting point and target. Its evidence requirement remains deliberately weak.

For example, I supplied an identity `CnvʻP = Q`, a property `gQ` and a nonempty arbitrary lemma name. With source `32.14`, target `20.57` and the p. 257 reference, `permits` returned N22.

That identity concerns relations. The recognizer has no type information to establish that it concerns classes.

`class_transfer` already acknowledges the human responsibility for verifying the identity. I accept that arrangement provisionally, provided the workflow requires an actual verified lemma and a class-valued identity in each record. The graph check alone cannot certify the scope of the notice.

**Sources:** `a07f556c` and `262f9077`, `Research/Dependencies/graph/{inherited.py,build_graph.py}`, `Tests/test_dependency_graph.py`; `cde381f3`, package §7, item 16. I also consulted the [transcription's account of PM's dots and quantifier scope](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

## 5. The changed inheritance check

**Verdict: the change is justified for the present graph. It weakens one general safeguard, and the replacement check should be strengthened.**

The old condition assumed that an EXACT route would have identical inherited results, including deciding sources, under `with_omitted` and `combined`. That assumption ceases to hold when EXACT routes reach ∗25.

At ∗31·23 the result is particularly clear.

| Reading | PARTIAL sources |
|---|---|
| `with_omitted` | ∗20·13, ∗20·14 |
| `substituted_with_omitted` | ∗20·14, ∗21·13, ∗21·14 |
| `combined` | ∗20·13, ∗20·14, ∗21·13, ∗21·14 |

The same difference reaches ·5 through ·24. I reproduced the additional sources in all three routes.

The revised implementation correctly:

- checks the four audit readings against their own corresponding registers;
- keeps the combined reading separate for impact analysis;
- checks that the aggregate inherited-PARTIAL figure agrees with `with_omitted`;
- stops on a class discrepancy;
- reports the two affected EXACT routes.

The committed test additionally fixes the present set of routes outside ∗23 and ∗25 whose PARTIAL sources differ at ·23, ·24 and ·5. That is a useful safeguard.

**What the old check would still have caught.** I changed the combined deciding-source set at ∗31·11 in memory, retaining its inherited class and its empty PARTIAL-source set. `apart_table` accepted that change without listing it. A changed class at ·23 stopped the check.

The new reporting compares the PARTIAL-source sets. It does not generally compare every deciding-source set, and knowing that the affected routes are the expected ones does not establish that the additional sources are the expected numbers.

I recommend a regression test fixing the actual differences for these three routes, and a check that any further source difference is accounted for by a reachable model and the applicable carried-over omissions. Continue comparing the audit fields only against calculations of the same reading.

The present data pass. I found no concealed change to a current inherited class.

**Sources:** `262f9077`, `Research/Dependencies/graph/{inherited.py,build_graph.py,inheritance-readings.csv,INHERITED-FIGURES.md}`, `Tests/test_dependency_graph.py`, especially `test_the_readings_are_the_same_as_their_sources_elsewhere`. Compared with `0de895bd`.

## 6. ∗31·16 and ∗31·14

### 6.1. ∗31·16

**Verdict: the graph's distinction is correct for the supplied evidence. Amend the account of the transcription.**

I found the following three readings.

| Witness | Second line | Fourth line |
|---|---|---|
| 1910 page, as reported by the project | ∗21·35 | ∗21·35 |
| Gutenberg transcription, checked by me | ∗23·35 | ∗21·35 |
| PM's 1912 correction, as reported by the project | ∗23·35 | ∗23·35 |

The mixed reading is visible in the [transcription of ∗31·16](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

`CORRECTED` maps the operative reference back to the reported original for the full printed-citation comparison. `SUPERSEDED` keeps the original reference visible under a distinct role while excluding it from the effective citation traversal.

I verified the relevant entries in `printed-citations.csv` and `edges.csv` and confirmed that the effective traversal follows ∗23·35 and excludes ∗21·35. The original and corrected forms also agree with the two separate fields of the audit.

There is a dependency on the current mixed transcription. `as_printed` filters the superseded number and obtains the corrected number from the surviving transcription entry. A future transcription change could require updating that machinery. The current full-audit cross-check offers protection against losing the operative citation.

The sentence in `SPECIFICATION.md` §1 saying that the comparison found no difference that matters should identify this difference explicitly. PR 233's README already explains it correctly.

The author correction itself supplies no reason to lower the class. The remaining ∗21·57 issue supplies one.

### 6.2. ∗31·14

**Verdict: retain ∗21·33 and describe ∗23·33 as a conjecture only.**

The transcription has ∗21·33 twice. The direct intersection theorem ∗23·33 would fit very naturally. Nevertheless, `by_21_33` exhibits an execution of the printed reference using ∗23·02 and the reflexive identity ∗21·2.

That is enough to prevent treating an error as established. The nearby author correction at ·16 strengthens the conjecture without settling it.

The uncited reflexivity and description transfer remain substantive. The additional specialization should be registered as discussed in §2.3.

**Sources:** `de57673a`, `Research/M3/Star31.lean`, `by_21_33`, `p31_14`, `p31_16`; `handover/star31/{SPECIFICATION.md,CONCORDANCE.csv,LOCAL-FIDELITY.csv}`. `262f9077`, `Research/Dependencies/graph/{README.md,build_graph.py,printed-citations.csv,edges.csv}`.

I have **not** independently inspected the Michigan page images or the 1912 errata. The first and third rows of the witness table rest on the project's reports.

## 7. Should the project proceed to ∗32?

**Yes, provisionally.**

I would attach six conditions.

1. **Retain the present ∗31 classifications.** Record the p. 247 evidence and the reasons for continuing to require an explicit account of the description transfer.
2. **Correct the ∗31 records** identified in §2.3, including the congruence at ·34 and the distinction between printed and tacit quantifier rules. Correct the Gutenberg comparison at ·16 and qualify `f31_33` by its remaining hypothesis.
3. **Continue the four separate fidelity and derivability records**, including the individual unaudited dependencies and the distinct inherited readings.
4. **Before classifying ∗32·14**, enter the coordinator's provisional N22 decision in the standard and notices register, and require verified class-valued identity, property and lemma evidence for each use. No retrospective application to ∗31 and no extension to ∗21·57.
5. **Keep N24 disabled** until the recognizer and its evidence requirements have been corrected and tested. This need not delay ∗32.
6. **Preserve the experimental and historical qualifications**, including the distinction between page evidence and transcription, and strengthen the graph's source-difference regression tests as later sections acquire dependencies on model proofs.

I see no mathematical defect requiring a return to ∗30 or a suspension of all work pending resolution of the p. 247 convention. The record corrections can accompany the beginning of ∗32. The N22 requirements must precede its first use.

**Sources:** `de57673a`, `handover/star31/ROUTES.md` §§5–7; `cde381f3`, package §7, item 16; `a07f556c` and `262f9077`, the graph implementations discussed above.

## Verification boundary

I independently inspected the new Lean statements and relevant proof bodies, compared the ∗31 statements and demonstrations with the public transcription, examined the correction diffs, recomputed inheritance and unaudited dependency sets, and ran the described graph and mutation checks in memory. I also ran the committed checks of corresponding source readings, superseded citations and audit-step edges against the fetched graph data.

I did not run Lean, Lake, the full graph build, the tests requiring temporary files, the workflow or GitHub CI. I did not independently reproduce the reported axiom inventory, inspect the original page scans or inspect the 1912 errata. I did not repeat the earlier chapter audits. The search for earlier textual authorization was targeted and cannot establish that no relevant sentence exists anywhere in the volume.

No files were changed. Nothing was pushed, merged, commented on or published.

**Overall judgment:** ∗31 can stand as provisional work, with the record corrections above. I support proceeding to ∗32 under the stated conditions. The decision belongs to the coordinator under Jack's delegated authority, subject to Jack's continuing direction. This review confers no approval on Jack's behalf.
