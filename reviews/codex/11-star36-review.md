# Review for Jack — ∗36 and the dependency graph

**My main finding is that the proposed 12 EXACT and 11 PARTIAL classifications should stand.** I accept all nine proposed applications of the p. 291 notice that are said to determine an EXACT class. I also think T2 independently justifies the nine transformations. Consequently, the graph currently overstates how many local classifications depend on that notice.

I found three matters needing correction.

1. **The new normalization check can change the meaning of a correctly transcribed expression.** It mishandles the bracket conventions of ∗35·25 and ·27, and can capture a free variable when expanding a restriction. I reproduced both defects through the evidence-to-permission path.
2. **The distinction between historical omission and definitional discharge needs recording explicitly.** The expanded inheritance figures are correct under the adopted historical convention. The claim that nine local classes depend on N25 needs qualification.
3. **The account of ∗36·33 is incomplete on the Lean side.** In particular, the proof uses `join22`, which is absent from its route register. That omission also produces a misleading edge to the later ∗36·4.

I support a provisional start on ∗37 under the conditions in §7.

This is a review for Jack. The coordinator made the decisions under delegated authority. I am not approving them on Jack's behalf.

## Sources and extent of verification

I use the following abbreviations throughout.

| Reference | Commit | Material |
|---|---|---|
| S36 | `18ed741c` | PR 243, `Research/M3/Star36.lean`, `Star36Premisses.lean`, `handover/star36/` |
| S35 | `b6dc4371` | PR 241, corrections since `c3a4752e` |
| G36 | `cd23930f` | PR 244, `Research/Dependencies/graph/` and associated tests |
| G35 | `1d6de3a8` | PR 242, corrections since `22a82515` |
| Standard | `ff0a033a` | PR 222, `handover/fidelity-standard/STANDARD.md`, `handover/omissions/NOTICES.csv` |
| Package | `bf186b61` | PR 227, eleventh edition, principally §6, rows 47–50 |

I read the new Lean sources and the relevant audit records, examined the correction diffs, and loaded the graph programs and tables from the fetched commits into memory. I recalculated the inherited classes and checked their deciding sources. I also tested the new recognition and classification functions with submitted and constructed records.

I used the [Project Gutenberg transcription of Volume I, no. 78050](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm), including pp. 291–292, the discussion of definitions on pp. 11–12 and 102, and the earlier propositions directly relevant to the disputed readings.

**I did not inspect page images.** I therefore supply an independent reading of the transcription, not an independent comparison with the Michigan copy. I did not run Lean, Lake, the complete graph build, the full test suite or GitHub Actions. I did not check the current GitHub status of either PR. The reported successful elaboration and axiom results remain the project's evidence.

No repository files were changed.

---

## 1. Corrections after the review of ∗35

| Previous finding | Verdict | What I verified |
|---|---|---|
| ∗35·15 and ·18, substitution inside intersection | **Resolved** | ∗23·481 is now an explicit missing reference at both. |
| ·75, substitution on the left of inclusion | **Resolved** | ∗23·54 is entered. |
| ·92, substitution on the right of inclusion | **Resolved** | ∗23·55 is entered. |
| ·9, transfer of equality into domain expressions | **Resolved** | ∗30·37 or its counterpart is recorded, with the distinction from `domEq`. |
| ·83, the two projections formerly associated with ∗11·391 | **Resolved** | Separate T3-06 records use ∗3·26 and ·27. I accept this execution. |
| ·05 and ·881, the bracket convention | **Resolved** | The Lean comment, specification and statement register now acknowledge its use. |
| ·16 and ·17, disappearance of ∗22·33 | **Resolved** | The concordance distinguishes the specialization from its model. |
| ·48 and ·481, intermediate general propositions | **Resolved** | The records distinguish the pointwise Lean execution from separately established lines. |
| ·89 and ·94–·942, additional Lean steps | **Resolved** | The uses of ∗24·5 and ∗10·252 are identified. |
| `star35_redC` and `star35_orderC` | **Resolved** | The second class is consistently `α'` in the binder, statement and proof. |
| Alternative figures for ·101–·103 | **Resolved** | The calculation adds ∗21·3 as well as changing the three classes. I reproduce 10 P and 10 A, or 13 P and 7 A with omissions, among the original 20 EXACT routes. |
| Dependencies of adapted analogous proofs | **Partly resolved** | The limitation is now explicit in the graph report. The separate calculation following adapted citations has not been supplied. |
| N24 and descriptions in hypotheses | **Resolved** | The former examples, including the forms of ·48 and ·481, are now refused. |
| Repeated binders and function arguments | **Resolved for the reported cases** | The duplicate hats and quantified lists are rejected, and the function-argument example passes. |
| Normalization of restrictions | **Partly resolved** | The comparison with the quoted expression is valuable. It has the additional defects in §6 below. |
| Individual verdicts on the sixteen endings | **Resolved** | The register distinguishes acceptance from refusal. A refused use cannot sustain a class. |
| Scope of the prose-model check | **Resolved as a documentation issue** | The unexamined running text is explicitly identified, and the obsolete description of proof coverage is corrected. |
| Numbered and unnumbered omissions together | **Resolved for the submitted records** | ∗35·26 now retains its residual ground alongside ∗21·22 and ∗21·43. |
| Exchange classification | **Partly resolved** | The new fields fix the two actual ∗35 instances and reject unknown authority words. There remain validation gaps described in §6. |
| General warning about missing dots | **Resolved in principle** | Standard §4.7 records the distinction correctly. It expressly leaves the individual ∗33 authority notes for a later change. |

**The first two conditions of my previous §8 are met for the submitted ∗35 material.** The principal route corrections have been made, and their effects are represented in the graph and impact records. The continuing qualifications about analogy and the general-purpose checks should remain visible.

I reproduced the corrected ∗35 local totals of 20 E, 13 A, 58 P and 6 U, with 53 routes inheriting U. I also reproduced the earlier project-wide counts through ∗35 of 161 and 185 inherited-PARTIAL routes, compared with 170 and 196 having any PARTIAL ancestor.

The eleventh edition of the package reports the main graph corrections fairly. Its rows 47 and 49 should be read subject to the limits on normalization and exchange validation found below. Its statement that the changes do not affect the earlier package's historical classes is consistent with the material I checked.

**Sources verified:** S35, correction diffs in both Lean files and `CONCORDANCE.csv`, `LOCAL-FIDELITY.csv`, `ROUTE-CLASSES.csv`, `TACIT-STEPS.csv`, `EXCHANGES.csv`, `P272-ENDINGS.csv`, `ROUTES.md` §§3, 4 and 9. G35 and G36, `build_graph.py`, `inherited.py`, `impact.py`, `INHERITED-FIGURES.md`, `IMPACT.md`, `notice-routes.csv`. Standard §§4.7–4.8. Package §6, rows 47–50.

---

## 2. ∗36

### 2.1. The four continuing conditions

| Condition from the preceding review | Verdict | Reason |
|---|---|---|
| 3. Retain the six UNRESOLVED routes | **Met** | All six retain that class. Their consequences are carried through ∗36. |
| 4. Control N24 | **Met for ∗36** | Neither proposed use at ·25 or ·3 is admitted. The general checker still needs the improvements in §6. |
| 5. Keep N22 narrow | **Met** | The descriptive substitutions at ·26 and ·33 remain substantive. The alternative readings would not by themselves promote either route. |
| 6. Preserve mathematical and historical controls | **Partly met** | The mathematical qualifications are substantially correct. Independent image verification and the outstanding CI results remain to be established. |

### 2.2. Definition and statements

**Verdict — I accept the definition and all 23 mathematical statements.**

The definition is implemented directly as the two-sided restriction with equal limiting classes.

\[
P\mathbin{\text{⥏}}\alpha
   = \alpha\mathbin{\text{↿}}P\mathbin{\text{↾}}\alpha.
\]

The Lean abbreviation and `star36_01` implement that reading. The expansion in `dis36_01` has precisely the three conditions required by ∗35·03.

Several scope and typing choices are important.

- The relation is homogeneous. Both arguments are limited to the same class of terms of type \(a\).
- The restricted relation is an abstract. No new descriptive-function existence claim is being smuggled into the definition.
- At ·25 the equivalence relates the inclusion of the field in α to the equality of relations.
- At ·26 the one hypothesis governs both conclusions. The distinction between the order of the two operands of the relative product is preserved.
- At ·3, ·31 and ·32 the field description occurs inside the intersection abstract.
- At ·33 the two occurrences of field membership inside `fldC` have the correct small scopes.
- At ·34 the intended reading is `Cnvʻ(P⥏α)`, supported by ∗35·53. The convention of ∗35·05 concerns ↑ and does not determine this expression.
- At ·4 the disjunction of the two null-intersection assertions is the antecedent of the implication.

The public transcription presents the expected difficulties. At ·22, ·24, ·241 and ·35 it uses the restriction sign where relation inclusion is required. At ·31 it has a Latin `a` in the second occurrence of the class letter. The project's mathematical readings are correct. I cannot independently certify what the type on the page looks like.

I count one definition, 23 propositions, four demonstrations and nineteen reference-only routes.

**Sources verified:** S36, `Star36.lean`, especially `star36_01`, `p36_11`–`p36_4`, `aC`, `Ca`, `fldC`; `Star36Premisses.lean`, `dis36_01`, `dis36_sq`; `SPECIFICATION.md` §§1–6 and `STATEMENT-FIDELITY.csv`. [Public transcription, pp. 291–292](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 2.3. All 23 routes

**Verdict — retain 12 EXACT and 11 PARTIAL.** I found no additional reason to lower one of the twelve.

In the table, E means EXACT and P means PARTIAL. The asterisk is omitted from proposition numbers for compactness.

- **N** means the announced omission of ∗36·11 on p. 291, also justified by T2 in my judgment.
- **Q1, Q2, Q6, Q7, Q9** mean the corresponding T3 rules.
- **L** identifies a step of the Lean execution alone.
- Elementary propositional rearrangement, detachment and projection are T1 throughout.

| ∗36 | Class | Printed basis | Further work, including uncited steps |
|---|---|---|---|
| ·11 | P | (36·01) | T2 unfolds the definition. **21·2** still supplies the asserted reflexive equality. |
| ·13 | E | 36·11, 35·102 | The first reference is discharged by definition. Rearrange the three conjuncts by T1. |
| ·2 | E | 35·15 | Equal first and second limits for each factor. N. |
| ·201 | P | 36·2 | **23·5, 21·22**, replacement of equals in the relation argument of ⥏. L uses `fldRel`, Q2. |
| ·202 | P | 36·2 | **22·5, 21·22**, replacement in the class argument of ⥏. L uses `fldKls`, Q2. |
| ·203 | E | 35·18 | First equation of the chain, with equal limits. T1, N. |
| ·21 | P | 35·33, 35·34 | **35·21, 22·51, 21·22**, replacement under ↿ and in a two-sided restriction. N. L uses `limRel`, `bimKls`, Q2. |
| ·22 | E | 36·13, 34·1, 10·5, 10·35, 34·1 | Q9 under the existential, T1 to rearrange and discard a conjunct, reuse 36·13, Q1 at the conclusion. |
| ·23 | E | 35·422 | Equal limits on the union and both summands. N. |
| ·24 | E | 35·432 | Duplicate the same inclusion hypothesis by T1. N. |
| ·241 | E | 35·462 | Specialize both limits to α. N. |
| ·25 | P | 36·13, 4·7, 33·352 | **21·43** in the first line, Q7, T1 to reverse the resulting equivalence. |
| ·26 | P | 35·473, 35·474 | **33·161, 22·48, 20·57, 22·55, 24·13** to obtain the two separate null intersections. N twice. L uses Q6 in `nulC`. |
| ·27 | E | 35·75 | Last equation of the chain, with the remaining limit Λ. T1, N. |
| ·28 | E | 35·76 | Last equation of the chain. T1, N. |
| ·29 | E | 35·822 | Equal classes in the two limitations and in ↑. N. |
| ·3 | P | 33·17, 4·71, Fact, 22·33, 36·13 | T1, Q1 and **21·43** at the conclusion. The application of 22·33 is to the intersection abstract. |
| ·31 | P | 36·3, 36·27 | **21·22** twice, and replacement of the equal class within ⥏. L uses Q2. |
| ·32 | P | 36·3 | Apply the citation twice, **21·21, 21·22**, and replacement of equal classes within ⥏. L uses Q2. |
| ·33 | P | 36·25 | **22·42, 20·57**. L also constructs the pointwise replacement, uses Q1 and extensional equality, then `join22`. See below. |
| ·34 | E | 35·53 | Interchange of the two identical limits has no effect. N. |
| ·35 | E | 36·22 | Set Q to P and unfold both squares by (34·02), T2. |
| ·4 | P | 35·643, 35·21, “Similarly” | The corresponding 35·644 is the auditor's identification. **21·21, 21·22**, replacement under ↾ and ↿, N in both branches, T1 for the disjunction. L uses Q2. |

I accept the four historical quantifier-step records at ·22, ·25 and ·3. Their transformations are fixed by the expressions, preserve the relevant variables and require no additional existence inference. The eight remaining rows of `TACIT-STEPS.csv` are expressly attributed to the Lean execution. The graph generates six PM tacit-reference edges and fifteen Lean-only ones from these rows.

#### ∗36·21

I agree that ∗35·21 is missing.

The initial restriction on both arguments is defined directly. The cited ·33 and ·34 deal with a restriction being applied to a relation that is already restricted on both sides. To reach their starting point requires passing from the direct two-sided restriction to an iterated restriction.

That is precisely what ·21 establishes. Its earlier proof is substantive. The compressed reference `∗35·33·34` gives neither its number nor a general convention licensing its omission.

There is a small evidence-record problem here. The `T4-STEPS.csv` row combines the two intermediate equations and gives the whole final assertion as `after`. That change includes more than writing out equal limitations. The other requirements are correctly listed elsewhere, but the T4 evidence itself should isolate the occurrence of ∗36·11 from the joining, commutation and substitution.

#### ∗36·25 and ·3

I agree with both refusals of p. 272.

At ·25 the extensional identity principle is needed in the opening part of the argument. The notice concerns a particular ending.

At ·3 the final printed reference still has mathematical work to do, and the second relation contains the field description. Either consideration is sufficient under the current standard.

`P272-ENDINGS.csv` lists ∗11·11 together with ∗21·43 at ·25. I would make that record more precise. The actual transport registered there is T3-07, incorporating ∗11·11 and ∗11·33. The substantive missing reference is ∗21·43. It is not an ordinary proposed application of the two-step ending.

#### ∗36·33

I agree with PARTIAL on the historical account.

There is a further distinction to record. The proof takes the class \(K\) represented by \(CʻP\), proves the equality of the restricted relation with restriction to \(K\) through `eqAt`, and then finishes with

```lean
exact join22 l4 (by5 E0.cc [l1, l3])
```

The latter is the detached use of ∗21·22. The source itself describes `join22` as uncited wherever used.

There is a reasonable historical execution in which ∗20·57 transfers the whole required property and this separate joining step disappears. I would therefore distinguish the extra ∗21·22 and extensionality operation in the Lean execution, rather than automatically adding another historical gap.

`lean_route` currently has `p36_33 rdFldC`. It should also account for `join22`. The graph associates that helper with ·201, ·202, ·21 and ·4, producing, among others, a direct Lean edge from ·33 to the later ·4. This is an artefact of assigning shared helpers to proposition numbers. There is no corresponding historical dependence.

**Sources verified:** S36, `Star36.lean`, `p36_21`, `p36_22`, `p36_25`, `nulC`, `p36_26`, `p36_3`, `p36_33`, `p36_4`, `join22`, `eqAtC` applications; `LOCAL-FIDELITY.csv`, `CONCORDANCE.csv`, `TACIT-STEPS.csv`, `T4-STEPS.csv`, `P272-ENDINGS.csv`, `ROUTE-CLASSES.csv`. G36, `edges.csv`, `declarations.csv`, `build_graph.py`. Standard §§3–5. [Public transcription, ∗36](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 2.4. Inherited classes

**Verdict — the submitted figures and deciding sources reproduce under all four readings.**

I independently traversed the ancestry sets and compared the resulting weakest classes and every deciding number with the graph tables. The graph's checks of inherited values, source lists, copies and columns also returned no discrepancies in my in-memory calculation.

| Local class | Printed U | Printed P | Printed A | Expanded U | Expanded P | Expanded A | None |
|---|---:|---:|---:|---:|---:|---:|---:|
| E, 12 | 10 | 0 | 2 | 10 | 2 | 0 | 0 |
| P, 11 | 10 | 0 | 0 | 10 | 0 | 0 | 1 |
| **All 23** | **20** | **0** | **2** | **20** | **2** | **0** | **1** |

The substituted readings give the same classes and deciding sources as their respective ordinary readings.

The following groups account for all 23 results. Numbers in the right-hand column are the deciding ancestors.

| ∗36 routes | Printed deciding sources |
|---|---|
| ·11 | None |
| ·13, ·22, ·23, ·25, ·3, ·32, ·33, ·35 | ∗35·102 |
| ·2, ·201, ·202, ·203, ·27, ·28, ·31, ·4 | ∗35·101, ·102 |
| ·21, ·34 | ∗35·101 |
| ·29 | ∗35·102, ·103 |
| ·26 | ∗35·473, ·474 |
| ·24 | ∗21·3, ∗35·432 |
| ·241 | ∗21·3, ∗23·1, ∗35·462 |

With the announced omissions followed, ·24 and ·241 have the single deciding source ∗36·11, which is PARTIAL.

Thus **19 routes inherit U from the first three unresolved laws of ∗35, and one more from ·473 and ·474**. The present evidence supplies no reason to resolve those six earlier routes by analogy.

The alternative calculation also reproduces. Giving ∗35·101–·103 the proof of ·1, together with its ∗21·3 dependency, gives the twelve local EXACT routes of ∗36 inherited classes of ten P and two A, or twelve P with omissions followed.

#### Figures across the project

| Measure | Printed | With announced omissions |
|---|---:|---:|
| Local EXACT | 287 | 287 |
| Inherit PARTIAL | 161 | 187 |
| Have any PARTIAL ancestor | 180 | 208 |
| Have an UNRESOLVED ancestor | 23 | 23 |

These are the figures under the current historical convention. They distinguish inherited PARTIAL from the presence of a PARTIAL route somewhere behind a weaker inherited class.

I found no earlier row removed or altered when comparing the G35 and G36 versions of `inheritance-readings.csv`, `fidelity.csv`, `notice-routes.csv` and `audit-steps.csv`. They gain respectively 23, 23, 12 and 33 rows.

The existing qualification about ordinary directed analogies continues to matter. For instance, the historical execution of an adapted proof may use ∗35·101 or ·102 without that dependency appearing in a calculation that follows its printed model. The figures above retain that convention.

**Sources verified:** S36, `INHERITED-FIDELITY.csv`, `ROUTE-CLASSES.csv`, `ROUTES.md` §4. G35 and G36, `build_graph.py:followed`, `apart`, `check_inherited`, `check_sources`, `inherited.py`, `inheritance-readings.csv`, `fidelity.csv`, `edges.csv`, `INHERITED-FIGURES.md`.

### 2.5. Derivability

**Verdict — the four claims have the right mathematical scope, subject to the distinction between the assumptions of a bundle and those of its individual components.**

I checked the 23 proposition occurrences in each positive theorem's statement against the inventory and examined the proof terms and the negative arguments.

| Theorem | Verdict | Scope |
|---|---|---|
| `star36_red` | **Accept** | All 23 for the common predicative argument type, with `RB G ks`, expression reducibility and arbitrary comprehension mode. |
| `star36_order` | **Accept** | All 23 with `OB G`, comprehension by order and the stated predicative representatives. No comparison between different argument orders is needed. |
| `star36_28_not_free` | **Accept** | The earlier counterinstance to the last equation of ∗35·76 specializes directly. It works for arbitrary comprehension mode with the stated restriction on available reducibility arities. |
| `star36_not_free` | **Accept** | The two counterinstances for ·25 at V and ·33 are established in comprehension by order, in the stated rich, well-formed context. |

The individual requirements recorded in `DERIVABILITY.csv` agree with the proposition declarations.

| Predicative representative required at a letter | Routes |
|---|---|
| None | ·11, ·13, ·2, ·203, ·21, ·23, ·24, ·241, ·29, ·34 |
| α | ·202 |
| P and Q | ·22 |
| R | ·4 |
| P | ·201, ·25, ·26, ·27, ·28, ·3, ·31, ·32, ·33, ·35 |

The shared hypotheses of `star36_order` include representatives for P, Q and α. The smaller requirements above come from the individual proofs.

The negative results are particularly well delimited. They use a binary function letter on individuals of order at least two, with the available reducibility arities bounded by one. An equality with that relation on the right supplies a predicative representative through `phi_right` and `red_of_phi`, contradicting `arity_survives`. For ·25 the proof separately obtains the inclusion of the field in V.

This establishes failure of general derivability in the indicated experimental calculi. It does not establish the necessity of these assumptions at all instances, or settle strict comprehension for the remaining propositions.

I count 35 theorem declarations in `Star36.lean` and six in `Star36Premisses.lean`. The register contains 41 entries, with the stated distribution of three and thirty-eight by axiom list. I verified that distribution in the register, without reproducing Lean's axiom computation.

**Sources verified:** S36, `Star36Premisses.lean` §§1–3, `Star36.lean` individual theorem signatures, `DERIVABILITY.csv`, `VERIFIED-DECLARATIONS.csv`, `SPECIFICATION.md` §§4–5 and `ROUTES.md` §5.

---

## 3. The notice of p. 291

**Verdict — accept its scope and each of the nine applications.**

The transcription puts the notice immediately after ∗36·13. The words that ∗36·11, “as it is used in each case, is not referred to again” give unusually direct authority. [Public transcription, p. 291](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

I agree with all three limits.

- **Beginning at ∗36·2.** ∗36·13 precedes the notice and expressly cites ·11.
- **Within ∗36.** The context concerns the following results derived from the preceding number.
- **For ∗36·11 alone.** The text identifies the omitted reference. It grants no further authority for substitutions of equals, reordering, description elimination, or uncited mathematical propositions.

### Individual decisions

I compared the fourteen rows of `T4-STEPS.csv` with the corresponding Lean terms and the formulations of the cited laws of ∗35.

| Route | Cited law | Verdict | Evidence |
|---|---|---|---|
| ∗36·2 | ∗35·15 | **Accept E** | The two factors each have equal first and second limits. The resulting intersection has α ∩ β at both ends. |
| ∗36·203 | ∗35·18 | **Accept E** | The first equation of the chain supplies exactly the required intersection with an unrestricted Q. |
| ∗36·23 | ∗35·422 | **Accept E** | The same α occurs on both sides of each of the three restrictions involved. |
| ∗36·24 | ∗35·432 | **Accept E** | Both inclusion hypotheses become α ⊂ β. Their contraction is propositional. |
| ∗36·241 | ∗35·462 | **Accept E** | The relation inclusion is preserved under the same two limits. |
| ∗36·27 | ∗35·75 | **Accept E** | The final equation gives the null relation when the other limiting class is also Λ. |
| ∗36·28 | ∗35·76 | **Accept E** | The last equation is precisely the universally limited relation equal to P. |
| ∗36·29 | ∗35·822 | **Accept E** | Specializing the two limiting classes to α produces the intersection with α↑α. |
| ∗36·34 | ∗35·53 | **Accept E** | Taking the converse reverses the order of the limiting classes, which coincide. The description has the scope required by ·53. |

The other three applications are legitimate within PARTIAL routes.

- At **·21**, record the specific conversions separately from the additional equations and replacements.
- At **·26**, the two applications correctly convert the two restrictions on Q. They contribute nothing to the derivation of the two separate null-intersection hypotheses.
- At **·4**, the two branches correctly identify the direct restriction. The evidence would be clearer if the equations taken from ∗35·21 and their reversals were separated from the definitional rewriting. The present `before` expressions already reverse or combine equations from that chain.

The 14 entries therefore represent fourteen records of conversion at twelve routes. Several records cover multiple occurrences of the same substitution. They should not be described as a count of individual symbol replacements.

I would retain all fourteen historical records.

**Sources verified:** Standard §4.8(3), `NOTICES.csv` N25. S36, `T4-STEPS.csv`, `Star36.lean`, `Star36Premisses.lean:dis36_01`. S35, relevant rows of `STATEMENT-FIDELITY.csv`. G36, `notice-routes.csv`, `GRAPH.md`. [Public transcription, pp. 291–292](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

---

## 4. Does T2 already suffice?

**Yes. I would settle this point in favour of T2.**

There is a strong textual reason for this conclusion in addition to the Lean identity.

On pp. 11–12 PM distinguish definitions from asserted propositions. On p. 102 they explain the use of a definition to express an already asserted proposition in different symbols. The reference to the definition is distinguished by round brackets. [Public transcription, introduction and p. 102](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

That describes exactly the operation involved here. An assertion already supplied by ∗35 is expressed using a symbol defined in ∗36.

The formal evidence is decisive within the project's standard.

- `star36_01` is proved by `rfl`.
- `dis36_01` proves the identity of the underlying formulas by reflexivity.
- The nine Lean proofs use the corresponding propositions of ∗35 directly, with the required specializations and elementary projections.
- None needs to invoke the asserted reflexive equality `p36_11` as a mathematical premise.

The treatment of the **printed** citation of ∗36·11 at ∗36·13 is a particularly good internal precedent. The audit already discharges it by definition. The same conversion does not acquire mathematical substance merely because PM announce that they will cease printing its number.

### Recommended treatment

I would distinguish three questions in the register.

| Question | Answer |
|---|---|
| Did PM expressly authorize the omission of ∗36·11? | Yes, N25. |
| Does fidelity to the printed inference require an additional substantive theorem here? | No, T2 suffices. |
| Should the historical reading that follows announced references retain ∗36·11? | Yes, provided that reading is explicitly defined as following historical references, including discharged ones. |

This retains the project's historical evidence and avoids losing an unusually clear statement by PM about their method.

It also has an important consequence for the figures.

| Treatment | Local EXACT | Inherit P, printed | Inherit P, expanded |
|---|---:|---:|---:|
| Current historical convention | 287 | 161 | 187 |
| T2 permitted, historical announced references retained | 287 | 161 | 187 |
| T2 permitted, these twelve direct N25 dependencies removed from the expanded calculation | 287 | 161 | 185 |
| Neither T2 nor N25 admitted, on the existing graph | 278 | 161 | 185 |

I reproduced the third line by removing just the direct announced ∗36·11 dependencies, retaining the printed citation at ·13. The two changing inherited classifications are ·24 and ·241.

**My recommendation is the second line.** The existing expanded figures can stand. The nine entries in `class_rests_on_it` should change to reflect that the notice is independently dispensable under T2. The claim in `INHERITED-FIGURES.md` that nine classifications await acceptance of the notice would then cease to apply.

The 3 EXACT and 20 PARTIAL alternative in S36 is a legitimate conditional calculation. Both permissions have to be denied to produce it.

**Sources verified:** Standard §§3, 4.8(3), 5. S36, `Star36.lean`, `Star36Premisses.lean:dis36_01`, `ROUTE-CLASSES.csv` at ·13, `ROUTES.md` §3. G36, `build_graph.py:followed`, `notice_routes`, `inherited.py:without`, `notice-routes.csv`, `INHERITED-FIGURES.md`.

---

## 5. Is ∗36·11 itself PARTIAL?

**Yes. Retain PARTIAL at ∗36·11 and ∗24·101.**

There is a good argument for the other view. PM print the definition as their entire authority at ∗36·11. They plainly regard the result as immediate. A historical system that admits the immediate assertion of a defining equation could recognize this as fully faithful.

The difficulty is the distinction PM themselves make between a definition and an assertion.

At ·11, writing out both sides leaves

\[
\vdash\;(\alpha\mathbin{\text{↿}}P\mathbin{\text{↾}}\alpha)
       =(\alpha\mathbin{\text{↿}}P\mathbin{\text{↾}}\alpha).
\]

There remains an assertion of equality. Definition alone has supplied the common expression. The proposition that this relation is equal to itself still requires the applicable reflexivity principle.

The two Lean results make the distinction unusually transparent.

| Lean result | What it establishes |
|---|---|
| `star36_01` | The defining identity in the implementation |
| `p36_11` | A derivation in the reconstructed calculus of the asserted relation equality, using `k20_2` at the binary argument type |

The latter is the use of ∗21·2 identified by the audit.

At ∗24·101, ∗22·831 allows the reversal between \(\alpha=-\beta\) and \(\beta=-\alpha\). Instantiating it with Λ and V requires the assertion \(\Lambda=-V\). Definition ∗24·02 makes the two expressions coincide, and ∗20·2 supplies the remaining class reflexivity assertion.

PM's explanation on p. 102 specifically concerns another expression for a proposition already asserted. It gives stronger support to the decision in §4 than to the proposed promotion here.

One could adopt a fresh, explicit convention for asserting definitional equalities without printing their reflexivity principle. It would need to be justified and applied consistently to earlier cases. The existing T2 rule does not establish it.

**Sources verified:** S36, `Star36.lean:star36_01`, `p36_11`, `LOCAL-FIDELITY.csv`. Standard §§3 and 5. PR 223 at `5a579903`, `handover/star24/ROUTE-CLASSES.csv`, ∗24·101. [Public transcription, pp. 11–12 and 102, ∗22·831, ∗24·02, ∗24·101 and ∗36·11](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

---

## 6. Review of the new graph code

**Overall verdict — the supplied figures reproduce. The normalization and exchange checks need further restrictions before being relied upon in new cases.**

I tested the evidence path using in-memory CSV records, `build_graph.py:readings`, the serialized evidence and `inherited.py:permits`. All nineteen submitted p. 272 normalized records returned the expected permissions. All fourteen ∗36 T4 records returned N25 for ∗36·11.

I also ran ten selected regression tests from `Tests/test_dependency_graph.py`. For the tests whose helper requires a temporary directory, I substituted an in-memory CSV helper preserving the `readings` and evidence path. All ten passed in that configuration.

### 6.1. `operand` and `written_out`

**Verdict — useful, but unsound as a general check.**

#### A. A correctly transcribed expression can be grouped wrongly

The program gives the restriction operators higher precedence than the relative product in general.

That conflicts with two of PM's actual bracket conventions.

| Expression | Required by PM | Program's grouping |
|---|---|---|
| `S \| R↾β` | `(S \| R)↾β` by ∗35·25 | `S \| (R↾β)` |
| `α↿R \| S↾β` | `(α↿R \| S)↾β` by ∗35·27 | `(α↿R) \| (S↾β)` |

For the first expression, the program produces the component

```text
S|(ûv̂(uRv.v∈β))
```

The expansion demanded by the printed convention is

```text
ûv̂(u(S|R)v.v∈β)
```

I supplied the unbracketed printed expression and each of those proposed normalizations in turn. The former received both ∗11·11 and ∗21·43 permission. The latter was refused.

The mathematical equivalence of the two expressions is established elsewhere, notably by ∗35·23. That is precisely why their difference matters to a fidelity checker. A proved equality cannot silently be incorporated into an operation advertised as writing out a definition.

I found no submitted N24 ending requiring a changed verdict on this account. In particular, ·23 has the relevant grouping expressly represented, and ·354 has the restriction on the other argument.

#### B. A correctly transcribed expression can suffer variable capture

The normalizer chooses `u,v` for the first abstract and `w,z` for the next. It does not first check the free letters of the operands.

For example, I supplied a class determined by the formula \(wRu\), where \(u\) is a free parameter, as the first operand of ↑.

```text
(ŵ(wRu))↑β
```

The program produced

```text
ûv̂(u∈ŵ(wRu).v∈β)
```

The formerly free `u` has been captured. The resulting expression can describe a different relation.

The whole evidence path accepted that normalization. I obtained the corresponding failure for a restriction whose relation operand was itself an abstract containing a free `u`.

The same concern applies to deeper levels of nesting.

**Required correction:** choose fresh binder letters after inspecting the operands, or reject an expansion whenever fresh substitution cannot be established. Comparing the result up to legitimate renaming would also avoid rejecting equivalent normalizations solely because the auditor chose other bound letters.

#### C. Conservative rejection of valid forms

`written_out` currently expects an equation directly, or the particular wording and shape used for an adapted analogous line.

I confirmed that an otherwise acceptable conditional ending involving a normalized restriction can be refused. For example, `equality_ending` recognizes a description-free conditional equality with an abstract on the first side, while `written_out` fails to handle the corresponding printed proposition beginning with its hypothesis.

This is a coverage problem. The recognizer should first separate the hypothesis, preserve it, and then normalize the two sides.

#### D. Incorrect or incomplete evidence

The comparison is bypassed when the quoted `ending_as_printed` contains none of the three recognized operators. The existing tests themselves acknowledge that unrelated wording can allow a proposed normalization through.

Likewise, for an analogous proof, the parser compares the auditor's supplied adapted line. It cannot establish that this line genuinely follows from the printed model.

This is acceptable only with the existing independent requirement to inspect the original and certify the normalization. The README's description of the check should make its restricted reach clear.

**Sources verified:** G36, `inherited.py:operand`, `written_out`, `equality_ending`, `permits`; `build_graph.py:readings`; `Tests/test_dependency_graph.py`. S35, `STATEMENT-FIDELITY.csv` at ·24, ·25 and ·27, and the normalized `T4-STEPS.csv` evidence. [Public transcription, ∗35·24–·27](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 6.2. `repeated_binder`

**Verdict — satisfactory for the defect it was introduced to correct.**

The following failures of the previous recognizer are corrected.

- Two identical adjacent hatted binders are refused.
- Duplicate letters in a single quantified list are refused.
- Repeated arguments in a genuine function application such as `f(u,u)` are allowed.
- The earlier `f(u,v)` coverage discrepancy is corrected.

The function checks repetition at one binding site. It is not a test of capture during substitution. The example in §6.1 B passes because the newly introduced binders have different names.

I also confirmed that nested separate quantifiers using the same letter are treated differently from duplicate entries in one list. That distinction is reasonable in itself.

The remaining material problem is freshness of the expansion, which belongs in `operand` or its caller.

**Sources verified:** G35 and G36, `inherited.py:repeated_binder`, `known_signs`, `formula`, `term`, `lists_only`, and the corresponding regression tests.

### 6.3. `supposing`

**Verdict — sound for the stated counterfactual.**

The new implementation changes both the local classifications and the relevant ancestry. In particular, it gives the three hypothetical proofs their ∗21·3 dependency.

I compared this with a separate traversal in which I assigned the three propositions EXACT and explicitly gave them ∗21·3 and their definitions.

| Original EXACT routes | Printed P | Printed A | Expanded P | Expanded A |
|---|---:|---:|---:|---:|
| ∗35 | 10 | 10 | 13 | 7 |
| ∗36 | 10 | 2 | 12 | 0 |

All agree with the revised calculation.

There is a minor limitation to the general description of the function. It unions the supplied references with the existing references. This is appropriate when supplying proofs for previously unproved entries. A general hypothetical replacement of an existing proof would require the option of removing dependencies as well.

**Sources verified:** G36, `inherited.py:SUPPOSED`, `supposing`, `supposed_table`, `classes_behind`; `INHERITED-FIGURES.md`. S35 and S36, `ROUTES.md` §4.

### 6.4. N25 in `inherited.py`

**Verdict — the numerical limits are right. The semantics remain dependent on the audit.**

I obtained the following results.

| Source | Target | Result |
|---|---|---|
| ∗36·13 | ∗36·11 | Refused |
| ∗36·2 | ∗36·11 | Allowed |
| ∗36·201 | ∗36·11 | Allowed |
| ∗36·2 | ∗36·13 | Refused |
| ∗37·2 | ∗36·11 | Refused |

This is the correct section, starting proposition and omitted target.

There are two limitations.

**Correctly formed but inapplicable records.** The checker does not establish that the route is putting a cited proposition of ∗35 into ∗36 notation. It will accept the target at ·201, for example, even though the actual record correctly uses ·2 instead. It also has no structural check of what the stated conversion does.

**Inconsistent evidence.** I changed the structured page to 272 while retaining the authority text mentioning p. 291. N25 still passed because the parser finds the required page somewhere in the resulting words. A record with a missing lemma and arbitrary `before` and `after` expressions can also get through the N25 permission test. The build's separate lemma check is conditional on the presence of serialized evidence, which N25 does not currently require.

For the present small closed section, a reviewed list of the twelve routes and their individual conversions would be sufficient protection. I would also require an exact structured page, exactly ∗36·11 in the derivation, and the relevant definitional witness.

There is no reason to widen this notice prospectively to ∗37.

**Sources verified:** G36, `inherited.py:NOTICES`, `place`, `pages_named`, `permits`; `build_graph.py:readings`, notice and lemma checks; S36, `T4-STEPS.csv`. Standard §4.8(3).

### 6.5. `exchange`

**Verdict — correct on the submitted exchanges, incomplete as a general validator.**

The improvement over the earlier implementation is substantial.

- ∗35·671 is recognized as cited by ∗11·23.
- ∗35·672 is recognized as drawing the same citation from ·671.
- An uncited ∗11·23 can now be represented with its own number.
- Unknown authority words are rejected.
- Duplicate occurrence identifiers are checked.

Two important limitations remain.

#### A. Correct records with different occurrences

`gaps` is still indexed by proposition and exchange theorem, without the occurrence identifier. If the same theorem is licensed by analogy at one occurrence and uncited at another, the gap on the latter prevents the former from receiving the directed-analogy classification.

The new occurrence identifier is used for uniqueness. It needs to participate in the authority and gap checks too.

#### B. Incorrect authority records

I obtained acceptance in constructed cases where:

- a route with no directed analogy was marked `directed analogy`;
- another proposition was named as its model simply because that proposition happened to cite the exchange;
- ∗36·11 itself was supplied as the theorem making a supposedly directed exchange.

The `directed analogy` branch does not verify membership in `PERMUTATIONS` or the existence of a direction. The model branch checks the model's citation list without verifying that this is the route's actual model.

These are malformed or historically false authority records. They do not invalidate the two actual ∗35 decisions. There are no ∗36 exchanges.

The fix is to check the theorem against the supported exchange set, tie the authority to the route's actual direction and model, and retain occurrence-level information throughout.

**Sources verified:** G36, `build_graph.py:readings`, `PERMUTATIONS`, `DIRECTED`, `exchange`; G35 corrections to those functions. S35, `EXCHANGES.csv` and `ROUTE-CLASSES.csv` at ·671 and ·672. S36, `EXCHANGES.csv`.

### 6.6. `uncited_in`

**Verdict — the previous loss of residual grounds is corrected.**

I verified the following examples directly through `uncited_in` and `impact.py:grounds`.

| Route | Numbered requirements | Residual ground retained |
|---|---|---|
| ∗35·26 | 21·22, 21·43 | Replacement under ↿ and ↾ |
| ∗36·201 | 21·22, 23·5 | Replacement of a relation under ⥏ |
| ∗36·202 | 21·22, 22·5 | Replacement of a class under ⥏ |
| ∗36·21 | 21·22, 22·51, 35·21 | Replacement under the restriction operators |
| ∗36·31 | 21·22 | Replacement of a class under ⥏ |
| ∗36·32 | 21·21, 21·22 | The same |
| ∗36·4 | 21·21, 21·22 | Replacement under ↾ and ↿ |

These requirements appear independently in the generated impact assessment.

Two qualifications are worth preserving.

- `uncited_other` is a single string. Where that string describes several distinct operations, it is one aggregate ground in the calculation.
- The program trusts `none` when explicitly supplied. Changing the ∗35·26 field to `none` removes the residual requirement even with the original prose retained. The program checks the presence and form of the structured field, without establishing that the prose has been exhaustively classified.

That last example is an inconsistent audit, and ultimately requires audit review. The structured-column fix is still the right one.

**Sources verified:** G36, `build_graph.py:uncited_in`, `impact.py:grounds`, `IMPACT.md`; S35 and S36, `ROUTE-CLASSES.csv`, columns `uncited`, `uncited_numbers`, `uncited_other`.

### 6.7. `notice_routes`

**Verdict — the generated list is accurate under its present definition, with an important limitation exposed by N25.**

I regenerated the notice-route list in memory from the reading edges and obtained the submitted table, including twelve N25 routes and the nine indicated EXACT ones.

I accept its treatment of an expressly refused verdict and its distinction between a reviewed and unreviewed application.

The function decides that a local classification rests on a notice if the relevant omission has no other permitting notice and the route is better than PARTIAL.

That is an adequate test for whether there is another **notice**. It cannot see another justification under T2. The current N25 results demonstrate the difference.

I recommend representing both facts separately.

- `authorized_by_notice` records the historical source and its verdict.
- `class_rests_on_it` records whether the route would actually fall without that authority after all other admissible grounds have been considered.

The latter should be false for these nine routes under my conclusion in §4.

There is also a prospective limitation in recording verdicts by proposition alone. ·16 and ·17 of ∗35 each have two independently material endings. If a future review accepts one occurrence and refuses another, an occurrence-level verdict would be needed.

**Sources verified:** G36, `build_graph.py:LISTED`, `REVIEWED`, `notice_routes`; `inherited.py:REVIEWED_ENDINGS`, `REVIEWED_291`, `page`; `notice-routes.csv`, `GRAPH.md`, `INHERITED-FIGURES.md`. Standard §§4.8 and 5.

---

## 7. Provisional start on ∗37

**Yes.** I support a provisional start under the following six conditions.

1. **Settle the T2 and N25 distinction.** Record the nine accepted applications and the three applications within PARTIAL routes. Preserve PM's announced omissions in the historical reading. Correct the claim that nine local classes necessarily depend on that permission.

2. **Correct the ∗36 records.** Separate the operations in the T4 evidence at ·21 and ·4, clarify the rejected ending at ·25, and record the implementation of ·33 including `join22`. Check the resulting helper-to-proposition edges.

3. **Preserve the inherited-class qualifications.** Keep ∗35·101–·103 and ·472–·474 UNRESOLVED. Continue to publish the printed and expanded readings together, distinguish a PARTIAL ancestor from inherited PARTIAL, and explain the model-following limitation for analogous proofs.

4. **Repair the normalization checker before relying on further affected endings.** Enforce ∗35·25 and ·27, prevent capture by newly introduced binders, and handle conditional normalized propositions explicitly. Add regression cases through the full evidence path. Keep individual review of new class-determining applications.

5. **Keep the omission and exchange rules narrow.** N25 ends with ∗36. Retain the current N22 restriction and the adopted N24 restrictions. Complete the exchange-theorem, model and occurrence checks before a new case depends on them.

6. **Retain the mathematical and verification controls.** Continue to distinguish definitions from asserted equalities, abstracts from descriptions, and derivability from historical fidelity. Check the outstanding CI results, and obtain an independent image comparison before recording the page readings as independently verified.

Conditions 1 and 2 concern completion of the current historical record. Conditions 4 and 5 become particularly important before accepting new routes that exercise the affected code. I see no mathematical reason to delay exploratory formalization of ∗37 while those corrections are being made.

**Sources:** S36, `ROUTES.md` §§3–7, `SPECIFICATION.md`, the Lean files and audit registers. G36, `build_graph.py`, `inherited.py`, `README.md`, `INHERITED-FIGURES.md`. Standard §§3–5. Package §6, rows 47–50.

---

## Overall judgment

**∗36 can stand as provisional work.** I accept the mathematical statements, the 12 EXACT and 11 PARTIAL local classifications, and the submitted inherited calculations under their stated historical convention.

The most important historical conclusion is that **∗36·11 can remain PARTIAL while the nine later conversions remain EXACT independently under T2**. Those judgments are compatible. One concerns asserting an equality, the other concerns expressing an assertion already obtained.

The main technical correction is the normalization checker. Its current failures could conceal substantive inferences in future applications, although I found no submitted classification requiring reversal because of them.

I support continuing provisionally to ∗37 under the conditions above. The decision remains with Jack or the authorized coordinator. No merging or publication is authorized by this review.
