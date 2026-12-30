# Review for Jack — ∗37, plural descriptive functions

**My recommendation is to correct a small number of matters before merging ∗37 as provisional work.** I found no proposition that I think is mathematically false, and no indication of a vacuous main derivability theorem. I agree with the proposed reading of p. 308 and with both uses of the notice of p. 272.

The principal exception to my agreement with the classification is **∗37·111**. The Lean proof establishes existence directly by reducibility, whereas the record credits it with following the printed references to ∗37·11 and ∗14·21. The distinction matters under this project's standard. There is also a definite error in the statement of the premisses for the order proof of ∗37·106.

I would correct those matters, and the smaller defects in the records below, before merging. I would not require a new mathematical programme or a reconsideration of the earlier chapters.

This is a review for Jack. The decisions to start ∗37 and to adopt the provisional rules belong to the coordinator acting under delegated authority. I do not represent them as decisions Jack made personally.

## Sources and extent of review

I use the following references throughout.

| Reference | Commit and files |
|---|---|
| **L** | PR 245, `4304d724`, `Research/M3/Star37*.lean` |
| **R** | PR 245, `4304d724`, `handover/star37/` |
| **S** | PR 222, `bc89047c`, `handover/fidelity-standard/STANDARD.md` |
| **PM-T** | [Project Gutenberg no. 78050, transcription of Volume I](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm#Page_296) |

I read the definition and statement records, examined the Lean statements of all 132 numbered propositions, and examined selected proofs and auxiliary constructions in considerably more detail. I compared the statements with the public transcription, and the higher classifications with the printed references, demonstration lines and Lean constructions. I also made independent comparisons of the tables and of the theorem bundles.

**I did not read all 4,900 lines of Lean proof bodies.** No numbered proposition was omitted from my statement review. The 69 PARTIAL routes received the grouped review requested, rather than a fresh line-by-line audit of each proof.

I did not see the Michigan page images, either set of Claude's readings of those images independently of the records, or the copy of the dependency graph built with ∗37 added. I did not inspect or review the graph branch. I did not run Lean, Lake, the comparator, the repository checking scripts or GitHub Actions. I made no changes.

---

## 1. Statements, definitions and nonvacuity

**Verdict — substantially correct, with qualifications about the description of the results.** I found no reason to change the formula of a numbered proposition.

### 1.1 The six definitions

| Number | Verdict | Lean treatment |
|---|---|---|
| ·01 | Correct | `star37_01`, `imgK`, `Kls.img`. The existential binds the relatum, with membership in β and the relation in the right order. |
| ·02 | Correct | `reF`, `rE`, `reF_at`. The relation between classes is determined by equality of the first class with the image of the second. |
| ·03 | Correct convention | The converse is taken **after** forming the relation with suffix ∈. It is distinguished from forming the latter relation from the converse. |
| ·04 | Correct | `dis37_04`. The triple operation is the image under the relation with suffix ∈. |
| ·05 | Correct | `EE`, `dis37_05`. Existence and uniqueness are required at each member of the specified class. |
| ·371 | Correct convention | The square applies to the relation with the suffix already attached. |

The register correctly gives `none` as the Lean declaration for ·03 and ·371. These are rules for reading the notation. The claims of six definitions should be understood as four constructions and two conventions, not six separately proved defining equations.

The distinction between ·03 and the parenthesized converse matters particularly at ·102, ·311 and ·341. The Lean statements preserve it.

**Files checked:** L, `Star37Kit.lean`, `Star37.lean`, `Star37De.lean`, `Star37G.lean`, `Star37H.lean`, `Star37J.lean`, `Star37Premisses.lean`; R, `SPECIFICATION.md` §§2–4 and `STATEMENT-FIDELITY.csv`.

### 1.2 The device `Kd`

I accept this construction for the purpose for which it is used.

`Star37Kd.lean` distinguishes a term argument from a class argument by a tag. This is important because the underlying Lean type alone need not make that distinction. The tag selects the appropriate equality, interpretation of a property, interpretation of a relation and membership operation.

In particular:

- `eqv` distinguishes identity of terms from equality of classes.
- `op1` and `op2` provide the appropriate interpretations when one or both arguments are classes.
- `isM` and `isR` do the corresponding work for membership and relational application.
- `Exl` and `Exl2` express the extensionality needed for the subsequent arguments. The constructions supplying the ordinary letters establish these conditions.
- `DV`, `DDV`, `DVV` and `cmp` retain the distinction between application to a description, equality involving descriptions and ordinary relational composition.

The public numbered theorems and their bundles matter here. A general auxiliary result conditional on `Cla` or `Rela` would have been insufficient if those conditions had simply been assumed of PM's arbitrary letters. The applications through `claM`, `relR` and the other interpretation lemmas address that problem.

I found no new primitive hidden in `Kd`. It is a way of organizing proofs in the experimental calculus.

**Qualification.** `Kd` does not establish an unrestricted principle of typical ambiguity at all possible higher types. Its justification is the interpretations actually provided. I would retain that limitation in any description of the achievement.

**Files checked:** L, `Star37Kd.lean`, especially the definitions around lines 33–50, `Star37De.lean`, `Star37E.lean` to `Star37K.lean`, and the `star37_redK*` statements in `Star37Premisses.lean`.

### 1.3 The 132 statements

I checked all the statement headers against `STATEMENT-FIDELITY.csv`. The following are the cases in which the comparison was especially important.

| Numbers | Finding |
|---|---|
| ·101–·106 | Correct distinction between ordinary image, the relation of images, the image of a family and the existence hypothesis. The explicit letter and typing hypotheses of ·106 are proper. Its recorded premisses need correction, discussed in §6. |
| ·11–·14 | The equality and existence assertions have the intended scopes. The extra work required for the abstract in ·11 is real. |
| ·17 ·171 ·18 ·181 | The variables have the intended positions. The different quantifier order at ·171 affects the route, not the truth of the statement. |
| ·23 ·231 ·24 | The domain and converse domain are those of a relation between classes. The use of classes as arguments is significant. |
| ·25–·29 | The types allow the ordinary two-type cases. The two conjuncts of ·29 are both plural images. |
| ·3–·323 | The product and its converse use the right intermediate type and order of arguments. The arrow and `sg`/`gs` expressions remain distinguished. |
| ·33 ·34 ·341 | Correct order of composition of the image operations, including reversal at ·341. |
| ·35–·355 | The pointwise hypotheses are about values of descriptions. They have not been weakened into mere relational composition. See §5 for ·355. |
| ·36–·39 | The one-type restrictions for squares are proper. |
| ·4–·413 | The restrictions are within the domain operation where required. I agree with the reading of the brackets at ·411 and ·412. |
| ·42–·52 | The hypotheses about domains, inclusion and existence are present. The one-type use at ·47 is justified by the two images of the same family. |
| ·6–·69 | The distinction between existence everywhere and existence on the specified class is preserved. The property ψ at ·63 and ·64 has the appropriate typed interpretation. |
| ·7–·713 | The two arrows have opposite types as required. The changed letters at ·703 and ·709 do not alter the statements. |
| ·72–·791 | The equations, empty classes at different types, and existence conditions are properly distinguished. In particular ·73 and ·731 require the indicated common type. |
| ·8–·82 | The relation products, rectangles and images have the right order and types. |

I accept the readings of the damaged or apparently erroneous expressions so far as I can assess them from the text and the mathematics.

The [Gutenberg transcription](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm#Page_298) contains precisely the sort of difficulty reported in `SPECIFICATION.md` at ·2, ·202, ·24, ·29, ·311, ·341 and ·501. At ·341 in particular, the misplaced or missing brackets could give a mathematically different reading. The project's reading follows the product-converse rule and ·34.

I cannot establish from Gutenberg that these are faults of the transcription alone. That part of the finding rests on the reported page readings. The same limitation applies to the damaged references at ·6 and to the reported printing slips at ·67, ·68 and ·354.

### 1.4 Vacuity

I found no contradictory premise deliberately or inadvertently built into the main results. The existence hypotheses can be satisfied by ordinary functional relations, and there are also ordinary instances in which they fail. The conditions on `Kd`, the types and the context serve recognizable purposes.

The equivalence at ·104 is deliberately reflexive after conversion by definition. Likewise the first and last expressions of ·103 coincide by definition. Neither fact makes the intervening mathematical assertion vacuous.

I have **not** independently proved consistency or nonvacuity of every permitted `Hist` instance. My finding concerns the statements and their use of the existing calculus.

---

## 2. Local fidelity

**Verdict — I accept the 35 EXACT routes and 27 of the 28 EXACT-ANALOGUE routes, subject to the corrections of the records below. I would withhold EXACT-ANALOGUE from ·111 in its present implementation.** I found no clear case for raising one of the 69 PARTIAL routes under the standard as it stands.

The reported figures reproduce directly from `LOCAL-FIDELITY.csv`.

| Basis | EXACT | EXACT-ANALOGUE | PARTIAL |
|---|---:|---:|---:|
| Printed demonstration | 23 | 3 | 24 |
| References only | 12 | 18 | 35 |
| Proof directed by analogy | 0 | 7 | 10 |
| **Total recorded** | **35** | **28** | **69** |

### 2.1 The 35 EXACT routes

In the following tables, ordinary propositional manipulation, detachment and genuine conversion by definition are understood. I give the further uncited work that matters to the verdict. The numbers following T3 refer to S §4.

| ∗37 | Verdict | Uncited work and reason |
|---|---|---|
| ·1 | EXACT | Expansion of ·01 and the cited membership rule. |
| ·102 | EXACT | ·101 at the converse relation. No change of kind of argument. |
| ·104 | EXACT | Definition ·05 and propositional reflexivity. |
| ·105 | EXACT | Carry the converse equivalence under the existential, T3-09. |
| ·106 | EXACT | T3-02 and T3-09 under the existence hypothesis. Correct the variable order in the step record. |
| ·13 | EXACT | Generalization under the unchanged hypothesis and the p. 221 allowance for ∗20·43. Correct the T3 description. |
| ·15 | EXACT | Generalize the pointwise implication, T3-01. |
| ·17 | EXACT | Carry the equivalence through the outer universal, T3-07. No exchange. |
| ·18 | EXACT | Introduce the existing witness and generalize under the hypothesis, T3-05 and T3-02. |
| ·2 | EXACT | Generalize under the inclusion hypothesis, T3-02. The substantive passage through the existential is cited. |
| ·21 | EXACT | T3-09 inside the existential and T3-01 at the end. The two implications from the common witness are justified by ∗10·5. |
| ·22 | EXACT | T3-09, final generalization, and ∗20·43 under p. 221. Distribution and the existential disjunction rule are cited. |
| ·26 | EXACT | Carry the equivalence under the existential, generalize and use ∗20·43 under p. 221. |
| ·264 | EXACT | Carry the membership equivalences through the existential quantifiers. The scope change and exchange have printed references. |
| ·29 | EXACT | Generalize the negative result and convert the definition of the existential, with propositional negation. The second half is the printed substitution. |
| ·33 | EXACT | Carry the referenced equivalences through the existentials, generalize and use ∗20·43. The scope moves and the exchange are accounted for by ∗11·55 and ∗11·23. |
| ·35 | EXACT | Generalize over γ under the hypothesis. Join the class equations by the recorded T4.1 derivation from ∗20·43. |
| ·353 | EXACT | Carry the implication through the universal, then use the recorded T4.1 derivation for the class equations. The description equalities have the necessary printed references. |
| ·36 | EXACT | Expand the square by ∗34·02 and apply ·32. |
| ·37 | EXACT | Expand both squares and apply ·34. |
| ·39 | EXACT | Expand the square and apply ·33. |
| ·41 | EXACT | The cited ∗36·11 is discharged by conversion using ∗36·01. This is the case covered by S §5.2. |
| ·45 | EXACT | Specialize the result of ∗33·431 to the present class, T3-03, then apply ·43. |
| ·46 | EXACT | Carry ∗32·181 under the existential and use ∗22·33 under p. 221. The intersection is a class containing a description. |
| ·501 | EXACT | Generalize the pointwise conclusion and carry the implication through the universal as required by the printed lines. No new witness is assumed. |
| ·6 | EXACT | The quantifier consequences of the existence hypothesis, followed by the printed ∗30·4 and the equivalence under the existential. The final class step is cited. |
| ·601 | EXACT | Generalization and the explicitly recorded T4.1 joining of the equations. |
| ·61 | EXACT | Carry implication and equivalence through the universal. The exchange and the substantive rearrangement have printed references. |
| ·62 | EXACT | The witness, generalization and passage to the description are covered by the printed references. |
| ·63 | EXACT | The same quantifier operations as ·61 for ψ. The exchange is cited. |
| ·64 | EXACT | Specialize ·05 by definition and carry the last equivalence under the existential. The substantive exchange is cited. |
| ·65 | EXACT | Expand ·05, specialize the hypothesis, carry the equivalences through the existentials and generalize. P. 221 covers ∗22·33 and ∗20·43. Correct the attribution of the final specialization. |
| ·772 | EXACT | ·77 and ∗24·63 at a class containing a description. |
| ·773 | EXACT | The corresponding application of ·771 and ∗24·63. |
| ·8 | EXACT | T3-09 and the p. 272 ending. See §4. |

The distinction at ·46, ·772 and ·773 is justified. An abstract containing a description can be a class in its own right. These uses do not license putting an arbitrary description for a class letter in every other theorem.

At ·64 and ·65, I agree that ·05 itself permits the conversion. The fact that PM cite ·104 elsewhere does not turn every conversion by ·05 into a substantive omitted inference.

**Files checked:** L, `Star37.lean`, `Star37Prod.lean`, `Star37Lim.lean`, `Star37E.lean`, `Star37G.lean` to `Star37K.lean`; R, `LOCAL-FIDELITY.csv`, `CONCORDANCE.csv`, `TACIT-STEPS.csv`, `T4-STEPS.csv`, `EXCHANGES.csv`; S §§3–5.2. Printed lines compared with PM-T, pp. 296–310.

### 2.2 The 28 EXACT-ANALOGUE routes

| ∗37 | Verdict | Reason and further work |
|---|---|---|
| ·101 | Accept | ∗21·3 at a relation of classes, with ·02. |
| ·103 | Accept | ·1 at the higher type and ·101 under the existential, T3-09. Conversion by ·04. |
| **·111** | **Correct first** | The cited equality and existence inference are not the route actually taken. See below. |
| ·181 | Accept | Directed analogue of ·18, using ∗32·181 and ·105. T3-05 and T3-02. |
| ·201 | Accept | ·2 adapted to relational inclusion. Specialization of the two-variable inclusion and generalization under the hypothesis. |
| ·211 | Accept | ·21 with relational intersection. T3-09 and final generalization. |
| ·221 | Accept | ·22 with relational union. T3-09, generalization, and ∗20·43 under p. 221. |
| ·24 | Accept | Higher-type domain rule. Carry implications and equivalences through quantifiers. The substantive exchange and scope changes are cited. |
| ·451 | Accept | ·45 at the converse, with specialization to the given class. |
| ·47 | Accept | ·45 and ·111 at the class types, generalization of existence and conversion by ·04. Qualification on the auxiliary ·45 below. |
| ·5 | Accept | ·12 and the higher-type form of ·13, followed by generalization and ·04. |
| ·502 | Accept | Directed analogue of ·501, with the domain and converse domain exchanged. |
| ·7 | Accept | ·6 with the right arrow. Explicit ∗32·12 and generalization. |
| ·701 | Accept | ·6 with the left arrow. Explicit ∗32·121 and generalization. |
| ·702 | Accept | ·61, p. 308 and T3-01. |
| ·703 | Accept | ·61 in the opposite direction of the relation, p. 308 and T3-01. |
| ·704 | Accept | ·62 and explicit ∗32·12. |
| ·705 | Accept | ·62 and explicit ∗32·121. |
| ·706 | Accept | ·63, p. 308 and T3-01. |
| ·707 | Accept | ·63 with the other arrow, p. 308 and T3-01. |
| ·708 | Accept | ·64, p. 308, T3-01 and propositional reversal of the equivalence. |
| ·709 | Accept | The corresponding use of ·64 with the other arrow. |
| ·712 | Accept | ·66, p. 308 and T3-01. Inherits the difficulties of ·66. |
| ·713 | Accept | The corresponding use of ·66 with the other arrow. |
| ·73 | Accept | Higher-type ·45, with both existence references printed and generalized. |
| ·79 | Accept | ·601 and explicit ∗32·12, generalized. |
| ·791 | Accept | ·601 and explicit ∗32·121, generalized. |
| ·81 | Accept | Directed analogue of ·8, including the ending. See §4. |

#### The exception at ·111

PM's reference is to ·11 and ∗14·21. The intended route is particularly short. From the assertion that the description equals the image, obtain the existence of the description.

In `Star37G.lean:81`, `k37_111` instead uses `has_name`, `V_re` and `EV_I`. `has_name`, in `Star37F.lean:56`, obtains a predicative representative through `F0.red`. The proof thereby constructs a witness for the value of the description. It does not first take the equality asserted by `k37_11`, which is separately proved at `Star37G.lean:110`, and infer existence from that equality.

There is a close relationship between the two proofs. They share the work establishing the relation between the representative and the image. That explains why the discrepancy is easy to overlook. It does not satisfy me that the printed inference is followed.

The same representative construction is precisely the substantive work for which the project makes ·11 PARTIAL. It should not disappear from consideration when it is performed directly in the proof of ·111.

**My preferred correction** is to obtain the description equality of ·11 and eliminate that equality to obtain existence, by the higher-type instance of ∗14·21. This preserves the proposed local class and the distinction between its local and inherited fidelity.

If the existing proof is retained, I would record the direct construction, the unused printed inference and the additional premiss, and give it **PARTIAL** under the project's treatment of such gaps. That gives **35 EXACT, 27 EXACT-ANALOGUE and 70 PARTIAL**. In either case ·111 inherits PARTIAL.

**Files checked:** L, `Star37F.lean:56`, `Star37G.lean:66–112`, `Star37J.lean:43–46`; R, rows ·11 and ·111 of `LOCAL-FIDELITY.csv` and `CONCORDANCE.csv`; S §§1, 3 and 4.

#### A qualification about the higher-type proofs

`k37_45` in `Star37E.lean:232` proves the general image-existence result directly by reasoning with witnesses. This is a different mathematical proof of that auxiliary result from `p37_45` in `Star37Lim.lean`, which uses the printed route.

I accept ·47 and ·73 as local analogues because they actually employ the independently established higher-type proposition corresponding to ·45. I would make the auxiliary proof's status explicit. It would be misleading to imply that Lean has followed the printed demonstration of ·45 again at every higher type.

The same distinction should be observed in describing the shared implementations of ·61 and ·63. I accept the common implementation of the relevant quantified implication, including the exchange PM cite. I do not take the shared Lean code as evidence that every intermediate printed line has a separately named Lean theorem.

### 2.3 The eight unspecified models

**All eight choices are reasonable.**

| Similar proof | Model | Reason |
|---|---|---|
| ·201 | ·2 | Change monotonicity in the class to monotonicity in the relation. |
| ·211 | ·21 | Replace the intersection of classes by intersection of relations. |
| ·221 | ·22 | The corresponding distribution over union. |
| ·301 | ·3 | Exchange referents and relata and reverse the appropriate relations. |
| ·311 | ·31 | Corresponding converse result, using ·301. |
| ·401 | ·4 | Exchange the two limitations and the two domains. |
| ·502 | ·501 | Exchange domain and converse domain and the two images. |
| ·52 | ·51 | Exchange the two inclusions, using ·502 and ·15. |

The last choice especially is correct. ·502 supplies an ingredient of ·52. The model for the complete equivalence is ·51.

PM direct the reader to make a similar proof. The identification of the corresponding preceding demonstration remains the project's reading. It should continue to be distinguished from a number printed by PM.

**Files checked:** R, `ROUTES.md` §2, `LOCAL-FIDELITY.csv`, `CONCORDANCE.csv`; corresponding `p37_*` statements in L; PM-T, pp. 298–305.

### 2.4 The 69 PARTIAL routes

I independently counted the numbered omissions in the local register. The principal overlapping groups are as follows.

| Omission | Routes | Verdict |
|---|---:|---|
| ∗20·57 | 42 | Retain under the narrow reading of p. 257. |
| ∗20·59 | 22 | Retain. Turning the description equality round is a further inference. |
| ∗20·22 | 10 | Retain where the recorded T4.1 derivation has not been supplied. |
| ∗21·57 | 10 | Retain. Authorization for the class case does not automatically settle descriptions of relations. |
| ∗22·51 | 7 | Retain. Commutativity of class intersection requires its own justification. |
| ∗20·15 | 5 | Retain on the routes given. |
| ∗12·1 | 4 | Retain at ·11, ·14, ·34 and ·66. The substitution of an abstract for a term letter requires the additional work identified. |
| ∗22·44 | 4 | Retain. The missing composition of inclusions is not propositional detachment alone. |
| ∗30·37 and ∗31·12 | 3 each | Retain. Substitution within a domain operation and the identification of the converse description are substantive. |

The remaining groups concerning substitution of class or relation equals, reversal of equations, association, replacement within a product and transfer under a description are also credible reasons for PARTIAL.

In particular:

- **·171** genuinely needs the exchange. The cited ∗10·23 alone gives the other order.
- **·262 and ·263** require congruence of the plural image in its class argument. The absence of a numbered theorem to enter in `uncited_numbers` is no reason to treat this as free.
- **·43 and ·431** receive the benefit of p. 257 for the transfer itself, while the reversal remains wanting.
- **·66** has both the abstract used as the witness and the order of the intersection to account for.
- **·71 and ·711** remain PARTIAL even with p. 308.
- **·74 and ·75** involve genuinely different scopes of the description in the existence assertion. Extensional agreement in a case in which existence is available does not establish a historical authorization to omit that step.
- **·78 and ·781** require reversal of what is asserted. This is distinct from transferring a property under p. 257.
- **·82** requires substitution inside a product and joining the resulting equations.

I found no compelling case here for widening the p. 257 rule. The suggested five promotions under the first extension in `ROUTES.md` §3 are a useful counterfactual. They should not be included in the principal figures.

**Files checked:** R, `ROUTES.md` §3, `LOCAL-FIDELITY.csv`, `T4-STEPS.csv`, `EXCHANGES.csv`; selected corresponding Lean proofs in L; S §§4.1, 4.2 and 4.8(1).

### 2.5 Corrections to the tacit-step records

The counts of 104 T3 rows, 30 T4 rows and ten exchange rows reproduce. I also reproduce the division of T4 into 24, four and two, and the nine cited exchanges and one uncited exchange.

Several descriptions of the transformations need improvement.

| Route | Correction |
|---|---|
| ·106 | In `TACIT-STEPS.csv`, the case of ∗30·4 written with the printed letters must have **yRx**, not **xRy**, on the right of `y = Rʻx`. The terms have potentially different types. |
| ·13 | The last operation described in the row is generalization of an equivalence under the fixed hypothesis. Identify T3-02 there. If T3-06 is also needed for an intermediate implication, record its actual endpoints separately. |
| ·65 | In the last T3 row, the hypothesis already gives the inclusion universally. Its application to x is specialization, T3-03, as in the `all_at` application. Reconsider the current T3-06 attribution. |
| ·6, ·61, ·63 | Distinguish the intermediate quantified transformations in the printed argument from the way the shared Lean lemmas implement them. In particular the first line of ·6, by ·104, is not by itself a fresh application of T3-07. |

These are not grounds for lowering those routes. The required operations are available. They are grounds for correcting records under a standard that specifically requires the rule and its endpoints to be named accurately.

**Files checked:** R, `TACIT-STEPS.csv` and the corresponding `CONCORDANCE.csv` entries; L, `Star37.lean:35`, `Star37Lim.lean:255`, `Star37E.lean:96–230`; S §4.

---

## 3. The sentence of p. 308

**Verdict — yes. I accept §4.9 in substance, including its narrow limits.**

I read the sentence in the [public transcription, p. 308](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm#Page_308). PM identify the two cases, say the hypothesis is “always verified”, give ∗32·12·121 as the reason, and introduce the ensuing applications.

That sequence is good positive evidence. It establishes a reason for the hypothesis of the group of applications that follows. No general principle allowing uncited mathematics is required.

The distinction drawn by the coordinator is correct. This is a reference in running prose. It is not a promise that a specified reference will be omitted in future demonstrations. I would keep it outside T4.

### 3.1 The eight decisions

| Route | Proposition applied | Prose reference | Verdict |
|---|---|---|---|
| ·702 | ·61 | ∗32·12 | **EXACT-ANALOGUE** |
| ·703 | ·61 | ∗32·121 | **EXACT-ANALOGUE** |
| ·706 | ·63 | ∗32·12 | **EXACT-ANALOGUE** |
| ·707 | ·63 | ∗32·121 | **EXACT-ANALOGUE** |
| ·708 | ·64 | ∗32·12 | **EXACT-ANALOGUE** |
| ·709 | ·64 | ∗32·121 | **EXACT-ANALOGUE** |
| ·712 | ·66 | ∗32·12 | **EXACT-ANALOGUE** |
| ·713 | ·66 | ∗32·121 | **EXACT-ANALOGUE** |

For ·702 and ·703, the reference supplies existence for the appropriate arrow, enabling the inclusion criterion of ·61.

For ·706 and ·707 the same existence hypothesis permits the property criterion of ·63.

For ·708 and ·709 it permits the existential criterion of ·64. The reversal of the displayed equivalence is propositional.

For ·712 and ·713 it permits ·66. It does not repair the route of ·66 itself.

I checked the construction `EE_of`, and `E12`, `E121`, `E308`, `E308'` in `Star37K.lean`. The passage from pointwise existence to the restricted universal hypothesis really is available by propositional weakening and generalization. It adds no assumption of existence of a member of β. In particular, β may be empty.

I also agree with applying the sentence to ·71 and ·711 for the same limited purpose. These two routes have an independent problem involving the converse description.

### 3.2 The repeated printed references

They are evidence against an interpretation under which PM regard the earlier sentence as making all subsequent repetition unnecessary. They do not, in my judgement, defeat the reading adopted in §4.9.

There are good reasons for the repetition.

- ·7 and ·701 introduce the two main instances.
- ·704 and ·705 use the pointwise existence proposition directly.
- ·79 and ·791 require unrestricted existence for the application with the universal class.
- ·73 uses ·45, and explicitly cites both existence propositions. It does not depend on the proposed authorization for applications of ·6 ff.

The eight cases above are especially well suited to the prose reference because the hypothesis identified in the prose is precisely the one that must be discharged in the cited result.

I would keep all the existing limits, in particular the restriction to the identified arrows, the named hypothesis, this group of propositions and the separately justified quantifier step.

**Files checked:** S §4.9; R, `P308-CITATIONS.csv`, `LOCAL-FIDELITY.csv`, `TACIT-STEPS.csv`; L, `Star37K.lean:41`, `:189–190` and the subsequent applications. Primary textual comparison with PM-T, pp. 308–310.

---

## 4. The notice of p. 272

### ∗37·8 — accept EXACT

The [printed demonstration in the transcription, p. 310](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm#Page_310), establishes the pointwise equivalence whose endpoints are

\[
x\{(\alpha\uparrow\beta)\mid S\}z
\quad\text{and}\quad
x(\alpha\uparrow\breve S“\beta)z.
\]

The intermediate existential has the expected three factors. The extraction of the fixed membership condition is covered by the printed ∗10·35. The other factor is identified by ·105.

The normalized version correctly expands the rectangle and the plural image. The new bound letters are fresh. The outer arguments x and z have the required types and are free of capture. There is no hypothesis or description requiring an additional existence proof.

The omission of ∗11·11 and ∗21·43 therefore qualifies under S §4.8(2).

### ∗37·81 — accept EXACT-ANALOGUE

The supplied equivalence is

\[
x\{R\mid(\alpha\uparrow\beta)\}z
\quad\equiv\quad
x\{(R“\alpha)\uparrow\beta\}z.
\]

Here the fixed factor is membership of z in β. The remaining existential defines membership of x in the plural image of α under R.

I checked that `p37_81` actually uses the corresponding product and rectangle reasoning, with ·1 in place of ·105. Reordering the conjuncts requires no new substantive theorem.

All four conditions for taking an ending from a model are satisfied.

1. PM explicitly direct the proof to be made as in ·8.
2. ·8 has a qualifying ending.
3. The turned ending is recorded separately, with matching arguments, types and expansions.
4. The different placement of the fixed factor and the change from ·105 to ·1 are accounted for.

The record correctly identifies the supplied line as the project's construction. PM have printed no such line at ·81.

### Qualification concerning the check

I accept both applications **on the individual mathematical and textual evidence**. `ROUTES.md` §8 says that the graph copy required an additional rule for the plural-image notation. I did not see that code or its execution. The reported `ending_checked=yes` is not an independent machine-check result of this review.

Both routes inherit UNRESOLVED, through ∗35·103. That limitation must accompany their local classes.

**Files checked:** L, `Star37Prod.lean:280–310`; R, `P272-ENDINGS.csv`, `T4-STEPS.csv`, `ROUTES.md` §§3 and 8; S §4.8(2). The original notice was assessed here through the standard's recorded text and conditions.

---

## 5. The scope at ∗37·355

**Verdict — the whole equation is the right reading. The proposed counterargument against the narrower scope is mathematically sound.**

The right member of the equation is a plural image of a described class. The expression denoting that image is not itself a proposition. On the ordinary smallest-proposition reading of the description rule, the equation is the relevant proposition.

The substitution of the image relation for P in ·353 also supports this reading. Its application to the value of Q requires that value to exist.

I examined `DVV`, `cmp`, `reF`, `k37_355` and `p37_355`. Their combination retains the existence and uniqueness requirement on the intermediate value of Q. It does not silently identify the singular composition with an ordinary unrestricted relative product.

### A concrete counterexample to the narrow reading

Take a type with just one argument z, and let γ contain z.

- Let S have the unique value s at z.
- Let R have the unique value Λ, the empty class, at s.
- Let Q have no value at z.
- Let P be the empty relation, for example.

Under the proposed narrow reading, membership in the image formed using the nonexistent described class is false everywhere. That image is therefore Λ. The left side of the hypothesized equation also has value Λ.

The narrowly read hypothesis holds at every z.

But the left side of the conclusion is the family containing the empty class. The right side is the empty family, since the image of γ under Q is empty.

\[
R“S“\gamma=\{\varnothing\},
\qquad
P“ʻQ“\gamma=\varnothing.
\]

These are different families. The distinction between the empty class and the family containing the empty class is essential.

Under the wider reading the hypothesis fails in this example, as it should.

This is an argument on paper. I did not formalize the counterexample. It provides a further reason to accept the project's reading, independently of the success of the Lean proof.

The route remains PARTIAL for the separate missing references concerning the passage between the description of the image and the image itself.

**Files checked:** L, `Star37De.lean:33`, `Star37G.lean`, `Star37H.lean:24,257`, `Star37J.lean:210`; R, `SPECIFICATION.md` §3 and `ROUTES.md` §3. Text compared with PM-T, p. 303.

---

## 6. Inheritance and derivability

### 6.1 Inheritance

**Verdict — the reported ∗37 figures reproduce from the supplied records. Full dependency verification remains outstanding.**

I recalculated the following distribution from `INHERITED-FIDELITY.csv`. These are the figures for the classifications as submitted.

| Local class | UNRESOLVED | PARTIAL | RECONSTRUCTED | EXACT-ANALOGUE | EXACT | None |
|---|---:|---:|---:|---:|---:|---:|
| EXACT | 2 | 24 | 1 | 4 | 3 | 1 |
| EXACT-ANALOGUE | 1 | 24 | 0 | 2 | 1 | 0 |
| PARTIAL | 7 | 60 | 0 | 2 | 0 | 0 |

With the authorized omitted references followed, the first row becomes **2, 27, 0, 2, 3, 1**. The other two rows remain the same.

I reproduce the three changes of inherited class at ·33, ·39 and ·65. I also reproduce equality of the class distributions under the two corresponding substituted readings.

The ten UNRESOLVED cases break down as follows.

| ∗37 routes | Recorded UNRESOLVED sources |
|---|---|
| ·402 ·41 | ∗35·102 |
| ·411 ·413 ·42 | ∗35·101 and ·102 |
| ·412 ·421 | ∗35·101 |
| ·8 ·81 ·82 | ∗35·103 |

There is no indication in these entries that an UNRESOLVED ancestor has been displaced by a PARTIAL one.

I compared the local and inherited columns in the combined register, and checked propagation through the ∗37 references and models. I found no inconsistent inherited class in those comparisons. The omission of named sources in the entries inheriting EXACT is consistent with the convention used in this register.

The counterfactual local counts in the report also calculate correctly from the submitted classes.

| Reading | EXACT | EXACT-ANALOGUE | PARTIAL |
|---|---:|---:|---:|
| Both accepted | 35 | 28 | 69 |
| Without p. 308 | 35 | 20 | 77 |
| Without p. 272 | 34 | 27 | 71 |
| Without both | 34 | 19 | 79 |

If ·111 is reclassified instead of corrected in Lean, the EXACT-ANALOGUE count decreases by one and PARTIAL increases by one in each row. In the principal inherited table the corresponding entries would change from 24 to 23 and from 60 to 61 in the PARTIAL column.

The citations of ·111 lead to ·12, ·47 and indirectly ·5. Those already inherit PARTIAL. Their inherited **sources** would need updating even where the class does not change.

**What I have not verified:** the complete transitive ancestor sets outside ∗37, the graph's interpretation of the new prose references and notation, the sufficiency of the proposed changes to the graph programs, and the reported totals of 185 and 214 out of 322 through ∗37. These are reports from the unseen copy.

**Files checked:** R, `LOCAL-FIDELITY.csv`, `INHERITED-FIDELITY.csv`, `ROUTE-CLASSES.csv`, `P308-CITATIONS.csv`, `ROUTES.md` §4; S §7.

### 6.2 The derivability claims

**Verdict — the main sufficiency results have the advertised coverage, with a material correction for ·106 and some necessary qualifications about the two groups of 66.**

I matched the proposition numbers in the theorem bundles with the individual assignments in `DERIVABILITY.csv`.

| Lean theorem | Propositions accounted for | Verdict |
|---|---:|---|
| `star37_red1` | 20 | Correct coverage |
| `star37_red2` | 20 | Correct coverage |
| `star37_red3` | 20 | Correct coverage |
| `star37_red4` | 5 | Correct coverage |
| `star37_red106` | 1 | Correct, including the symmetry and substitution obligations |
| `star37_redK1` | 18 | Correct coverage |
| `star37_redK2` | 18 | Correct coverage |
| `star37_redK3` | 18 | Correct coverage |
| `star37_redK4` | 12 | Correct coverage |
| `star37_order1` | 20 | Correct with the stated letter conditions |
| `star37_order2` | 20 | Correct with the stated letter conditions |
| `star37_order3` | 20 | Correct with the stated letter conditions |
| `star37_order4` | 5 | Correct with the stated letter conditions |
| `star37_order106` | 1 | The theorem is soundly qualified. The register is not. |

The reducibility bundles cover 132 distinct propositions. The order bundles cover the intended 66. I found no missing or wrongly assigned number in this comparison.

The `red12` instance in `Star37Premisses.lean` does substantive work. It supplies the required instances from the conditions on the context and the two arities of reducibility. It also supplies the symmetry and substitution results needed in the class part. It does not merely take the desired 132 conclusions as hypotheses.

#### Correction required at ·106

`Star37Premisses.lean:385` has the hypothesis

```lean
[RdC (Hist G .order r ks) R]
```

in `star37_order106`.

The theorem uses the substitution result for R in obtaining the required instance for the section of R. The numbered proof `p37_106` itself asks for `HSymm` and `HSubs`. Those obligations are visible in `Star37Lim.lean:255`.

The row of `DERIVABILITY.csv` gives no letter condition for the order result and says that no letter is concerned. That is too strong.

The distinction is worth preserving. The general numbered proof can take an explicit substitution property without an explicit `RdC R` parameter. The supplied order proof establishes the required property under the representative condition on R.

**Correct the row to state that the order proof requires R to have a predicative representative**, or supply a different theorem establishing the result without that instance. I found no such theorem in this submission.

This does not lower the historical class of ·106. It corrects the separate account of derivability.

#### The two image-existence theorems

- `img11_red` gives the required instance from expression reducibility at arity one, with the typing and predicativity hypotheses in the theorem.
- `img11_order` gives it with `WFC G`, `Rich G`, predicative argument types and `order b ≤ order a`, for R with the required predicative representative.

The use of β has been dealt with by the available class calculus. I agree with the essential distinction in `ROUTES.md` §5.

The phrase that ∗12·1 gives the result “with no condition” should mean **with no comparison of orders required**. It should not imply the absence of all typing, calculus or arity conditions.

#### The two groups of 66

The numerical split is right. The description of the split in `ROUTES.md` §§1 and 5 and in `CLAUDE-HANDOVER.md` is too categorical.

Several propositions in the `redK` group, including ·35, ·353, ·6 and the subsequent general propositions, have perfectly good applications to ordinary terms. They have been proved in a family of results also handling classes. That is why they occur in this group.

The accurate claim is that comprehension by order has been established for **the specified 66 propositions of the order bundles**, under the appropriate conditions. It has not been examined generally for the other 66. `DERIVABILITY.csv` already makes that distinction more carefully in several rows.

None of these theorems shows that reducibility is necessary, or that the remaining propositions fail under comprehension by order.

**Files checked:** L, `Star37Premisses.lean`, particularly §§1–3 and lines 76–87 and 385 onward, `Star37Lim.lean:255`, `Star37Kd.lean`; R, `DERIVABILITY.csv`, `ROUTES.md` §§1 and 5.

### 6.3 Declaration and records checks

I reproduced the following figures independently from the files.

- 513 theorem declarations and 513 declaration-register entries, agreeing in names and source files after accounting for the `M3.Is` namespace.
- 45 entries reporting no axioms, 97 reporting `propext` and `Quot.sound`, and 371 also reporting `Classical.choice`.
- No occurrence of a new axiom, `sorry` or `admit` in the source check I made.
- All the submitted `handover/star37/SHA256SUMS` entries matched.
- The diff from `0435f03` to `4304d724` changes nine record files and no Lean file.

The axiom count is my count of the recorded results. I did not independently obtain the axiom lists from Lean.

I also inspected the changes adding ∗37 to the comparator workflow and the two checking scripts. I saw no removal of a check in those changes.

---

## 7. Merge readiness

### 7.1 Conditions for the start

The exact text of the earlier answer's §7 is not present in the material I can presently consult. I do not claim a word-for-word comparison with it. On the substantive conditions concerning ∗37, my assessment is as follows.

| Condition | Assessment |
|---|---|
| A provisional start under the proper delegated authority, with the decision attributed accurately | **Met**, on the history supplied by the user. |
| Separate statement fidelity, historical route fidelity, inheritance and formal derivability | **Met in structure**, with the specific corrections identified above. |
| Record the scope and type decisions, including applications to classes and descriptions | **Met**, subject to the limitations of the page evidence. |
| Preserve the narrow interpretation of notices and review every new class-changing use individually | **Met by the mathematical review here.** The graph implementation remains outside this finding. |
| Account for the routes and premisses without hiding an additional substantive inference | **Partly met.** Correct ·111, the order claim at ·106 and the identified T3 entries. |
| Preserve the inherited weaknesses and establish the final checked state | **Partly met.** The records reproduce internally. The independent graph reconciliation and final checks remain outstanding. |

The lack of an independent reading of the physical pages remains a limitation and should continue to be recorded.

### 7.2 What must be corrected first

In order of importance:

1. **∗37·111.** Make the Lean route follow ·11 and the existence inference of ∗14·21, or lower and document the present route. Recalculate affected figures and sources if the class changes.
2. **∗37·106.** Correct the order premiss in `DERIVABILITY.csv` and the reversed relation in `TACIT-STEPS.csv`.
3. **The tacit-step descriptions.** Correct the operations and their attribution at ·13, ·65 and the identified quantified steps around ·6, ·61 and ·63. Propagate those corrections through the duplicated records.
4. **Qualify the summary of derivability.** Describe the two groups of 66 by what has been proved. Make the representative hypotheses clear.
5. **Reconcile the final records and checks.** Update the hashes, rerun the declaration and record checks, and obtain successful checks on the actual corrected head and the proposed combined tree.

I would also require the published repository state to distinguish clearly between the graph through ∗36 and the provisional ∗37 inheritance figures until the ∗37 graph has been committed and reconciled. The uncommitted copy cannot serve as the project's reproducible graph result.

If the merged repository is to claim that its graph already covers ∗37, that reconciliation must come first.

### 7.3 What may follow later

- An independent examination of the Michigan pages, especially the damaged and disputed readings.
- A formal counterexample for the narrow scope at ·355.
- Investigation of comprehension by order for the remaining propositions, different orders of argument types, and necessity of particular instances of reducibility.
- Further work on the narrower and wider interpretations of p. 257.
- Improvements to the higher-type auxiliary proofs and their presentation, including the independent proof of `k37_45`.
- Audit of the earlier unclassified dependencies and resolution of the inherited PARTIAL and UNRESOLVED routes.

These are limitations of the provisional result. They need not prevent its inclusion in main with an accurate account of what has and has not been established.

### 7.4 Can §4.9 go in as it stands?

**Yes as a substantive rule. A small documentary update is needed.**

I would keep its authority, restriction of scope, treatment as an actual prose citation, separate treatment of the quantifier inference, and record of the contrary evidence.

The present sentences saying that Codex has not reviewed it and that ∗37 was unfinished should be dated explicitly as part of the decision history or supplemented with the outcome of this review. The equivalent outstanding-review wording in `ROUTES.md`, `P272-ENDINGS.csv`, `P308-CITATIONS.csv`, `T4-STEPS.csv` and the handover should also be brought up to date, without rewriting the original decision as Jack's own.

**Files checked:** S §4.9 and version history; R, `ROUTES.md`, `SPECIFICATION.md` and the evidence tables; `CLAUDE-HANDOVER.md` and the workflow and script diffs at `4304d724` against `3a49ed6f`.

---

## Overall judgement

**Correct first, then merge as provisional work, subject to successful final integration checks.**

The main mathematical construction of ∗37 is credible. I support the treatment of plural images, the whole-equation scope at ·355, the eight applications of the sentence of p. 308 and the two endings under p. 272. I found no reason to require a change to the statement of any of the 132 propositions.

The principal outstanding historical question is confined to the proof of ·111. The strongest formal overclaim I found concerns the premisses of ·106. Both are quite specific and appear capable of correction without disturbing the rest of the chapter.

My recommendation does not certify the unseen ∗37 dependency graph, the final state of GitHub's checks, the merged tree or the page images. It is a review of the submitted work at the commits named above. I have merged, pushed, commented on and published nothing.
