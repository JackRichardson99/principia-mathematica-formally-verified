# Review for Jack — ∗30 and the CC-190 follow-up

**Overall judgement: ∗30 can stand as provisional work, subject to corrections to its historical classifications and supporting records.**

I found no reason to reject any of the 31 mathematical propositions. I would, however, lower **∗30·22 and ∗30·37 from EXACT to PARTIAL** on the present evidence. That gives my provisional assessment of **25 EXACT and 6 PARTIAL**.

I would also withdraw the assertion that ∗10·35 at ∗30·41 must be a misprint. There is a way of using the printed reference.

The corrections to CC-190 have substantially succeeded. In particular, the dependency calculations agree under the newly distinguished readings, and the two edge deletions that escaped the previous regression test are now detected.

This is my review. The coordinator authorized the provisional start under Jack's delegation of 29 December 2026. I do not attribute that decision to Jack personally, and I am not exercising Jack's authority.

## Evidence and scope

I use the following abbreviations for the commits examined.

| Reference | PR | Commit |
|---|---:|---|
| S30 | 229 | `fc10eb3a94ca1c1fe3179c0309ef59702f7fac89` |
| G | 220 | `1e34e7fb6e6b2313f357fc0e38580018251aadb6` |
| F | 222 | `5c5f77dace985ff67a0b1f42b593984c6a8712f2` |
| A | 223 | `5a57990390dc6cd92a85d88170b1300958117874` |
| R25 | 224 | `ee3bb33cdbb2ac2485d9f9bad0d61bea8fd1ee60` |
| P | 227 | `52f7a181865298d632b5c3812867d7b2155c18fd` |

I read the [Project Gutenberg MathJax transcription of *Principia Mathematica*, Volume I](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm), including pp. 245–250 and selected earlier propositions needed to interpret the demonstrations.

This gave me an independent comparison with the transcribed mathematical text. **I did not see the page images.** The findings about the Michigan copy, the differences between its print and the transcription, and the absence of relevant corrections in the 1912 errata remain evidence supplied by the project.

Throughout this review, verification of a Lean theorem means examination of its source and its stated hypotheses and proof, unless I expressly say otherwise. I did not run Lean.

---

# Part 1. ∗30

## 1. The six conditions

| Condition | Verdict | Reasons |
|---|---|---|
| 1. Correct the dependency problems and check the graph against the audits | **Met for the present calculation** | The earlier substituted-class and transcription errors have been repaired. The 57 source differences are explained by separate readings. I reproduced the calculations, including ∗30. There are remaining weaknesses in the prospective checks discussed in Part 2. |
| 2. Maintain four separate records | **Met** | The statement, local-route, inherited-route and derivability registers are separate. The repeated fields in the combined register agree with them. |
| 3. Begin from ∗30's own printed demonstrations | **Met** | All 31 propositions have an identifiable printed demonstration or reference. No blanket analogy of ∗22–∗25 has been used. Two applications of an earlier proposition need reclassification. |
| 4. Keep p. 221 to its four named propositions | **Met** | The ∗30 register invokes no T4 omission. The uses of ∗21·43 are cited. |
| 5. Register later notices prospectively | **Met for ∗30** | The notices of pp. 257 and 272 are recorded and disabled. Their eventual application still requires more precise checks, particularly for equality-proof endings. |
| 6. Carry unresolved questions and assumptions forward | **Partly met** | The principal mathematical and historical qualifications are preserved. The individual inherited-source records still do not identify the unaudited dependencies in the form prescribed by §7 of the standard. |

**Verified from** S30, `handover/star30/ROUTES.md`, `SPECIFICATION.md` and the registers discussed below. G, `Research/Dependencies/graph/{build_graph.py,inherited.py,INHERITED-FIGURES.md}`. F, `handover/fidelity-standard/STANDARD.md` and `handover/omissions/{NOTICES.csv,CONVENTIONS.md}`. The six conditions themselves are in my first review §D and second review §5.

I accept that the coordinator's delegated decision supplied the authority to start. Nothing in this finding authorizes work beyond ∗30.

## 2. Statements and definitions

**Verdict: the two definitions and 31 propositions agree with the recorded mathematical readings, subject to the qualifications about repeated descriptions below.**

I compared the statement register, the Lean statements and the Gutenberg transcription. I found the same inventory of five printed demonstrations and 26 propositions with references alone.

### Definitions and scope

| Item | Assessment |
|---|---|
| ∗30·01 | `Dsc` and `EDs` correctly implement the contextual definition. In particular, existence has its own expansion. |
| ∗30·02 | `Dsc2`, `EDs2`, `dPQ` and `xPQ` implement the stipulated order of elimination. The defining expansion in `star30_02` agrees with that reading. |
| ∗30·12–·15 | The difference between a description having scope over a connective and its having scope over a constituent is preserved. |
| ∗30·16–·17 | The different orders of elimination are represented, with the argument positions of the underlying function maintained. The two descriptions can have different result types. |
| ∗30·21, ·31, ·33 | Existence and uniqueness, the direction of identity in uniqueness, and the chain of equivalences are represented correctly. The reading of the chain as a conjunction of adjacent equivalences is recorded. |
| ∗30·341–·42 | Equality of descriptions and equality of relations are kept distinct. The universal quantification in ·41 and ·42 has the appropriate scope. |
| ∗30·5–·52 | The intermediate argument of P has the result type of Q. The order of the existential variables and the occurrences of the two identities in ·501, ·51 and ·52 agree with the records. |

The implementation does not introduce a total term-forming operation for descriptive functions. This is particularly important for ∗30·2 and ·22.

The bound-variable bookkeeping also appears sound. I checked the roles of `yat`, `xat`, `cv`, `open_Rcv`, `Dsc12`, `cEq`, `bEq` and `fn51`, including the reindexing needed when the order of the descriptions changes.

### Qualifications

1. **Repeated descriptions.** The interpretation of equality with two occurrences of the same description is mathematically defensible. The problem is whether the cited proof of ∗14·28 establishes that particular expansion. It affects route fidelity.
2. **The transcription.** It contains the reported variations involving E! and ∃!, the anomalous expression on p. 247, and the stray punctuation in ∗30·341. I cannot independently confirm what the corresponding photographic page says.
3. **Types.** The results are statements of the project's experimental reconstruction with its predicative argument types and admissible formulas. Agreement with the printed record does not settle that reconstruction's historical adequacy in general.

**Verified from** S30, `Research/M3/Star30.lean`, especially lines 87–144, 152–460 and 475–703, and `handover/star30/{STATEMENT-FIDELITY.csv,SPECIFICATION.md}`. The relevant textual comparison is with [PM I, pp. 245–250](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

## 3. The 31 routes individually

I apply version 2.3 of the standard, including the earlier definitions of the classes incorporated by reference.

In the following table, T1 includes the propositional operations of ∗1–∗5 and detachment. T2 includes direct definitional expansion. I identify the additional mathematical and quantifier steps separately.

The table distinguishes an application of a cited theorem from the internal proof of that theorem. A weak proof behind a cited result ordinarily belongs to inherited fidelity.

| ∗30 | Printed route and steps in Lean | My local class |
|---|---|---|
| ·1 | ∗4·2 with ∗30·01. Reflexivity after expansion. T1, T2. | EXACT |
| ·11 | ∗30·1 and ∗14·1. The latter expands to the existential expression. T1, T2. | EXACT |
| ·12 | ∗14·31 at xRy. T2. | EXACT |
| ·13 | ∗14·32 at xRy. Takes the required implication from the stronger equivalence. T1, T2. | EXACT |
| ·14 | ∗14·33 at xRy. T2. | EXACT |
| ·141 | ∗14·331 at xRy. T2. | EXACT |
| ·142 | ∗14·332 at xRy. T2. | EXACT |
| ·15 | ∗14·34 at xRy. T2. | EXACT |
| ·16 | ∗14·113 with the equivalence reversed and the arguments reindexed. T1, T2. | EXACT |
| ·17 | ∗14·112 at the two descriptions. T2. | EXACT |
| ·18 | ∗14·18 with the hypotheses combined. T1, T2. | EXACT |
| ·19 | ∗14·15 at the indicated function. T2. | EXACT |
| ·2 | ∗4·2, ∗14·11 and the definition ∗30·01. Correctly uses the existence expansion. T1, T2. | EXACT |
| ·21 | ∗14·203 and ∗30·01. T2. | EXACT |
| **·22** | ∗14·28 and ∗30·01. `two_28` supplies a different expansion of repeated description identity, using an additional existential introduction. See §4 below. | **PARTIAL** |
| ·3 | ∗14·202. Selects and orders the required equivalence. T1, T2. | EXACT |
| ·31 | ∗14·122 combined with ∗30·3. T1, T2. | EXACT |
| ·32 | ∗14·22 at xRy. T2. | EXACT |
| ·33 | ∗14·26. Propositional rearrangement of the chain. T1, T2. | EXACT |
| ·34 | ∗14·271 at the two relations. T2. | EXACT |
| ·341 | Line (1) uses ∗14·21. Line (2) uses ∗14·27 and Comm. The two implications yield the stated equivalence under the hypothesis. T1, T2. | EXACT |
| ·35 | ∗30·34 and ∗21·43. Uncited ∗11·1 followed by ∗10·11·21, specializing at y and generalizing over x. T3-03 and T3-02. | EXACT |
| ·36 | ∗14·27, Imp and ∗21·43. The same specialization and generalization as ·35. T3-03 and T3-02. | EXACT |
| **·37** | Line (1) again uses `two_28`. Line (2) instantiates ∗13·12 at equality with the description as a function of the second argument. Ass finishes the proof. The difficulty is line (1). | **PARTIAL** |
| ·4 | ∗14·241, followed by universal instantiation at the printed letter a and propositional reversal. T3-03 and T1. | EXACT |
| ·41 | The first direction uses ∗14·21 and ∗10·11·27. The equality comparison additionally needs ∗14·131 on this proof, then ∗14·21 at S, ∗30·4 and ∗21·43. The reverse implication uses ∗30·36 with quantifier reasoning. The printed ∗14·13 and ∗10·35 are not executed as cited. | PARTIAL |
| ·42 | Propositional consequence of ∗30·41. T1. | EXACT |
| ·5 | ∗30·2, ∗10·1, ∗13·15 and ∗14·21 in order. Two existential implication lifts and one existential elimination. T3-08 twice, T3-04 once. | EXACT |
| ·501 | ∗14·1·122, then a substantive change of description scope, then ∗14·205 and ∗14·122·202. The change uses ∗14·242 in the added proof. Existential equivalence lifts are T3-09. | PARTIAL |
| ·51 | ∗30·501 and ∗13·195. Additional ∗10·35 and ∗13·16, with propositional permutations and existential equivalence lifts. | PARTIAL |
| ·52 | ∗14·204 and ∗30·51. Additional ∗14·13 to reverse the description identity, with T3-09. | PARTIAL |

**Verified from** S30, `Research/M3/Star30.lean`, the `p30_*` declarations and their helpers, and `handover/star30/{CONCORDANCE.csv,LOCAL-FIDELITY.csv,TACIT-STEPS.csv}`. F, `handover/fidelity-standard/{STANDARD.md,T3-RULES.csv,ROUTE-CLASSES.csv}`. Also `af09d9c0`, `handover/cc-126/CLASSIFICATION.md` §§1–4, and the inherited ∗14 Lean files present at S30.

### The tacit-step register

I counted **14 rows in eight routes**, representing 16 named T3 transformations because the two rows for ·35 and ·36 each contain two transformations.

| Rule | Occurrences named | Assessment |
|---|---:|---|
| T3-02 | 3 | Generalization under a fixed hypothesis is appropriate. |
| T3-03 | 6 | The required instances are available at the relevant types. |
| T3-04 | 1 | The existential elimination at ·5 has the right independence condition. |
| T3-08 | 2 | The two implication lifts at ·5 are appropriate. |
| T3-09 | 4 | Equivalence lifting is appropriate in principle. The records need more detail. |

I found no exchange of quantifiers being justified by these entries, and no unauthorized T4 or T5 application.

I would make the following corrections to the register.

- **·41.** The implementation of line (3) uses `genC` under the combined hypothesis. The row records the instantiation but does not adequately distinguish that implementation from the reconstruction using ∗10·33.
- **·501 and ·51.** Entries such as “an equivalence at b” do not give the printed expressions before and after the transformation, as §4 requires. Enter the formulas.
- **·51.** The proof contains both the inner existential lift of the propositional permutation and the outer lift. There is also the existential lift of identity reversal inside `cite195'`. The single generic row does not adequately account for those operations.
- **·22 and ·37.** The extra operation in `two_28` is absent. It must be assessed and recorded even if the project ultimately finds independent historical grounds for the double elimination.

I would distinguish these from the work of establishing the substitution premisses. For example, `fnEq_subs`, `xPQ_subs` and `fn51_subs` have their own derivations. Their internal uses of symmetry, instantiation, existential introduction and elimination need not each become a new PM citation at the point where a satisfactorily identified theorem is invoked.

There is a further bookkeeping issue under §5. The combined table leaves `discharged_by_definition` empty throughout. In particular, the treatment of ∗14·1 and ∗14·11 at ·11, ·2 and ·501 should be reconciled with the existing `DISCHARGED.csv`. Where definitional identity is doing the work, identify its Lean check.

**Sources** are S30, `Star30.lean` lines 230–240, 290–297, 415–452, 514–539 and 596–703, `Research/M3/Star14Printed.lean` lines 35–49, and F, `STANDARD.md` §§4–5 and `DISCHARGED.csv`.

## 4. The disputed local classes

### 4.1. ∗30·22 and ∗30·37 — lower both

This is my most important finding about ∗30.

The registered ∗14·28 proof, `route_28`, takes the repeated description **once**. Its right-hand side has one scope and identity between two occurrences of the same bound variable.

Put \(I(b)\) for the condition that b uniquely satisfies the describing predicate.

The earlier proof has the form

\[
(\exists b)I(b)
\quad\equiv\quad
(\exists b)(I(b)\land b=b).
\]

That agrees with the intermediate expression in the [transcribed demonstration of ∗14·28, p. 193](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

The ∗30 implementation instead establishes the form

\[
(\exists b)I(b)
\quad\equiv\quad
(\exists b)\bigl(I(b)\land
(\exists c)(I(c)\land b=c)\bigr).
\]

The second formula is appropriate for the independently eliminated descriptions chosen by `DD`. It is a theorem, but the two displayed right-hand sides are different formulas.

`two_28` supplies the second witness by `QTrace.exI`. This is the existential-introduction operation corresponding to ∗10·24. The existing ∗14·28 proof does not have that step.

There are two distinct questions here.

- Is the added inference mathematically legitimate? **Yes.**
- Has it been shown to constitute the use of precisely the cited ∗14·28 under the current standard? **No.**

T3-05 permits certain introductions of an existential quantifier using a letter already given. That is relevant to the added proof. It does not on its own establish permission to replace a single elimination of a repeated description with two eliminations. The prohibition on a substantive change of description scope remains applicable.

The difficulty is especially visible at ·37, where the second printed line requires the function of w to yield the independently scoped equality at \(w=y\).

I would preserve the mathematical proof and record the historical gap. To restore EXACT, I would require a justification of the correspondence between the two readings that meets the standard, or a revised formalization following the single-elimination reading throughout.

**Verified from** S30, `Research/M3/Star30.lean` lines 230–240 and 366–379, `Research/M3/Star14Routes.lean` lines 115–125, `Research/M3/Star14.lean` definition `dd`, `handover/star30/SPECIFICATION.md` §3. F, `ROUTE-CLASSES.csv` at ∗14·28 and `STANDARD.md` §§4.1 and 4.3.

### 4.2. ∗30·41 — retain PARTIAL

#### The first disputed reference, ∗14·13

∗14·13 reverses an identity between an ordinary argument and a description. ∗14·131 reverses an identity between two descriptions.

The latter is what `p30_41` actually invokes. The converse use of ∗14·142 needs the reversed descriptive equality. The application of ∗30·4 at S also requires the existence of Sʻy, obtained in Lean by a second use of ∗14·21 after reversal.

I agree that ∗14·131 is a plausible intended reference. The project should retain the printed ∗14·13 and mark the proposed correction as an editorial conjecture. It is not an established authorial correction.

There is also a difference of execution. The proof combines the pointwise steps in `s_41` and generalizes the resulting equivalence. The first universally quantified intermediate identity equivalence in PM is not separately exhibited in Lean.

#### The second disputed reference, ∗10·35

**I would not record this as an established misprint, or say that ∗10·33 is necessary.**

The direct reconstruction with ∗10·33 is natural. It carries a conjunction with a fixed proposition through a universal quantifier.

But ∗10·35, which concerns an existential quantifier, can do useful work here by duality.

Let

\[
E(y)=E!Rʻy,\qquad K=(R=S),\qquad D(y)=(Rʻy=Sʻy).
\]

The cited ∗30·36 gives

\[
E(y)\land K\ \supset\ D(y).
\]

By propositional reasoning,

\[
E(y)\ \supset\ \neg(K\land\neg D(y)).
\]

Generalization and ∗10·27 give

\[
(\forall y)E(y)\ \supset\
(\forall y)\neg(K\land\neg D(y)).
\]

Using existential duality, the consequent is equivalent to

\[
\neg(\exists y)(K\land\neg D(y)).
\]

Now the printed **∗10·35** gives the equivalence of the existential expression with

\[
K\land(\exists y)\neg D(y).
\]

Consequently,

\[
(\forall y)E(y)\land K\ \supset\ (\forall y)D(y).
\]

The usual handling of double negation under the universal can be supplied by the cited universal implication rule and propositional reasoning. The project's treatment of ∗10·01 provides a documented basis for the duality.

This is a reconstruction I worked out during the review. I did not formalize it. It establishes that the printed ∗10·35 has a credible use. It does not establish which calculation PM had in mind.

The existing Lean proof chooses a third execution through specialization and `genC`. Accordingly, the current record overstates what that proof establishes about the erroneousness of the reference.

**Recommendation:** retain PARTIAL, distinguish the three calculations, and remove the automatic inference that adopting two editorial changes would suffice to establish RECONSTRUCTED.

**Verified from** S30, `Star30.lean` lines 410–455 and `handover/star30/{CONCORDANCE.csv,LOCAL-FIDELITY.csv,ROUTES.md}` §3. F, `DEFINITIONS-BY-EQUIVALENCE.csv` at ∗10·01. Textual evidence from [PM I, ∗10·33, ∗10·35, ∗14·13, ∗14·131, ∗14·142 and p. 250](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 4.3. ∗30·501 — retain PARTIAL

**Yes, a change of scope inside a demonstration is substantive under the present standard.**

The first intermediate expression contains the description Qʻz in the assertion of membership and in the universally quantified uniqueness condition. The subsequent use of ∗14·205 needs the single larger scope.

The earlier description conventions and the discussion following ∗14·28 support taking this seriously. Even where existence makes a change of scope truth-preserving, its justification can require a mathematical proof.

`scope_501` supplies that proof using `xPQ_c`, which invokes ∗14·242. It also performs the requisite universal equivalence lifting and existential reasoning. This is appreciably more than expansion by definition.

I agree with the project's observation that giving Qʻz the larger scope from the outset transfers the problem to the preceding inference.

The `uncited` field should explicitly identify ∗14·242 in the added proof. At present it describes the scope change in words, which means the current graph importer produces no numbered dependency for it.

**Verified from** S30, `Star30.lean` lines 483–513 and 560–630, and `ROUTES.md` §3. F, `STANDARD.md` §4.1. Also [PM I, pp. 181–182, 193, 246–248 and 250](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

### 4.4. ∗30·51 — retain PARTIAL

The substituted ∗30·501 has the ordinary identity inside the existential quantifier over c. The implementation moves it outside that quantifier by ∗10·35.

The printed ∗13·195 has its identity in the opposite direction. `cite195'` explicitly uses ∗13·16 to obtain the required variant.

Both substantive operations are absent from the printed references. The present standard expressly excludes treating either as an unrestricted tacit step.

**Verified from** S30, `Star30.lean` lines 661–689, `Star14Printed.lean` lines 35–49, and `LOCAL-FIDELITY.csv`. F, `STANDARD.md` §§4.1 and 4.4.

### 4.5. ∗30·52 — retain PARTIAL

The ordinary variable stands on opposite sides of the identity in ∗14·204 and ∗30·51.

`p30_52` uses `route_13` to turn the identity under the existential quantifier. This is a substantive application of ∗14·13. The accompanying equivalence lift is T3-09, but it does not justify the identity reversal itself.

**Verified from** S30, `Star30.lean` lines 690–703 and `Star14Printed.lean` at `p14_204`, compared with [PM I, ∗14·204 and ∗30·52](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm).

---

## 5. Inherited classes and sources

**Verdict: the reported inherited classes and deciding sources are correct under all four readings, given the recorded citations.**

I independently traversed the citation registers. I also loaded the graph calculation at G with the audit tables from their respective commits and extended its input in memory with the ∗30 table.

The four readings were:

1. Printed citations.
2. Printed citations with announced omissions.
3. Substituted citations.
4. Substituted citations with announced omissions.

There were no differences for any of the 31 routes. None of their paths reaches a ∗23 or ∗25 substitution, or an applicable announced omission.

### Reproduced figures

| Local class as submitted | Inherited class | Number |
|---|---|---:|
| EXACT | PARTIAL | 15 |
| EXACT | RECONSTRUCTED | 1 |
| EXACT | EXACT | 10 |
| EXACT | none | 1 |
| PARTIAL | PARTIAL | 4 |
| **Total** | | **31** |

### Deciding sources for all routes

These results hold under each of the four readings.

| ∗30 routes | Inherited class | Deciding sources |
|---|---|---|
| ·1 | none | No earlier classed proposition |
| ·11, ·15, ·18, ·19, ·2, ·22, ·32, ·34, ·37, ·5 | EXACT | No weaker class among the classed predecessors |
| ·21 | RECONSTRUCTED | ∗14·203 |
| ·12, ·14, ·141, ·142, ·3, ·31, ·33, ·341, ·501 | PARTIAL | ∗14·202 |
| ·13 | PARTIAL | ∗14·202, ∗14·32 |
| ·16, ·17 | PARTIAL | ∗14·111 |
| ·35 | PARTIAL | ∗20·14, ∗21·13, ∗21·14 |
| ·36 | PARTIAL | ∗14·202, ∗20·14, ∗21·13, ∗21·14 |
| ·4 | PARTIAL | ∗14·202, ∗14·241 |
| ·41 | PARTIAL | ∗14·142, ∗14·202, ∗14·241, ∗20·14, ∗21·13, ∗21·14 |
| ·42 | PARTIAL | The preceding six and ∗30·41 |
| ·51 | PARTIAL | ∗14·202, ∗30·501 |
| ·52 | PARTIAL | ∗14·202, ∗30·501, ∗30·51 |

I also changed the local classes of ·22 and ·37 to PARTIAL in memory and repeated the inheritance calculation.

**No inherited class or deciding source changed.** Neither route is cited by a later numbered proposition of ∗30.

My revised headline would therefore be:

| | Submitted | My assessment |
|---|---:|---:|
| Local EXACT | 27 | **25** |
| Local PARTIAL | 4 | **6** |
| EXACT inheriting PARTIAL | 15 | **15** |
| EXACT inheriting EXACT | 10 | **8** |

The revised EXACT count consists of two comparisons on printed lines and 23 on references alone.

### Unaudited dependencies

A qualification remains. Section 7 of the standard asks for unclassed dependencies to be identified separately in `inherits`.

The ∗30 report gives a useful general warning about ∗1–∗13, but the individual rows do not supply that information. In my traversal **all 31 routes** eventually reach earlier unclassed numbers.

The directly cited examples include ∗4·2 at ·1 and ·2, ∗13·12 at ·37, the ∗10 citations at ·41, ∗10·1 and ∗13·15 at ·5, and ∗13·195 at ·51.

I recommend a separate machine-readable field or companion register for these dependencies. The deciding-source calculation should keep them separate from the classified predecessors.

**Verified from** S30, `INHERITED-FIDELITY.csv` and `ROUTE-CLASSES.csv`. G, `build_graph.py` functions `followed`, `apart`, `check_inherited` and `check_copies`. F, A and R25, their respective `ROUTE-CLASSES.csv` and T4 registers. F, `STANDARD.md` §7.

---

## 6. Derivability

**Verdict: the principal mathematical claims are supported by the source, with qualifications about contexts, the meaning of the calculus, and the difference between sufficient and necessary assumptions.**

I reproduced the six groups in `ROUTES.md` §5 from `DERIVABILITY.csv`.

| Sufficient assumptions | Number | ∗30 routes |
|---|---:|---|
| Calculus alone | 12 | ·1, ·11, ·15, ·16, ·17, ·18, ·2, ·22, ·32, ·34, ·4, ·5 |
| Strict comprehension | 6 | ·3, ·341, ·35, ·36, ·41, ·42 |
| Strict comprehension and substitution at the arbitrary function χ or ψ | 7 | ·12, ·13, ·14, ·141, ·142, ·19, ·33 |
| Strict comprehension when order(y) ≤ order(x) | 2 | ·21, ·31 |
| Strict comprehension when order(x) ≤ order(y) | 1 | ·37 |
| Strict comprehension when the two argument types of P have equal orders | 3 | ·501, ·51, ·52 |

### 6.1. Orders and substitution

`subs_x_strict` and `subs_y_strict` have the correct opposed inequalities. The estimates on the order of the binary predicate applied to the fixed argument explain the restriction.

`subs2_strict` obtains both directions from equality of orders.

For the last three propositions the equality concerns the two argument types of **P**. In the Lean notation it is `order b = order a`. The type of z, `c` in Lean, need not have that order.

The variable naming in the comments on `subs_x_strict` and `subs_y_strict` could be made clearer. The theorem types and the applications settle which argument is fixed.

### 6.2. What ∗12·1 supplies

The results using `subs2_red` are under the expressions version of reducibility with `1 ∈ ks`. They require a well-formed context, a rich supply of variables and the required predicative argument types.

The arbitrary-function cases also require the appropriate typing and bound-variable restrictions. `qtyped_predicative` supplies the connection between the typing judgment used here and the `RTyped` and `PBound` hypotheses of `expressions_subs`.

Thus I accept the claim that ∗12·1 supplies the outstanding substitution requirements **in that calculus**. It should not be generalized to every interpretation or every restricted version of reducibility.

### 6.3. The four routes using ∗21·43

The historical routes of ·35, ·36, ·41 and ·42 require `Cal` and `RdC` at R and S. The latter brings in binary reducibility at those letters.

The alternative proofs are convincing on inspection.

- `eq_mem` gets agreement on membership from equality.
- `mem_eq` obtains the converse given existence of R. A member of R provides a member of S under the pointwise equivalence.
- `f30_41` obtains the necessary existence from universal descriptive existence.
- `f30_42` follows propositionally.
- `cal_2_strict` supplies the requisite environment in the strict system.

The explanation about a relation having a predicative equivalent when it holds of something should explicitly refer to **membership in the project's relational interpretation**. The result uses `Read.mem`. It does not establish a general reducibility theorem for arbitrary binary formulas.

The alternative proof `f30_4` also supports the stated improvement over the printed route.

### 6.4. Limits of the result

I agree with the following claims.

- Eighteen propositions are available from strict comprehension without the additional order or arbitrary-function substitution hypotheses.
- No proposition of ∗30 has been shown to require unrestricted ∗12·11.
- The necessity of the six order restrictions remains open.
- The necessity of the arbitrary-function assumptions has not been established in general.

I would retain the qualifications printed in §7. In particular, the existence of a proof under stated hypotheses establishes sufficiency.

The two unnumbered propositions from p. 247 are correctly kept apart from the historical count. The source explicitly acknowledges that their proofs are the project's own.

**Verified from** S30, `Research/M3/Star30Premisses.lean` §§1–3, `Star30.lean` §§3–6, `handover/star30/{DERIVABILITY.csv,ROUTES.md,SPECIFICATION.md}`. Supporting definitions and results in `Research/M3/{BoundTypes.lean,HistoricalStar13.lean,Star24Kit.lean,Star24Premisses.lean}`, especially `qtyped_predicative`, `expressions_subs`, `Cal`, `cal_2_strict` and `Read.mem`.

---

## 7. Other findings about ∗30

In order of importance:

1. **The claimed 27 EXACT should be qualified and provisionally reduced to 25.** The repeated-description issue is substantive under the present standard.
2. **The diagnosis of ∗10·35 as a misprint is too strong.** Its printed use is defensible by existential duality.
3. **The tacit and uncited step records are incomplete.** In particular, record the additional reasoning of `two_28`, the actual generalization at ·41, ∗14·242 at ·501 and the separate existential transformations at ·51.
4. **The discharge records need attention.** The treatment of applications that reduce to definitional identity should agree with §5 of version 2.3.
5. **The statement that the combined table adds nothing needs qualification.** Some distinctions, including `cited_and_not_used`, are expressly present in the local table but lack a corresponding column in the combined table. The graph cannot recover every historical distinction from that combined table.
6. **The number of tacit steps is described imprecisely.** There are 14 rows and 16 named rule applications before accounting for the missing entries.
7. **The description of the two readings of ∗14·28 needs to be explicit in the handover.** The present explanation in `SPECIFICATION.md` recognizes the double elimination but does not explain its departure from the registered earlier proof.

These findings leave the mathematical statements intact.

### Mechanical checks

I independently established the following from the source and records at S30.

| Check | Result |
|---|---:|
| Definitions in statement register | 2 |
| Propositions in statement register | 31 |
| Printed demonstrations | 5 |
| Reference-only propositions | 26 |
| Theorems in `Star30.lean` | 98 |
| Theorems in `Star30Premisses.lean` | 25 |
| Total in `VERIFIED-DECLARATIONS.csv` | 123 |
| Mismatches between theorem names, recorded names and `#print axioms` requests | 0 |
| Incorrect hashes in `handover/star30/SHA256SUMS` | 0 |
| Missing handover names reported by `check_handover_names.py` | 0 |

The declaration register gives 20 with no axioms, 13 with `propext` and `Quot.sound`, and 90 also using `Classical.choice`. Those are independently reproduced **register counts**. I did not independently obtain the kernel's axiom output.

I also counted 3,298 declaration rows across the registers covered by `check_cc012.py` and found no `sorry`, `admit` or new axiom declaration in the two new Lean files.

The diff against R25 contains 19 changed or new paths. It adds the two Lean files, the ∗30 handover records, the accompanying project records and extensions to the existing checks. No existing Lean file was changed.

---

# Part 2. Follow-up on the second review

## 8. Findings 4.1–4.6

### Summary

| Finding | Verdict |
|---|---|
| 4.1. The 57 source-list differences | **Resolved** |
| 4.2. Scope of the substituted-inheritance check | **Resolved for the reported defect** |
| 4.3. Weak edge-completeness regression test | **Resolved** |
| 4.4. Status of the coordinator's decisions | **Resolved** |
| 4.5. Incorrect summary wording | **Partly resolved** |
| 4.6. Hard-coded historical PR 185 commit | **Resolved** |

### 8.1. Finding 4.1 — resolved

The new distinction between the five readings is sound.

| Reading | What is followed |
|---|---|
| `printed` | The printed citation, including the model where applicable |
| `with_omitted` | The printed route, including omissions of its model |
| `substituted` | The substituted route |
| `substituted_with_omitted` | The substituted route with its carried-over omissions |
| `combined` | The printed model together with the carried-over omissions, for impact analysis |

I independently reconstructed the relevant citation sets and calculated the weakest predecessors. I compared them with `inheritance-readings.csv` and the hand-maintained audit tables.

There were **zero discrepancies under matching definitions**.

| Reading | Routes inheriting PARTIAL, all local classes |
|---|---:|
| Printed | 281 |
| With omissions | 332 |
| Substituted | 277 |
| Substituted with omissions | 329 |
| Combined | 332 |

The combined reading still has additional PARTIAL sources at 22 routes of ∗23 and 35 routes of ∗25. In every one of those 57 cases the additional sources are ∗21·13 and ∗21·14.

The ordinary expanded and combined **classes** agree at all 434 routes.

I also reproduced **114 and 137 of 193** for the two inherited-PARTIAL figures on locally EXACT routes.

The earlier discrepancy is properly explained and preserved. I support keeping the combined calculation for impact analysis.

**Verified from** G, `Research/Dependencies/graph/{build_graph.py,inherited.py,inheritance-readings.csv,impact-routes.csv,INHERITED-FIGURES.md,README.md}`, and F, A and R25, the five sets of audit registers.

### 8.2. Finding 4.2 — resolved for the reported defect

I repeated the substituted-class tests against the new implementation, using the actual registers in memory.

| Test at ∗25·104 | Result |
|---|---|
| Unmodified five audit sets | Pass |
| Incorrect ordinary substituted class, EXACT | Detected |
| Incorrect ordinary substituted class, UNRESOLVED | Detected |
| Incorrect ordinary substituted source, ∗14·3 | Detected |
| Incorrect expanded substituted class, UNRESOLVED | Detected |
| Incorrect expanded substituted source, ∗14·3 | Detected |
| Incorrect expanded substituted source in the separate inherited table alone | Detected |

I also tested the corresponding erroneous classes and source lists in the ordinary printed and expanded readings. They were detected.

The 26 actual differences between ordinary and expanded substituted classes remain, comprising 24 in ∗23 and two in ∗25.

There is one new limitation worth recording. The calculation checks a field **if the field exists**. I removed the expanded substituted pair of columns from the ∗23 rows in memory. Both `check_inherited` and `check_copies` returned no differences.

The ∗23 audit has no separate inherited table to expose that omission. An explicit required-column check for audits that possess substitution readings would close this gap.

**Verified from** G, `build_graph.py` lines 659–732 and `Tests/test_dependency_graph.py`. A, `handover/cc-167/ROUTE-CLASSES.csv`. R25, `handover/star25/{ROUTE-CLASSES.csv,INHERITED-FIDELITY.csv}`.

### 8.3. Finding 4.3 — resolved

I repeated the two deletion experiments from the second review against the new `test_every_step_of_the_audits_has_its_edge`.

| Edge removed from the in-memory copy | Previous test | Current test |
|---|---|---|
| ∗25·21 → ∗11·32 through `lnA` | Passed incorrectly | **Failed correctly** |
| ∗25·103 → ∗21·43 through `cEq1` | Passed incorrectly | **Failed correctly** |

I also changed each affected edge's attribution to Lean-only. The test detected both alterations.

The independent count from the audits agrees with the committed edges.

| Kind | Occurrences |
|---|---:|
| T3, PM | 315 |
| T3, Lean-only | 42 |
| T4 | 148 |
| T4.1 | 305 |
| **Total** | **810** |

There are 784 distinct combinations of the counted fields. The difference between this and 810 demonstrates why multiplicity matters.

I ran the `Notices`, `Importing` and `Committed` test classes in memory against G. **All 24 tests passed.**

**Verified from** G, `Tests/test_dependency_graph.py`, `build_graph.py` functions `steps` and `steps_in`, `audit-steps.csv` and `edges.csv`.

### 8.4. Finding 4.4 — resolved

The standard, the audit and the package now distinguish adequately between:

- a decision by the coordinator under Jack's delegation,
- the reviewer's concurrence,
- adoption by Jack in Jack's own words.

The provisional status of §4.7 is explicit. The records for E1, the outstanding ∗20 classifications and the ∗23 decisions preserve their separate histories.

The same distinction is made in the new ∗30 handover.

**Verified from** F, `handover/fidelity-standard/{STANDARD.md §4.7,AUDIT.md §14}`. A, `handover/cc-167/ROUTES.md` §§10–12. P, `CC-190-REVIEW-PACKAGE.md` §§6–7. S30, `CLAUDE-HANDOVER.md` and `handover/star30/ROUTES.md`.

I take the actual delegation from Jack's words supplied in the present request.

### 8.5. Finding 4.5 — partly resolved

| Previous point | Verdict |
|---|---|
| Three ∗10·11 and three ∗11·11 generalizations | Resolved |
| Four repeated non-shared files between PRs 221 and 226 | Resolved |
| ∗22 audit's request for review of the PM tacit steps | Resolved |
| Graph README's omission of `star25/` | Resolved |
| Literature chronology and completeness | Partly resolved |

I verified the six relevant T3-01 rows at ·45, ·551 and ·59 in each of ∗22 and ∗23.

I counted 19 PM and 11 Lean-only rows in the ∗22 tacit register.

The revised inventory contains 138 changes, 114 distinct paths and 45 new files. The four non-shared paths appearing as changes in both PR inventories are correctly identified. They include `StrengthLimits.lean` and three CC-177 files.

The remaining literature issue is discussed below.

**Verified from** P, `CC-190-REVIEW-PACKAGE.md` §§3 and 6 and `CHANGED-FILES.csv`. A, `handover/cc-142-audit/{AUDIT.md,TACIT-STEPS.csv}` and `cc-167/TACIT-STEPS.csv`. G, graph `README.md`. Also commits `712434ce` and `c28a21d7` for the repeated files.

### 8.6. Finding 4.6 — resolved

`heads_at` now preserves the appropriate commit for the checkpoint.

| Checkpoint | PR 185 head returned |
|---|---|
| CC-170 | `5f04b2aa` |
| CC-190 | `932faa58` |

I evaluated the new mapping and compared the evidence-register commit prefixes at both checkpoints. There were no mismatches.

This preserves the earlier evidence and permits new evidence to refer to the corrected PR 185 head.

**Verified from** P, `scripts/round_inventory.py` lines 51–65 and 121–144, and `handover/{cc-170,cc-190}/EVIDENCE.csv`.

## 9. Remaining parts of F3

### F3.4. Completeness of the dependency tests

| Outstanding point | Verdict |
|---|---|
| Compare T3 targets and occurrences | **Resolved** |
| Compare T4 and T4.1 targets and occurrences | **Resolved** |
| Detect loss when a second step supplies the same target | **Resolved** |
| Restrict p. 221 by its actual place and target | **Resolved in substance** |
| Correctly model the pages and boundaries of all relevant notices | **Partly resolved** |

The new test of p. 221 is a major improvement. It checks both sides of the boundary, excludes the inappropriate relation analogues from ∗30, and distinguishes the analogy permissions in ∗23 and ∗25.

I compared the actual carried-over relation and class omissions with the corresponding model omissions. I found no missing model counterpart in the current data.

### The page-number mismatch

There is a definite error in the new notice-checking code.

`inherited.py` defines N19 with page **222** and does the same for the corresponding notice carried to ∗23.

The historical notice register gives **223**. The standard also identifies the operative notice as p. 223. The [Gutenberg transcription at ∗22·63](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm) places the explanation of the restricted references and the further ∗10 permissions after the p. 223 page boundary.

I tested the actual function.

| Call to `permits` | Result |
|---|---|
| `permits("22.64", "10.11", "p. 223")` | Rejected |
| `permits("22.64", "10.11", "p. 222")` | Accepted as N19 |

The existing data generally say 222–223, which conceals the error.

The check also uses substring membership for page numbers. I made it accept a purported authority containing pages 1221 and 1241 for the required 221 and 241.

I recommend correcting the N19 page, recognizing genuine page numbers and ranges, and adding regression tests for both cases.

There are two further prospective qualifications:

- The analogy permission should be tied to what the actual model omits. The current predicate will accept a suitable target and pages without establishing that correspondence.
- N24 is disabled, correctly. When enabled it will need to test that the occurrence is an appropriate equality-proof ending. A source number and target alone cannot establish this.

Its prospective class-side list should also be reconciled with the full counterpart of the universal generalization under a hypothesis, including ∗10·21 where applicable.

These issues do not change the present inherited figures.

**Verified from** G, `Research/Dependencies/graph/inherited.py` lines 8–39, `build_graph.py` lines 988–998 and `Tests/test_dependency_graph.py` class `Notices`. F, `handover/omissions/{NOTICES.csv,CONVENTIONS.md}` and `STANDARD.md` §§4.2 and 4.5. A and R25, the T4 registers of ∗22–∗25.

## 10. Remaining parts of F4

### 10.1. The ∗25 counterexample substitutions — resolved

The new register supplies all 27 cases for the 23 affected propositions.

I compared the substitutions with the relevant proposition statements and the successive conjuncts of `star25_not_free`. I found agreement, allowing for bound-letter renaming, grouping and the notation for the universal and null relations.

In particular, the two composite substitutions are now expressly identified.

- At the first case of ∗25·47, the result position receives \(P\cup w\).
- At ∗25·492, it receives \(V-w\).

The account now preserves the necessary restrictions on w and the relevant `Hist` family. These are counterexample instances for the affected propositions.

**Verified from** R25, `Research/M3/{Star25.lean,Star25Premisses.lean}`, `handover/star25/{COUNTEREXAMPLES.csv,ROUTES.md}` §5.

### 10.2. The finite-model claim — resolved

The package now expressly conditions the proposed application to separating models on the interpretation connecting the calculi and the `PValues` structure.

I checked the mathematical statement again. `contract_finite` assumes a finite enumeration of values, contraction on P, and membership of the value in `Built`. The two quantifier constructors have their family hypotheses.

The revised package distinguishes that result from the additional interpretation needed to obtain the model-theoretic conclusion.

The qualifications are present in §§2, 5 and 7.12 and in evidence V73.

**Verified from** P, `CC-190-REVIEW-PACKAGE.md` and `EVIDENCE.csv`. Commit `c28a21d7`, `Research/M3/FiniteValues.lean` and the previously examined `handover/cc-189/TRACE-COMPARISON.md`.

## 11. Remaining points in E

### 11.1. Literature inventory — partly resolved

The change from a purported cumulative inventory to a selection incorporating earlier registers by reference is appropriate.

The previously missing Bernays, Wahl, Urquhart, Palmgren, Dean and Walsh records are now accounted for. Myhill's consistency report is identified by title.

There remains a small but concrete discrepancy concerning Holmes's 2018 draft.

The new package lists it under works read. The earlier CC-120 record says that selected sections were read and the remainder searched. Unless there has been a subsequent complete reading, it belongs under the partial readings or should carry its original qualification.

The readings of Klement, Giaretta and Soames are now explicitly attributed to a single reader whose notes are absent from the repository. I accept that as a report of work undertaken. I cannot independently verify those readings.

**Verified from** P, `CC-190-REVIEW-PACKAGE.md` §7.14. Commit `932faa58`, `handover/cc-044/LITERATURE-REVIEW.md`, `cc-065/LITERATURE-REVIEW.md`, `cc-090/LITERATURE-COMPARISON.md` and `cc-120/LITERATURE-COMPARISON.md`.

### 11.2. Laan and Holmes — resolved as a correction to the record, partly resolved as independent historical verification

The principal improvements are satisfactory.

- The comparison identifies both the immediate successor order condition and hereditary predicativity.
- The statement about nullary types now distinguishes the range of admissible orders from the particular predicative order.
- The 2018 and 2025 Holmes drafts have separate titles, dates and page references.
- The distinction between top-level and hereditary predicativity is made explicit.
- No priority claim is made, and A28 remains experimental.

I verified the project side of the comparison. The mutually recursive `Predicative` and `PredicativeA` have the stated mathematical properties, including order 1 for a predicative nullary predicate.

The earlier Holmes 2011 comparison is supported by the repository's prior literature notes.

I did not independently read Laan's 1994 text or Holmes's December 2025 draft. The better bibliographical particulars make those comparisons checkable, but the primary-source assessment remains the package's evidence.

**Verified from** P, `CC-190-REVIEW-PACKAGE.md` §7.15. S30, `Research/M3/RamifiedTypes.lean` definitions `WF`, `maxOrder`, `Predicative`, `PredicativeA`. Commit `932faa58`, `handover/cc-065/LITERATURE-REVIEW.md` and `cc-120/LITERATURE-COMPARISON.md`.

### 11.3. Linsky — remains resolved

The package correctly preserves the earlier comparison and limits the separation result to the project's calculus. I have no further objection.

**Verified from** P, §7.15 and `932faa58`, `handover/cc-090/LITERATURE-COMPARISON.md` §3. I did not independently reopen Linsky's paper during this review.

## 12. New issues introduced or exposed by the corrections

Most serious first:

| Priority | Finding | Effect |
|---|---|---|
| 1 | N19 requires page 222 in the graph code, although the operative permission is on p. 223. | Incorrect acceptance and rejection of authority records. Current figures unaffected. |
| 2 | Missing substituted-inheritance columns can evade the new comparison on ∗23. | A future incomplete register can pass the check. |
| 3 | Notice checking uses substring matching, and analogy permission does not itself verify the omission in the model. | Weaker protection than the documentation suggests. |
| 4 | The prospective N24 test does not encode the equality-proof-ending restriction. | Must be settled before enabling the notice. |
| 5 | Holmes 2018 appears among completed readings despite the earlier partial-reading record. | Minor literature-status overstatement. |

These are defects in the checking or reporting arrangements. I found no new erroneous historical class among the 434 earlier routes resulting from the CC-190 corrections.

---

# Verification boundary

## What I verified personally

- The checked-out ∗30 commit and its changed paths against R25.
- The two new Lean sources and the relevant earlier declarations and definitions.
- The ∗30 statement, local, tacit, inherited, derivability and declaration records.
- The Gutenberg mathematical transcription of pp. 245–250, with selected earlier references and the notice at ∗22·63.
- Independent citation traversal under the four inherited readings and the combined reading.
- The effects of the proposed two ∗30 class changes in memory.
- The dependency regression tests and deliberate edge and inherited-field mutations described above.
- The corrected checkpoint mapping, the relevant inventory counts, the ∗25 counterexample substitutions and the revised decision records.
- The ∗30 handover hashes and the non-building handover-name check.

## What I take from the reports

- The photographic readings and the comparison with the 1912 errata.
- Successful Lean elaboration, the recorded kernel axiom results and the reported CI outcomes.
- The primary literature readings for which the underlying texts or notes were not supplied.
- The delegation and project decisions as communicated by Jack and recorded in the handovers.

## What I did not open or run

I did not open photographic copies of the relevant PM pages, the original Laan or Holmes 2025 texts, or the other external literature under discussion. I did not rerun Lean, Lake, the full graph extraction or regeneration, the full inventory workflow, or the full test suite. I ran the specified in-memory tests and the read-only checks identified above.

The interruption occurred after the principal source and register checks had been completed. The alternative argument using ∗10·35 remains an unformalized argument from this review. No additional verification of it was performed after the interruption.

I made no file changes and took no GitHub, merge, publication or Principia-platform action.

---

# Overall judgement

**Yes, ∗30 can stand as provisional work.**

I would require the following corrections before treating its historical audit as settled or using its local counts as an established result.

1. Reclassify ∗30·22 and ·37 as PARTIAL pending a satisfactory reconciliation with the single-elimination proof of ∗14·28.
2. Retain the four existing PARTIAL classifications. Rewrite the diagnosis of ∗30·41 to acknowledge the possible use of the printed ∗10·35.
3. Complete the tacit, uncited and definitional-discharge records, including the numbered dependency behind the scope change at ·501.
4. Correct the N19 page test and strengthen the required-field checks before relying on them for subsequent audits.
5. Preserve the separate mathematical, historical and inherited conclusions, with the unaudited earlier dependencies made explicit.

The revised provisional result is **two definitions, 31 propositions, 25 locally EXACT and six locally PARTIAL, with 15 of the 25 EXACT routes inheriting PARTIAL**.

The mathematical work is sufficiently substantial to retain. The outstanding issues principally concern what historical fidelity the proofs establish and what the automated checks guarantee. No merging or publication is authorized by this review.
