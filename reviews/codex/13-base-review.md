# Review for Jack — the base beneath CC-190 and ∗30–∗36

**My recommendation is to correct the record first, then merge the older base as explicitly provisional research, subject to the final integrated checks and the separate review of ∗37.** I found no reason in the mathematical statements I examined to discard the base or rebuild the later chapters on another foundation.

I did find three substantial problems with the proposed merge.

1. **The account of the Section A changes is wrong.** The existing statements are preserved, but 67 numbered proofs in `Solution.lean` have changed, including 30 whose sets of dependencies have changed. The figure of two applies to `Challenge.lean`.
2. **Several superseded mathematical claims still appear as current claims in Lean source.** These include the assertion that the old soundness provision is non-vacuous and a separation question that is answered further down the very file that calls it open.
3. **The merge plan leaves out a commit required to reproduce the graph and inventories.** PR 192 can stay outside the merge, but its role in reproducing the evidence has to be made explicit.

There are also corrections needed to the dependency register and README. I give them below.

This is a review for Jack. It does not exercise Jack's authority to approve or merge anything.

## Scope and evidence

I use the following abbreviated commits throughout.

| Reference | Commit |
|---|---|
| Main | `d372d5d1` |
| PR 243, older base and chapters | `25775e17` |
| PR 184 | `838ead7e` |
| PR 185 | `932faa58` |
| PR 226 | `c28a21d7` |
| PR 159 | `dac15c1c` |
| PR 180 | `55e32c43` |
| PR 208 | `63a14155` |
| PR 236 | `7e2968bc` |
| PR 227 | `0a24aeb8` |
| PR 244 | `37bf453e` |

I read the supplied `../merge-plan.md` and examined `../merge-plan-open-prs.csv` against the fetched Git references.

I independently reproduced the import counts at PR 243. The 48 chapter files reach 45 M2 files and 38 other M3 files. Taking the additional chapter files from the proposed integration heads gives 54 chapter files, the same 45 M2 files and 39 other M3 files. The additional M3 dependency is `FidelityStandard.lean`.

**I did not read all 30,772 lines of the 45 and 38 files.** This was principally a review of definitions, rules, theorem statements, hypotheses, selected proofs and dependencies. The coverage below distinguishes that from a complete source reading.

I did not run Lean, Lake, the comparator, the workflows, the external kernels, a graph rebuild or a merge rehearsal. I did run read-only Git comparisons and Python calculations in memory, including the register calculation described below. I did not consult page images, the public transcription, private research notes or GitHub's live checks.

---

# 1. The 45 M2 files

## 1.1 The soundness defect and its consequences

**Verdict — the diagnosis and principal repairs are sound as mathematical statements. The original results remain vacuous. I found no evidence that the later chapter results depend on them for their validity.**

The distinction between the three interpretations and the corresponding calculi is essential.

### The original interpretation

`Binding.lean`, `SectionB.lean`, `Soundness.lean`, `TraceSoundness.lean`, `StepsHoldDefect.lean`, `SoundnessDefect.lean`, all at `25775e17`.

The original `Val` interpretation has values of only certain types. In particular it has no value realizing `ind → ind`, even when there are individuals.

The syntactic rule for ∗9·05 nevertheless permits an existential binder of that type. Put a true elementary disjunct beside that existential. Moving the existential across the disjunction can turn truth into falsehood.

The decisive point is that `StepsHold` quantifies over **every** allowed step, including this one. Consequently,

\[
\mathrm{StepsHold}(G,\alpha)
\quad\Longleftrightarrow\quad
\forall\sigma,\ \neg\mathrm{Models}(G,\sigma).
\]

The corresponding result holds for `XStepsHold`.

The counterexample in `StepsHoldDefect.lean` establishes precisely the required generality. I agree with it.

The following nine declarations must remain marked as vacuous in their original versions.

| File | Declarations |
|---|---|
| `TraceSoundness.lean` | `sound_given_steps` |
| `Conservativity.lean` | `semantic_conservativity`, `derives_tautology` |
| `Obstruction921.lean` | `instance_not_derivable`, `contraction_instance_not_derivable` |
| `ExtendedScope.lean` | `xsound` |
| `Restricted921.lean` | `uu_instance_not_derivable`, `eu_instance_not_derivable` |
| `GeneralExtraction.lean` | `pm921_general_valid` |

I checked this against the source, `CORRECTION-NOTICES.md`, `SOUNDNESS-DEFECT-REPORT.md` and `SOUNDNESS-DEPENDENCY-AUDIT.csv`.

The plan's shorthand of PRs 131, 134 and 135 is incomplete. PRs 136–138 also contain affected declarations. PR 139 contains an affected interpretation of a result.

There is an attribution correction too. `SOUNDNESS-DEFECT-REPORT.md` says Claude found the defect on 22 December. The plan attributes finding it to Codex. The record supports Codex's subsequent review and decisions about the remedy.

### The supported calculi

`SupportedSoundness.lean`, `Generalized911Soundness.lean`, `NonvacuityCertificates.lean`, `RegressionGuards.lean`, at `25775e17`.

The supported calculi restrict the use of problematic transformations. Their soundness theorems require an inhabitant of the individual domain and a model of the context.

These are genuine conditions. The model examples over `Unit`, `Bool` and `Nat`, the positive applications and the negative controls provide good evidence that the repair is meaningful.

They do not establish the existence of an old-style model for every context. In particular, requiring names of every type would be incompatible with the old interpretation.

The explicit `badF` derivation is valuable. It establishes actual unsoundness of unrestricted `Trace` under that interpretation, independently of the logical defect in the old conditional soundness theorem.

### The typed interpretation

`TypedInterpretation.lean`, `TypedSemantics.lean`, `TypedModels.lean`, `TypedGaps.lean`, at `25775e17`.

The new interpretation gives genuine function spaces at arrow types. An inhabitant of the individual type supplies inhabitants at every type, and the typed model existence result applies to arbitrary contexts.

`tsound`, `txsound` and `tgsound` are consequently materially stronger than the old results. Their hypotheses do not reproduce the defect.

One qualification must be retained. Term-level quantification is still interpreted only at individual type. `typed_term_uninterpreted` supplies a well-typed counterexample at another type. Thus “complete typed interpretation” needs to be understood in the qualified sense given in the file.

The typed countermodels also recover non-derivability results for the specified ∗9·21 instances. They do not turn the earlier vacuous proofs into good proofs.

**Dependency conclusion.** My source searches found the defective declarations used in the old arguments, the diagnosis of the defect and regression material. I found no later substantive soundness, conservativity or separation argument in the requested material deriving its conclusion through those vacuous results. This was a source-level dependency check, not an independent extraction from elaborated Lean proof terms.

## 1.2 File-by-file review

All paths in this table are `Research/M2/<name>.lean` at **`25775e17`**.

“Part” means that I examined selected definitions, statements, proof passages or relevant declarations. It does not mean that I read the whole proof. “Sound” means I found no mathematical objection within that reading.

| File | Read | Verdict |
|---|---|---|
| AffineFree | Part | Sound on inspection. Sampled affine derivations produce `DerivesC` certificates. Did not check each generated term. |
| AffineSequent | Part | Sound. The rules preserve the intended resource restriction. `ASeq.sound` translates into `DerivesC`. |
| Binding | Part | Sound with the stated limitation. Syntax and binding operations have wider scope than the original semantic values. |
| Conservativity911 | Part | Sound with qualifications. The equivalence to existential contraction requires `Supply`. `plain_conservative` concerns `GTraceP`, not unrestricted `GTrace`. The header also counts five calculi while listing six. |
| ContractionClassification | Part | Sound on sampled statements. Positive classifications are actual derivability claims. |
| ContractionFree | Part | Sound. `DerivesC` omits Taut. The matrix arguments give counterinstances to uniform derivability. |
| ContractionLift | Part | Sound on sampled lifted proofs, including ∗2·38. |
| ContractionLift2 | Part | Sound on sampled statements, including ∗3·37. |
| ContractionMatrix6 | Part | Sound on inspection. The six-valued matrices are used to establish negative instances. |
| ContractionPackage | Part | Sound. I counted 120 `free` and 69 `needs` declarations and matched their formulas to all 189 numbered Section A entries, allowing the two explicit premises of ∗3·03. |
| ContractionSearch2 | Part | Sound on sampled statements. Search results are supplied as derivations. |
| ExistentialImport | Part | Sound. The precise condition on ∗9·05 correctly allows the other disjunct to be false even without a witness. |
| ExpandsSemantics | Part | Sound. Local witness hypotheses are substantive and appropriate. |
| ExtendedScope | Part | **Correct the presentation.** `xsound` is vacuous. The local extraction results and syntax remain useful. |
| General921X | Part | Sound. The example derivations are in the extended calculus `XTrace`. |
| GeneralExtraction | Part | **Correct the presentation.** `pm921_general` is a genuine syntactic result under `Supply`, readiness and `Good`. `pm921_general_valid` is vacuous. |
| Generalized911 | Part | Sound. Generalized ∗9·11 is introduced as a constructor with the stated freshness and typing requirements. It is an extension. |
| Generalized911Soundness | Part | Sound for `GTraceS`, inhabited domains and actual models. The unrestricted calculus remains a separate question under the old semantics. |
| GeneralizedContraction | Part | Sound as conditional. `con_general` expressly assumes the generalized ∗9·11 obligation. |
| GeneralizedPrimitives | Part | Sound within its restricted domain. The generalized elementary rules do not silently supply general contraction. |
| IntegratedSoundness | Part | Sound. Direct semantic proofs recover ∗9·21 and contraction. `SupplyAll` is a syntactic condition with no corresponding old-style model. |
| NonvacuityCertificates | Full | Sound. The certificates and controls are relevant and correctly distinguished. |
| Obstruction921 | Part | **Correct the presentation.** The countermodels stand. The original non-derivability results are vacuous. Later results overtake the claim that derivability of `mono` remains open. |
| QuantKit | Part | Sound. The abstract kit requires inclusion of `XTrace` and closure properties. These are explicit assumptions. |
| QuantReplace | Part | Sound on inspection. Pointwise replacement, binder conditions and the negative controls are appropriately limited. |
| RegressionGuards | Part | Sound. The guards test actual examples of satisfiability, unsupported steps and unsoundness. |
| SectionATransport | Part | Sound within its scope. Transport through the contraction-free basis does not establish unrestricted transport without further work. |
| SectionB | Part | Sound as a definition of the experimental calculi. `Fits911` requires the same body. The broad scope rules explain the semantic defect. |
| Separation911 | Part | **Correct the header.** It says the drinker candidate remains open, while `DR_extended` proves it in `XTrace` in this same file. |
| Soundness | Part | Sound. `sound` is for `Assert` with its model and hypothesis conditions. It is not a general `Trace` soundness theorem. |
| SoundnessDefect | Part | Sound. The global impossibility and absence-of-model characterization are correct. |
| Star10Advance | Part | Sound. The individual name and admissibility conditions in ∗10·25 matter. |
| Star10Full | Part | Sound on sampled main statements. `Supply`, use of the bound variable and the choice of `XTrace` or `GTrace` are material. |
| Star10Readiness | Part | Sound. Keep the correction concerning ∗10·5 and ∗12·1 present on this head. |
| Star12Boundary | Part | Sound. The negative result is for the specified compound shadow and context, alongside validity in the full typed semantics. |
| Star911 | Part | Sound. The equivalence between the specified ∗9·11 obligation and existential contraction has the appropriate supply and body conditions. |
| StepsHoldDefect | Full | Sound. This establishes the decisive defect without assuming model existence. |
| SuccessiveExtension | Part | Sound. The level-zero equivalence is genuine. The chosen measure of repetition remains a formal choice. |
| SupportedSoundness | Part | Sound. Restricting steps, proving soundness and exhibiting a rejected unsound derivation are distinct achievements. |
| TermSpec | Part | Sound. The obstruction is for a particular term and context. The positive substitution theorem belongs to the enlarged calculus and has explicit restrictions. |
| TraceSoundness | Part | **Correct the header.** Lines 11–17 misdescribe the global provision and expressly call it non-vacuous. Local theorems remain useful. |
| TypedGaps | Full | Sound. Supplies actual typed models for every context over an inhabited domain and a nontrivial negative example. |
| TypedInterpretation | Part | Sound. The counterexample to the old interpretation extends to every inhabited individual domain. |
| TypedModels | Part | Sound on the main statements. The typed countermodels and limitation on term interpretation are particularly important. |
| TypedSemantics | Part | Sound on inspection. The unrestricted trace soundness results use the new semantics and an inhabitant. |

**Coverage total — three files read in full, 42 in part, none wholly unread.**

There is a small but important logical distinction in the contraction package. A result of the form

\[
\neg\forall p\,q,\ \mathrm{DerivesC}(F(p,q))
\]

refutes the uniform schema. It does not say that every substitution instance requires contraction. The project should retain that distinction wherever it summarizes the classification.

---

# 2. The 38 other M3 files

**Verdict — suitable as provisional foundations, subject to preserving the distinctions between typing, axiom schemes, model classes and historical reconstruction.**

I read parts of all 38. I did not read any of these 38 in full. The following groups identify the material examined, all at `25775e17` except for the Matrix comparison.

| Files | Verdict and principal qualification |
|---|---|
| `RamifiedTypes`, `RamifiedCalculus`, `DerivationKit`, `BoundTypes` | The definitions distinguish well-formedness, order, hereditary predicativity and the restriction on bound types. The separation between `TopPred` and hereditary `Predicative` is important. `r_sound` requires semantic validity of the added axioms. |
| `Embedding`, `FirstOrder`, `Structures` | The embedding is fragmentary and has context and supply conditions. The two completeness arguments have different semantics. The first-order conservativity theorem concerns first-order conclusions. The applicative-structure theorem keeps the axioms fixed and requires closure under renaming. |
| `Reducibility`, `Symmetry`, `HigherArity`, `Lowering`, `Minimal`, `OrderRaising` | Comprehension and reducibility are separately parameterized. The separation statements I inspected have identifiable countermodel conditions. Rich contexts are not merely postulated throughout the work. `GR_ok` supplies a well-formed rich context. |
| `MatrixPredicativity`, `RestrictedVariables`, `Historical`, `HistoricalRoutes`, `HistoricalStar13` | The competing reconstructions are formally distinct. In particular, letter reducibility, expression reducibility, permitted arities, matrix restrictions and order restrictions must all remain visible in summaries. |
| `Frames`, `Hierarchy`, `PartitionModels`, `Intensional`, `Ternary`, `TwoArguments` | The separation and consistency statements refer to their specified model classes and schemes. The intensional example is particularly useful in preventing an unwarranted inference to extensionality. |
| `Star13`, `Star13Complete`, `Star13Models`, `Star13Strength`, `Star13Sufficiency` | The distinction between predicative specialization, substitution, symmetry and full reducibility is real. The intermediate-strength results do not equate indiscernibility with external equality. |
| `Descriptions`, `DescriptionMeta`, `Classes`, `ClassPremisses`, `ClassTheorems`, `Membership` | The elimination definitions and scope management look coherent. `DThm` and `CThm` are derivability of eliminations. `RedAt`, `Mem`, `Leib` and related premisses are substantive derivability hypotheses wherever they occur. |
| `PrintedLines`, `ScopeKit`, `TypicalAmbiguity` | The proof helpers and schematic operations are conditional on their named typing, grounding and instantiation requirements. I found no general unrestricted substitution principle smuggled in here. |

## 2.1 What the principal results actually establish

Three qualifications should accompany any merged summary.

**First**, `RTrace.ax` permits an arbitrary specified axiom scheme. Neither `RamifiedCalculus.r_sound` nor `Structures.s_sound` proves the validity of arbitrary added axioms. Both take their validity as a hypothesis.

**Second**, `Structures.complete` is an appreciable result. I inspected the proof around the term structure, Henkin construction and use of the renaming-closure hypothesis. Its `Closed` condition is substantive. The theorem does not assume the semantic conclusion it is supposed to prove.

Similarly, `FirstOrder.fo_conservative` is meaningful under its well-formedness and individual-supply conditions. It is consistent with the subsequent examples of non-conservativity outside that fragment.

**Third**, the class and description layers do not themselves establish that every representation required in a later derivation exists. For example, `Membership.star20_81` explicitly takes a `RedAt` hypothesis. The associated premiss files must stay with the chapter results. A summary that silently removes those hypotheses would overstate the mathematics.

I found no direct reliance on the vacuous M2 results in the M3 material examined.

## 2.2 Which `MatrixPredicativity.lean` to keep

**Keep the common version from PRs 184, 185 and 208.**

I compared the actual Git blobs.

| Commit | Blob prefix |
|---|---|
| PR 243 `25775e17` | `20b09e10` |
| PR 184 `838ead7e` | `671e4e56` |
| PR 185 `932faa58` | `671e4e56` |
| PR 208 `63a14155` | `671e4e56` |

The difference is confined to the three passages making the all-arity qualification explicit.

That qualification is correct. `strict_with_reducibility` uses `RedN`, and the theorem additionally requires `WFC G` and a supply of names at every well-formed type. The theorem cannot be summarized as an equivalence obtained merely from unary and binary reducibility.

The proofs are unchanged.

---

# 3. Section A

## 3.1 Comparison against main

**Verdict — the plan is correct about preservation of existing statements and incorrect about the number of changed proofs.**

I compared `Solution.lean` and `Challenge.lean` at `d372d5d1` and `25775e17`, removing comments and comparing declaration tokens independently of layout.

| Check | Result |
|---|---:|
| Existing named statements changed in `Challenge.lean` | 0 |
| Existing named statements changed in `Solution.lean` | 0 |
| Changed proof bodies in `Challenge.lean` | 2 |
| Changed numbered proof bodies in `Solution.lean` | **67** |
| Numbered Solution proofs with changed dependency sets | **30** |
| Additional named Solution declarations | 8 |
| Numbered theorem entries in each Solution | 189 |

I independently calculated the dependency comparison using `scripts/lean_refs.py` from `25775e17` on both versions. This is a source-reference calculation using the project's conventions.

The 30 entries are:

| Section | Entries with changed dependency sets |
|---|---|
| ∗2 | ·38 |
| ∗3 | ·24, ·3, ·44, ·45, ·47 |
| ∗4 | ·2, ·32, ·38, ·39, ·72, ·78, ·79 |
| ∗5 | ·15, ·16, ·17, ·18, ·23, ·31, ·33, ·36, ·42, ·44, ·54, ·6, ·62, ·63, ·7, ·71, ·75 |

For example, ∗3·24 previously used ∗2·12 and now uses ∗3·14. The new proof of ∗3·3 includes two identity steps absent from main. The new proof of ∗4·32 has a substantially different dependency set.

The other changed proof bodies include expanded arguments, names for intermediate lines and changes in proof presentation. I would not infer 67 historically different routes from the token count.

The eight additional named declarations comprise the two helpers `middleFactors` and `exportEquiv` and six comparison results. There are also additional examples and axiom-report lines.

The plan should report these figures and distinguish changed proof text from changed dependencies.

## 3.2 The proofs

**∗2·38 — sound on inspection.** The new route applies Sum, permutes the consequent by syllogism, and adjusts the antecedent using the other form of syllogism. This gives the required implication with the disjunctions in the right order. Both comparator modules use the new route.

**∗4·2 — sound on inspection.** The two instances of identity supply the two premises to ∗3·2. The resulting product is definitionally the equivalence of the proposition with itself.

I also examined changed routes including ∗3·24, ∗3·3, ∗3·37, ∗3·45 and examples in ∗5. I found no defect in the sampled reasoning. In particular, the explicit identity steps of ∗3·3 do preserve the formula.

`Research/SectionA/Alternatives.lean` at `25775e17` preserves the alternatives for ∗2·38, ∗4·2 and ∗3·3 and checks their statement types against the selected versions.

**I did not independently read the proofs of all 67 changed declarations.** I have not independently adjudicated their fidelity against PM. The claim that every existing numbered statement is preserved has considerably stronger support from this review than a claim that every new historical route is right.

## 3.3 The checks and trusted basis

I checked the Git blobs of the following files against main across the proposed integration heads through ∗36.

- `Calculus.lean`
- `comparator.json`
- `lakefile.toml`
- `lake-manifest.json`
- `lean-toolchain`

They agree with main.

I reproduced the SHA-256 of `Calculus.lean` used by the added check. I also checked the ledger count and the correspondence between the comparator targets and the 189 ledger theorems plus two controls.

`verify.sh` gains 201 lines and loses none. Its additions are sensible, including:

- The frozen basis hash.
- Coverage of the numbered targets and classification of support and comparison declarations.
- The six definition equations in both comparator modules.
- The positive and negative grouping controls.
- Rejection of altered definitions and the paired type-mismatch tests.

The additional Lean checks I sampled in `Tests/Lean/`, together with `Tests/test_section_a_alternatives.py`, are useful regression controls.

The source scanners have the usual limits of checks based on declaration formatting and reference names. The external comparison and actual Lean checks must remain in force.

**Verdict — retain the new proofs and checks provisionally. Correct the merge description.** I did not execute any of these checks or verify every auxiliary test.

---

# 4. The other 65 M2 files

**Verdict — they can enter main as explicitly identified experimental work, after the misleading current claims below are dealt with.**

I surveyed the headers and declaration lists of the 42 additional M2 files at `25775e17` and the 23 added at `c28a21d7`. I examined selected principal statements, particularly those concerning soundness, substitution, conservativity, completeness and separation.

I did not read these 65 files in full or individually adjudicate their proofs.

The plan is right that the chapter import closure from ∗14 onward does not depend on these 65. Some other experimental M3 files do depend on some of them. They should consequently be retained as a coherent experimental collection.

## 4.1 Claims requiring correction or qualification

| File | Finding |
|---|---|
| `Conservativity.lean`, `25775e17` | The header still describes a semantic no-new-consequences result. The proof using `StepsHold ctxA Unit` is vacuous. Preserve the syntactic embedding and identify the superseded argument. |
| `Restricted921.lean`, `25775e17` | Both old conditional non-derivability results have impossible hypotheses. The countermodels remain valuable. |
| `Recover137.lean`, `25775e17` | The recovery is genuine for `SupS.TraceS`. Preserve that qualification. It is not by itself recovery for unrestricted `Trace`. |
| `Bridge.lean`, `25775e17` | The introductory summary needs the inhabited-domain condition appearing in `trace_evalF`, `xtrace_evalF` and `gtrace_evalF`. The individual-binder restriction must also stay explicit. |
| `Star9Quantified.lean`, `25775e17` | The statement that quantified matrices are out of reach in `Trace` is too broad. `plain_obstruction` establishes a failure of elementarity, and hence of direct application of the elementary rule. It does not establish non-derivability. |
| `TraceQuantified.lean`, `c28a21d7` | Supplies the later positive evidence against that broad reading. In particular, `mono_traced` establishes the original `Obs.mono` conclusion in `Trace`. |
| `RestrictedExtension.lean` and its accompanying comparison, `25775e17` | The embedding into the extended calculus is useful. The old inference to semantic soundness through `xsound` cannot stand as current evidence. |

The last point concerning `TraceQuantified` also affects the header of `Obstruction921.lean` in question 1. Failure of the particular prenex strategy did not settle derivability. The later proof finds another route.

## 4.2 The PR 226 experiments

`HistConservative.lean`, `HistXExact.lean`, `PracticeExact.lean`, `PracticeLeast.lean`, `PrefixComplete.lean`, `CalculiCompare.lean`, `PracticeInTrace.lean`, `LetterMeasure.lean` and associated files at `c28a21d7`.

The propositions I inspected are generally more carefully delimited than some of their short titles suggest.

- `Valid` here has its own interpretation, including inhabited ranges. It should not be conflated with the defective original interpretation.
- Prefix completeness has admissibility, supply and prefix conditions.
- The comparison of `Prac` and `Trace` uses admissibility and supply. `PracticeInTrace.lean` states these limitations particularly clearly.
- `none_least` concerns the specified family of allowable extensions.
- `Own` remains a formal choice about the repetition process. Its mathematical results do not settle the historical question of precisely which functions PM intended to permit.

I found no additional reason in the sampled results to exclude an entire experimental file.

The appropriate status is **experimental, with selected statements reviewed and proofs not independently reviewed**. A bare label of “unreviewed” would be defensible for the collection but would lose this useful distinction.

---

# 5. The merge plan

## 5.1 Ancestry and counts

**Verified.** I checked the supplied heads against the fetched references and calculated the ancestor sets.

| Calculation | Result |
|---|---:|
| Open PRs listed | 225 |
| Previously reviewed PRs identified in the table | 24 |
| Those heads and the PR heads beneath them | 212 |
| Older heads beneath the reviewed work | 188 |
| Additional heads in the integration plan | 5 |
| Total brought in by the plan | 217 |
| Heads left out | 8 |

The five additional heads are **159, 179, 180, 208 and 236**.

I also reproduced the four counts in §2 of the plan — 88, 8, 61 and 31.

The fact that these histories cannot simply be omitted while retaining their descendant commits is correct.

## 5.2 Order and conflicts

**The proposed order is reasonable, with conditions.**

I verified the following points.

- PR 236 is based on the specified main.
- PR 243 contains the older trunk but does not contain the latest PR 232, 224 or 229 heads.
- PR 232 at `c5aeec7a` contains the latest 223, 224 and 229.
- PR 184, 185 and 208 contain the desired `MatrixPredicativity.lean`.
- PR 180 contains the eight additional ledger corrections.
- PR 159 supplies the dependency register missing from PR 180.

The future ∗37 head may replace the first two chapter inputs only after its ancestry has been checked against **both actual heads**. The same applies to the final graph branch. A statement in the plan about what a future branch will contain is not evidence that it contains it.

I agree with real merge commits and preserving the named history.

I cannot certify the conflict resolution. I did not read `join.py`, inspect a resulting integrated tree, or execute the rehearsal. I accept the account of the successful rehearsals as Claude's report.

In particular, the aggregate workflow must preserve the separate checks from PRs 159 and 180. The individual workflow versions I inspected do not each contain both.

### A. The dependency register needs more than regeneration

This is a concrete issue in the proposed final merge.

Files:

- PR 159 `dac15c1c`, `scripts/dependency_register.py` and `ledger/corrections/DEPENDENCY-REGISTER.md`.
- PR 180 `55e32c43`, `ledger/ledger-m1.csv`, `ledger/corrections/CORRECTIONS.csv` and `CL-147-DEPENDENCY-INVESTIGATION.md`.

I ran the register calculation in memory. With the PR 159 inputs I reproduced its existing CSV exactly. With the selected PR 180 ledger and corrections I obtained:

| Result | PR 159 | Proposed merged inputs |
|---|---:|---:|
| Register rows | 40 | 40 |
| Rows marked corrected | 2 | 10 |
| Rows with current ledger-only references | 21 | 13 |
| Rows marked proposed | 9 | 1 |

The remaining proposed entry is **∗5·54**. The generator still recommends replacing ∗2·03 by ∗2·16 and says the step has not been checked in Lean.

That conflicts with the recorded investigation and Decision 4. Both readings have been studied, and the decision is provisionally to keep ∗2·03.

Correct the generator's treatment of ∗5·54 and its evidence, then regenerate. Preserve the original proposal in the history.

The register's accompanying prose also needs updating. Its historical note anticipates regeneration, but its headline counts and proposal descriptions will no longer describe the integrated register. The old branch figure of 22 differences and 18 other entries does not match even the present generated status breakdown.

### B. The README would lose a correction

PR 236 `7e2968bc`, `README.md`, versus the selected `ledger/ledger-m1.csv` at `55e32c43`.

I counted the dependency references.

| Ledger | References |
|---|---:|
| Main | 560 |
| PR 243 | 561 |
| PR 159 | 561 |
| PR 180 | 561 |

The extra reference comes from the ∗3·3 correction.

The PR 236 README says 560. The research branch README already has the corrected figure and explanation.

Use PR 236's current organization, but preserve **561 current references, 560 in the original PM-MATS filling**. Do not resolve this conflict by taking PR 236's text wholesale.

### C. PR 192 remains a reproducibility dependency

This is the most important issue with the exclusions.

At PR 244 `37bf453e`, `Research/Dependencies/graph/sources.json` names:

`ad5fc30f52b0f3c40cc0beac605fefbc499ed37e`

That is PR 192, one of the excluded heads. The graph branch named in the plan also retains that pin in its source manifest. I checked that item only in the later graph branch.

`assemble.py` constructs the evidence tree from pinned commits using `git archive`. PR 192 contributes, among other things, `Research/M2/TracePerm.lean` and `Research/M3/CaseRuleForms.lean`.

PR 227 `0a24aeb8`, `scripts/round_inventory.py`, also reads PR 192 as part of the historical inventory.

I checked the source pins against the proposed ancestry. PR 192 is the outstanding unreachable source I found in these lists.

Consequences:

- A checkout containing only the merged history cannot reproduce those calculations without obtaining that additional commit.
- The assembled graph is evidence about a particular collection of checkpoints, including material outside the merge.
- Keeping the remote branch helps preserve access, but does not make that commit an ancestor of main.

I did not establish that either additional Lean file changes a numbered route or an inherited class. I found neither module named directly in the graph's `declarations.csv`. I am identifying a provenance and reproduction problem.

**Before merge**, distinguish the historical graph from the integrated source tree, record PR 192 as an external pinned input, and ensure that the documented rebuild and CI can obtain it. Alternatively, review and include that work separately, or produce a graph from the integrated sources and retain the old graph as a dated record.

There is no need to merge PR 192 merely to preserve the historical evidence.

## 5.3 The eight exclusions

| PR | Head | Verdict |
|---|---|---|
| 10 | `0c25cf4f` | **Leave out.** The separate wording question concerning ∗3·03 remains appropriate for its requested independent review. |
| 43 | `a53db6b7` | **Leave out.** The textual comparison and outside contribution require their own disposition. I take the account of the contributor, Jack's reply and check status from the plan. |
| 72 | `7fef2cbb` | **Leave out.** The important same-body condition for ∗9·11 and associated controls survive in the later source and workflow. |
| 167 | `6db49391` | **Leave out as a superseded handover.** Preserve its branch. It contains 22 files under `handover/cl-125` absent under those paths from the proposed inputs, so its archival contents are genuinely being left out. |
| 173 | `a2fbc246` | **Leave out.** The investigation is carried by the generalized branch. |
| 174 | `5deb9cb9` | **Leave out.** The operative corrections are duplicated by PR 180. The stated reason about lack of approval needs qualification. |
| 176 | `8d2436de` | **Leave out pending separate review.** Adds context-weakening work in `ContextMetaX.lean` and a workflow change. |
| 192 | `ad5fc30f` | **Leave out of the mathematical merge for now.** Retain and document its separate evidence role as described above. |

For PR 174 specifically, I compared the ledger, relevant tests and Section A research files against PR 180. The ledger corrections agree. The difference in the investigation document is branch wording. The fetched PR 174 corrections file already records the approvals. I did not inspect GitHub's live PR description. The claim that it still says the corrections are unapproved requires a more precise source.

I therefore agree with the eight exclusions, with the qualifications above.

## 5.4 What to change in the merged documentation

I agree broadly with §6 of `../merge-plan.md`. The following should be included in the integration changes.

1. Give the README, tracker and roadmap the actual status of the integrated commit. Preserve the difference between machine checking, this source review and independent historical verification.
2. Correct the Section A proof-change account and dependency count.
3. Mark the original vacuous soundness declarations and their superseded prose at their point of use. An index alone is insufficient when the opening comment of a Lean file expressly makes a false claim.
4. Correct the `Separation911.lean` header and the superseded ∗9·21 and quantified-matrix claims.
5. Update the dependency register, particularly ∗5·54, and the branch-specific wording of `CL-147-DEPENDENCY-INVESTIGATION.md`.
6. Identify the graph's pinned sources and any excluded inputs. Make clear which graph corresponds to which tree.
7. Keep old decisions, handovers, classifications and failed approaches as dated records. Include the three old checksum lists in the archival warning unless they are deliberately repaired and documented.
8. Replace current instructions forbidding a merge with Jack's later authorization and its scope. Preserve the older instructions in their dated records.

The current package opening at `0a24aeb8` already does a good part of this by making its draft status historical and recording Jack's later permission.

I would avoid blanket replacement of “pending review” by “reviewed by Codex”. In particular, most of the older base received a statement-level review here. That is what the record should say.

The plan's proposed publication of review prompts and the Principia update are separate decisions. This review does not authorize either.

---

# 6. Disposition by group

These are recommendations on the older groups in §2 of the plan. “Merge now” means that I see no outstanding mathematical correction specific to that group, provided the common integration conditions are met.

| Group | Count | Recommendation | Reason |
|---|---:|---|---|
| #14–107, excluding the four in the next group | 88 | **Merge now as provisional** | Existing Section A statements and basis are preserved. The revision history must accurately disclose the larger set of proof changes. |
| #81–84, #111, #113, #123, #125 | 8 | **Merge now as provisional** | The selected routes and additional checks examined are sound. Preserve the alternative proofs and regression controls. |
| #108–183, M2 and first M3 work | 61 | **Correct first** | Mark the vacuous results, correct superseded claims and retain the actual hypotheses of the repaired theories. I found no reason to discard their mathematical content. |
| #187–219, ∗9–∗24, standard and graph | 31 | **Correct first** | Resolve the PR 192 evidence dependency, distinguish formal reconstructions from historical decisions, and preserve the all-arity qualification. |

For the additional integration heads outside these four groups, I support taking PRs 179, 180 and 208, taking PR 159 with the register correction, and taking PR 236 with the status and count corrections.

I have not reviewed each of the 188 older PRs independently as a historical change set. This is a review of the resulting base and its main mathematical and integration risks. It should be recorded that way.

## Final conditions for the integration

I would require the following before the proposed integration enters main.

1. **Correct the current false or misleading claims** identified in this review, preserving their history.
2. **Reconcile the register and documentation**, including ∗5·54, the 561 dependency references and the 67 changed Section A proof bodies.
3. **Make the graph and inventory reproducible**, including the disposition of PR 192.
4. **Verify the final ancestry and conflict resolutions** against the actual selected heads. Preserve the stronger checks and all required ledger evidence.
5. **Run the complete checks on the final integrated commit**, including the comparator, definition and negative controls, Lean research builds, axiom audit, graph rebuild and inventories. The earlier rehearsal is useful evidence but cannot certify that commit.
6. **Complete the separate ∗37 review** before including that work.

The remaining historical questions, fuller independent proof readings, further model investigations and review of the excluded experimental branches can follow later. They need not prevent the explicitly provisional integration of the material examined here.

**Overall judgement — correct first, then proceed provisionally.** The older base contains genuine mathematical work, including genuine repairs of a serious semantic defect. Its principal remaining weakness is that the record has not consistently caught up with those repairs and subsequent discoveries. I found no justification for presenting it as a completed independent verification of PM, and no reason to abandon it as a foundation for the later experimental chapters.
