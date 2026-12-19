# Volume I Formalization Tracker

**Section A · 18 December 2026**

| Evidence | Coverage | Interpretation |
|---|---:|---|
| [Merged ledger](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/33ea37a378989e3760b49e7e4c0a46de6fe98949/ledger/ledger-m1.csv) | 67/189 (35.45%) | All 67 numbered theorems of ∗2. ∗2·33 is a definition. |
| [PR #13](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/13) · [CI run 83](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50407403189) | 189/189 | The proposed merge passed CI. It adds 26 entries in ∗3, 58 in ∗4 and 38 in ∗5. ∗3·03 is a derived rule counted once. |
| Independent historical review | Pending | The candidate includes the ∗3 pilot from #10. No separate credit is due for that pilot. |

The denominator covers Section A alone. The other 17 of its 206 entries comprise seven definitions, five primitive propositions and five primitive rules. No percentage for Volume I follows from this count.

## M1-R · Review before merging

[Candidate close report](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/SECTION-A.md) · [Ledger](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/ledger/ledger-m1.csv) · [Solution](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean) · [Challenge](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Challenge.lean)

**Consistency checks.** At candidate revision `d08019c`, all 189 ledger theorem names occur in the comparator list. The 189 signatures agree with both Lean files after whitespace normalization and conversion of the ∗3·03 premises into named hypotheses. A separate two-valued check evaluated all 1,050 assignments across those entries, interpreting implication materially, product as conjunction and equivalence as equality of truth values. For ∗3·03 it checked preservation of truth from both premises. No counterexample appeared. This test cannot distinguish classically equivalent groupings or establish historical derivability.

**CI evidence.** The [workflow log](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50407403189/job/155524990242) records 16 metadata tests, acceptance by Con-Ron and Nanoda, and rejection of altered conclusions for detachment and ∗5·75. The 191 theorem targets include two controls beyond the historical count. Six definitions are compared separately. This review used the hosted build. No local Lean rebuild was performed.

### Review queue

For each item record the page image, exact grouping, printed citations, corresponding Lean steps, discrepancy and reviewer. Keep a different valid proof classified as a reconstruction unless the original route is established.

| Report | Reconstructions to review first | Variants to review next |
|---|---|---:|
| [∗3](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/CHAPTER-3.md) | ∗3·3, ∗3·44, ∗3·45, ∗3·47 | 7 |
| [∗4](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/CHAPTER-4.md) | ∗4·32, ∗4·38, ∗4·39, ∗4·72, ∗4·73, ∗4·78, ∗4·79 | 1 |
| [∗5](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/CHAPTER-5.md) | ∗5·15, ∗5·16, ∗5·17, ∗5·18, ∗5·3, ∗5·31, ∗5·35, ∗5·36, ∗5·44, ∗5·54, ∗5·7, ∗5·71, ∗5·75 | 5 |

These 24 reconstructions and 13 variants have priority. The other 64 cited and 20 expanded routes also need source checks. The ∗3·03 pilot is reviewed separately.

### Chapter 3 facsimile review

**18 December 2026 · AI-assisted source comparison against PR #13 at `d08019c`.** The first-edition images on [p. 116](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/138), [p. 117](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/139), [p. 118](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/140) and [p. 119](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/141) cover the pilot and all eleven priority items in ∗3. This is a first reading, pending independent sign-off. The queue above preserves the original PM-MATS classifications for comparison.

**Pilot · [∗3·01–03](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L599).** The product negates a disjunction of negations. The chained implication abbreviates a product of two implications with the middle term shared. Line (3) of the demonstration visibly cites ∗3·03 itself. Reading ∗3·01 instead is an editorial emendation supported by the exact substitution from line (2) and the nearby identity demonstrations. Lean effects the substitution by definitional equality and applies detachment twice. Its two derivability hypotheses represent elementary instances. The printed restriction on propositional functions still requires an account of the shared argument.

| Proposition | Printed demonstration and candidate | Proposed assessment |
|---|---|---|
| [∗3·3](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L686) · p. 117 | The two identity steps expose the definitions of product and implication. Between and after those steps the print uses transposition, commutation and transposition under a hypothesis. Lean follows those intermediate formulas with ∗2·15, ∗2·04, ∗2·17 and ∗2·05. Definitional equality absorbs the identity steps. | Closer than the index suggests. Record the suppressed identity steps as a variant pending review. |
| [∗3·44](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L762) · p. 118 | Print exports line (1), commutes and imports, then uses ∗2·53 in the final step. Lean starts with curried syllogism, uses ∗2·53 before the two commutations and imports last. | Retain as a reconstruction. The displayed export is absent. |
| [∗3·45](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L784) · p. 119 | Print specializes syllogism at ¬r and transposes the resulting conditional. Lean first transposes p → q, adds ¬r by ∗2·38 and transposes again. | Retain as a reconstruction. A print-order proof should first derive (p → q) → ((q → ¬r) → (p → ¬r)). |
| [∗3·47](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L797) · p. 119 | Print explicitly begins with ∗3·26, omitted from the indexed list. It commutes each Fact conclusion separately and joins the chains through q·r using ∗3·03 and ∗2·83. Lean joins through r·q, moving both swaps to the second chain and applying curried ∗2·83 directly. | Retain as a reconstruction. Add a separate source annotation for ∗3·26 while preserving the imported index. |

**Seven variants.** The printed shorthand leaves room for several orientations of a rule. On p. 116, [∗3·13](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L638) takes Transp as ∗2·15 and [∗3·22](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L658) takes it as ∗2·17 after permutation. On p. 118, [∗3·37](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L724) uses ∗2·16 under a hypothesis and [∗3·4](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L734) uses ∗2·15 after ∗2·51. For [∗3·33](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L709), [∗3·41 and ∗3·42](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L738), the order of the antecedents selects ∗2·06 as Syll. Keep all seven as variants. These numbered resolutions express the Lean reading of the abbreviations.

**Remaining priority work.** First readings remain for 20 reconstructions and six variants in ∗4–∗5. Review the proposed assessments independently before changing the ledger. Second-edition collation remains open.

### First-edition source checks

The links below identify Wikisource transcriptions. They establish where to look. Independent inspection of the printed images and second-edition collation remain open.

- [x] First-edition pilot image inspected. See the Chapter 3 facsimile review above for E-003 and the remaining scope question.
- [ ] [p. 127](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/149) · ∗4·87. The transcription lists four expressions. Check the candidate’s product of the three adjacent equivalences.
- [ ] [p. 130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · ∗5·53. Check left association on both sides and the reference to ∗4·77. Associativity makes the truth-table test inconclusive about grouping.
- [ ] [p. 131](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153) · ∗5·75. Check whether both antecedent conditions fall under the outer implication and whether the consequent equates the product of p and the negation of q with r.
- [ ] Resolve the ∗2·8 citation, review ∗2·15 and ∗2·67 in print order, confirm ∗2·33 and audit ∗1 dispositions.
- [ ] Collate the second edition, including printed pp. 100, 102, 107 and 108, and reconcile the printed errata with the ledger.
- [ ] Before promotion, record the reviewer’s decisions, reconcile the ledger and rerun CI on the final revision. Update public counts only after merge.

## What the evidence establishes

| Record | Status | Evidence and limits |
|---|---|---|
| M1a · Verification infrastructure | Passed in project record | The detachment test checks a modern interpretation. A deliberately changed conclusion compiled but failed comparison as intended. No historical theorem credit. |
| M1b–c · Identity and E-001 | Verified within ∗2 | ∗2·08 and ∗2·06 are included in 67. The [separate reading of E-001](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50232095135) adds no numbered theorem. |
| M1d · ∗1 | Calculus implemented | Calculus.lean contains the formula grammar, primitive schemata and detachment. Independent review of all 11 source entries remains unconfirmed. |
| M1e · ∗2 | 67 proofs plus one audited definition | [Run 31](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50315010145) passed according to the project notes. The [∗2·33 ledger audit](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/fc42916417e89e05354f749c6c45df37bc7b5bde) resolved the earlier pending entry. Independent historical review remains open. |
| M1f–h · ∗3–∗5 | Candidate passed CI | 122 theorem entries across 127 source entries. Historical review pending. |

**Verification boundary.** I matched all 69 comparator theorem names to declarations in the [Principia project](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed) on 18 December. Solution.lean contains 67 numbered ∗2 theorems and no visible sorry or admit. The two additional targets are detach and E001_printed. PM_2_33 appears in the definition list. The [research notes](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed/notes) report acceptance by Lean, Nanoda and Con-Ron and rejection of the altered conclusion. This review inspected the files without rerunning the build.

## Proof dependencies and attempted strategies

The [chapter register](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/main/CHAPTER-2.md) covers all 68 entries. The table tracks places where source order, proof order or notation affects the reconstruction.

| Entry | Printed route or question | Lean result and remaining issue |
|---|---|---|
| ∗2·06 · E-001 | ∗2·04 and ∗2·05, then ∗1·11, give (p ⊃ q) ⊃ ((q ⊃ r) ⊃ (p ⊃ r)). | The marked reading ends in p ⊃ q. The same detachment fails there, but Add proves that reading separately. Derivability alone cannot decide the text. |
| ∗2·08 · Identity | In ∗2·05 substitute p ∨ p for q and p for r. Apply Taut, then ∗2·07, detaching each time. | Verified p ⊃ p. This tests the historical inference chain even though Lean can prove modern identity directly. |
| ∗2·15 | Preserve the printed order in the source ledger. | The proof uses the later ∗2·16 at ¬p. Recover a proof using only earlier results before claiming a faithful replay. |
| ∗2·33 · Triple disjunction | Read p ∨ q ∨ r as (p ∨ q) ∨ r. | Definition with no proof premises. ∗2·31 and ∗2·32 justify changes of grouping in opposite directions. |
| ∗2·43 | Test both scopes against ∗2·42. | Right nesting failed the type check. Unfolding supports (p ⊃ (p ⊃ q)) ⊃ (p ⊃ q). |
| ∗2·67 | Printed route cites ∗2·54 and ∗2·24. | Lean detaches ∗2·2 from an instance of ∗2·06. Replay the printed pair separately. |
| ∗2·83 → ∗2·85 → ∗2·86 | ∗2·83 uses ∗2·82 with ∗2·31–32 to regroup. ∗2·85 needs a common hypothesis. | Add supplies the missing hypothesis in ∗2·85. Substituting ¬p in ∗2·85 yields ∗2·86 by unfolding implication. |

**Proof fidelity · 58 direct, 7 with supplementary steps, 2 alternative.** Supplementary steps occur at ∗2·37, ∗2·38, ∗2·74, ∗2·75, ∗2·82, ∗2·83 and ∗2·85. The alternatives are ∗2·15 and ∗2·67. All three categories count toward Lean coverage.

## Original text and modern logic

| Distinction | Editorial decision |
|---|---|
| 1910 text and later witnesses | Use the [first edition](https://hdl.handle.net/2027/mdp.39015002922881) as the historical target. Preserve printed symbols, OCR, normalized formula and second-edition reading separately. For ∗2·52, substitution in ∗2·49 supports ¬p ⊃ ¬q. The unclear glyph still needs visual confirmation. |
| Assertion and truth | Formula represents syntax. Derives records which historical rules establish a formula. The separate holds interpretation evaluates it in Lean Prop. A semantic proof alone leaves the historical route open. |
| Implication and grouping | PM defines p ⊃ q by ¬p ∨ q. Lean’s function arrow has a different role. Expand punctuation into an explicit syntax tree before comparing formulas. |
| Types and assumptions | At ∗9 record admissible types and orders. At ∗12 expose reducibility explicitly. Track infinity and choice separately, including the formulations at ∗88. A proof using an assumption establishes sufficiency. Necessity needs a separate argument. |

## Volume I roadmap and remaining effort

The estimates below predate PR #13. Reassess M1 after review.

The earlier proposal allowed about 50 working weeks. These **new planning estimates** assume 10–20 focused hours per week, including transcription, proof work and review. They exclude completed work. Re-estimate after ∗3 using actual hours and counts by entry type.

| Phase | Source range and completion test | Weeks | Hours |
|---|---|---:|---:|
| M1 · Finish Section A | ∗1–∗5. Audit primitives, close ∗3–∗5 and reconcile the 189-theorem ledger. | 6 | 60–120 |
| M2 · Quantification | ∗9–∗14. Check substitution, scope, types and reducibility against M1. | 10 | 100–200 |
| M3 · Classes | ∗20–∗25. Derive class operations using the M2 account of functions. | 6 | 60–120 |
| M4 · Relations | ∗30–∗43. Verify relation operations and descriptions with explicit class dependencies. | 7 | 70–140 |
| M5 · Further class and relation theory | ∗50–∗56. Check higher-order constructions against M3–M4. | 5 | 50–100 |
| M6 · Relational constructions | ∗60–∗74. Audit domain restrictions and composition against prior results. | 6 | 60–120 |
| M7 · Extended constructions | ∗80–∗88. Isolate assumptions behind the multiplicative axiom. | 5 | 50–100 |
| M8 · Final sections and audit | ∗90–∗97. Rebuild the volume, reconcile dependencies and publish an exceptions list for review. | 5 | 50–100 |
| Total planned | Later ranges follow the earlier eight-phase outline. Confirm their boundaries against the contents before scheduling individual proofs. | 50 | 500–1,000 |

## Session record

| Date | Evidence reviewed | Coverage change | Open handoff |
|---|---|---|---|
| 17 Dec 2026 | Initial ledger of 206 ∗1–∗5 entries | Inventory only | Establish a reproducible historical proof. |
| 18 Dec 2026 | PR #13 and CI run 83 | 189 candidate signatures checked. Merged coverage unchanged. | Review the 24 reconstructions first. |
| 18 Dec 2026 | Project notes, comparator configuration, Calculus.lean and Solution.lean | Baseline confirmed at 67/189. No new proofs in this review. | Begin ∗3·01–03. Keep scan review and alternative proofs open. |

**Reusable theorem record** · PM number and page · entry kind · diplomatic reading and normalized formula · printed premises · Lean declaration and actual premises · strategy and first failed inference · verification run and axioms · fidelity · next action.

**Session close** · Date and revision · hours spent · newly verified IDs · revised numerator and denominator · unresolved source readings · first task for the next session.

**Provenance** · *Use Principia as Source* established the first-edition target and early ledger. *Formalization Proposal* supplied the infrastructure milestones and planning horizon. *Finding Last Conversation* identified the chapter audit and remaining scan checks. The dated project records above take precedence over earlier progress snapshots.
