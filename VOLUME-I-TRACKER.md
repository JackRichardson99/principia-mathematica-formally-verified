# Volume I Formalization Tracker

**Updated 2 January 2027.** `main` holds Section A, and since 31 December 2026 the work on ∗9–∗14, ∗20–∗25 and ∗30–∗37. That work is provisional, AI-drafted and not independently verified. Merging it was no review.

## Where each part stands

| Text | Section A | Provisional |
|---|---|---|
| ∗1–∗5 · Section A | [189 of 189 theorem entries](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/18a14c93ed0c2667229beca59f119d443aba0fb3/ledger/ledger-m1.csv), [run 50578686073](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50578686073) at `18a14c9` | 67 revised proofs, now on `main`, 30 of them with other references, in most cases the cited ones; from [#14](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/14)–[#106](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/106), brought together in [#159](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/159) |
| ∗9–∗11 · Quantifiers | – | [#190](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/190), [#184](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/184); restricted readings of ∗9·1 in [#221](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/221); comparison of the calculi in [#226](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/226) |
| ∗12, ∗13 | – | [#184](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/184), [#185](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/185) |
| ∗14, ∗20, ∗21 | – | 47, 55 and 48 propositions, [#185](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/185); routes and standard in [#222](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/222) |
| ∗22 | – | 72 propositions, [#195](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/195), [#198](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/198), [#201](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/201) |
| ∗23, ∗24 | – | 72 and 70 propositions, [#211](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/211), [#218](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/218), with later decisions in [#223](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/223) |
| ∗25 | – | 70 propositions, [#224](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/224) |
| ∗30 | – | 31 propositions, [#229](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/229) |
| ∗31 | – | 25 propositions, [#232](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/232) |
| ∗32 | – | 38 propositions, [#234](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/234) |
| ∗33 | – | 69 propositions, [#237](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/237) |
| ∗34 | – | 53 propositions, [#239](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/239) |
| ∗35 | – | 97 propositions, [#241](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/241) |
| ∗36 | – | 23 propositions, [#243](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/243) |
| ∗37 | – | 132 propositions, [#245](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/245) |
| ∗38–∗97 | – | No results yet |

**Where to read.** Start with the [review package](handover/cc-190/CC-190-REVIEW-PACKAGE.md) for the work through ∗25, and with `ROUTES.md` in `handover/star30` to `handover/star37` after that. The [dependency graph](Research/Dependencies/graph/README.md) covers all of it through ∗37, and [the page readings](handover/page-readings/CC-186-187-PAGE-REVIEW.md) say which printed pages were looked at. Older handovers are dated records; [their index](handover/README.md) says what has been superseded. The pull requests stay as checkpoints, and [a list](handover/PULL-REQUESTS.csv) gives the outcome of each.

**Provisional fidelity classes** of the 902 routes of ∗14, ∗20–∗25 and ∗30–∗37: 322 EXACT, 191 EXACT-ANALOGUE, 30 RECONSTRUCTED, 351 PARTIAL, 8 UNRESOLVED. Of the 322 routes with local class EXACT, 185 inherit PARTIAL through the printed citations, and 214 through the expanded graph, which adds the references PM say they omit. A proof “as in” another is followed to that model, and not to what the adapted proof uses in place of the model's citations. Another 25 routes, in ∗33, ∗35, ∗36 and ∗37, inherit UNRESOLVED. In ∗35, 16 classes (9 EXACT, 7 EXACT-ANALOGUE) rest on a provisional reading of the authors' notice on p. 272 about omitted final steps; without it those routes would be PARTIAL. In ∗37, two classes (∗37·8 ·81) rest on that notice too, and eight (∗37·702 ·703 ·706 ·707 ·708 ·709 ·712 ·713) on a remark on p. 308 that is read as citing ∗32·12 and ∗32·121. Codex accepted these readings; they stay provisional. ∗1–∗13 have no classes under this standard. The [README](README.md#provisional-work--9-to-37) explains the terms.

## Section A

| Evidence | Coverage | Interpretation |
|---|---:|---|
| [Merged ledger](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/18a14c93ed0c2667229beca59f119d443aba0fb3/ledger/ledger-m1.csv) | 189/189 | 67 theorems in ∗2, 26 in ∗3, 58 in ∗4 and 38 in ∗5. ∗2·33 is a definition; ∗3·03 is a derived rule counted once. |
| [Comparator run 50578686073](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50578686073) | 191 targets | Passed on the merge commit `18a14c9`. The two extra targets are controls. |
| Independent historical review | Pending | A first AI-assisted reading is recorded below. |

The denominator covers Section A alone. The other 17 of its 206 entries comprise seven definitions, five primitive propositions and five primitive rules. No percentage for Volume I follows from this count.

## M1-R · Historical review

*The rest of this section was written on 18 and 19 December, before [#13](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/13) was merged on 20 December 2026. “Candidate” means revision `d08019c` of that pull request.*

**First reading complete for 121 classified routes plus the ∗3·03 pilot.** The [84-entry comparison](SECTION-A-COLLATION.md) complements the 37 priority readings below. The [second-edition record](SECTION-A-COLLATION.md#second-edition-collation-record) confirms E-001 through E-003 in the 1963 printing and preserves the earlier OCR notes. The first-edition proof of ∗3·24 cites ∗3·14 after ∗2·11. The Lean term, from #14, follows both substitutions.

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

These 24 reconstructions and 13 variants had priority. In the proofs now on `main` one is still classed as a reconstruction, ∗4·32. Three of the others, ∗4·73, ∗5·3 and ∗5·35, are unchanged proofs that were classed anew. The other 64 cited and 20 expanded routes also need source checks. The ∗3·03 pilot is reviewed separately.

### Chapter 3 facsimile review

> **Dated comparison.** The Lean proofs described in this section and the next are earlier ones, of December 2026, at the commits that the tables link. 67 proofs of Section A were rewritten afterwards, so a description here may not fit the proof that `Solution.lean` has now. For that see the chapter reports. (Note of 30 December 2026.)

**18 December 2026 · AI-assisted source comparison against PR #13 at `d08019c`.** The first-edition images on [p. 116](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/138), [p. 117](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/139), [p. 118](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/140) and [p. 119](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/141) cover the pilot and all eleven priority items in ∗3. This is a first reading, pending independent sign-off. The queue above preserves the original PM-MATS classifications for comparison.

**Pilot · [∗3·01–03](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L599).** The product negates a disjunction of negations. The chained implication abbreviates a product of two implications with the middle term shared. Line (3) of the demonstration visibly cites ∗3·03 itself. Reading ∗3·01 instead is an editorial emendation supported by the exact substitution from line (2) and the nearby identity demonstrations. Lean effects the substitution by definitional equality and applies detachment twice. Its two derivability hypotheses represent elementary instances. The printed restriction on propositional functions still requires an account of the shared argument.

| Proposition | Printed demonstration and candidate | Proposed assessment |
|---|---|---|
| [∗3·3](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L686) · p. 117 | The two identity steps expose the definitions of product and implication. Between and after those steps the print uses transposition, commutation and transposition under a hypothesis. Lean follows those intermediate formulas with ∗2·15, ∗2·04, ∗2·17 and ∗2·05. Definitional equality absorbs the identity steps. | Closer than the index suggests. Record the suppressed identity steps as a variant pending review. |
| [∗3·44](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L762) · p. 118 | Print exports line (1), commutes and imports, then uses ∗2·53 in the final step. Lean starts with curried syllogism, uses ∗2·53 before the two commutations and imports last. | Retain as a reconstruction. The displayed export is absent. |
| [∗3·45](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L784) · p. 119 | Print specializes syllogism at ¬r and transposes the resulting conditional. Lean first transposes p → q, adds ¬r by ∗2·38 and transposes again. | Retain as a reconstruction. A print-order proof should first derive (p → q) → ((q → ¬r) → (p → ¬r)). |
| [∗3·47](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L797) · p. 119 | Print explicitly begins with ∗3·26, omitted from the indexed list. It commutes each Fact conclusion separately and joins the chains through q·r using ∗3·03 and ∗2·83. Lean joins through r·q, moving both swaps to the second chain and applying curried ∗2·83 directly. | Retain as a reconstruction. Add a separate source annotation for ∗3·26 while preserving the imported index. |

**Seven variants.** The printed shorthand leaves room for several orientations of a rule. On p. 116, [∗3·13](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L638) takes Transp as ∗2·15 and [∗3·22](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L658) takes it as ∗2·17 after permutation. On p. 118, [∗3·37](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L724) uses ∗2·16 under a hypothesis and [∗3·4](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L734) uses ∗2·15 after ∗2·51. For [∗3·33](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L709), [∗3·41 and ∗3·42](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L738), the order of the antecedents selects ∗2·06 as Syll. Keep all seven as variants. These numbered resolutions express the Lean reading of the abbreviations.

### Chapters 4 and 5 facsimile review

**37 of 37 priority routes have a first reading.** This AI-assisted comparison covers the 26 remaining flags at [d08019c](https://github.com/JackRichardson99/principia-mathematica-formally-verified/tree/d08019c3e9dc78db61451a17751dbabed97df8bb). It leaves the imported index intact. The proposals below await independent review. The [other 84 routes](SECTION-A-COLLATION.md) now have a first-edition comparison.

**Comp and Comm.** On [p. 103](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/125) the authors assign Comm to ∗2·04 and Simp to ∗2·02. On [p. 115](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/137) they assign Comp to ∗3·43. In ∗5·3, ∗5·31 and ∗5·35 the image reads Comp where the index lists ∗2·04. Treat the abbreviation and the inferred numerical dependency as separate fields. The printed shorthand alone does not determine every intermediate step.

| Item and candidate proof | 1910 image and printed route | Assessment at d08019c |
|---|---|---|
| [∗4·32](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1005) | [123](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/145) · ∗4·15, ∗4·12 and ∗4·11. The note explicitly supplies tacit ∗4·22. | Projects and recombines factors in each direction. Reconstruction. |
| [∗4·37](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1028) | [124](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/146) · Sum and ∗3·47. | Uses ∗2·38 to hold the right disjunct fixed. Variant. |
| [∗4·38](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1034) | [124](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/146) · ∗3·47, ∗4·32 and ∗3·22. | Projects four implications and uses ∗3·47 directly. Reconstruction. |
| [∗4·39](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1044) | [124](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/146) · The list includes ∗3·48, ∗4·32 and ∗3·22. | Projects four implications and uses ∗3·48 directly. Reconstruction. |
| [∗4·72](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1205) | [126](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/148) · Transposition through ∗4·71, ∗4·12, ∗4·57 and ∗4·31. | Uses addition, ∗2·621 and ∗2·67. Reconstruction. |
| [∗4·73](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1211) | [127](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/149) · Simp and ∗4·71. | ∗2·02 is explicitly Simp on p. 103. Propose alignment with the citation despite the index listing ∗3·31. |
| [∗4·78](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1234) | [127](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/149) · The display reassociates and permutes disjunctions, then contracts a repeated term. | Works directly with regrouping and primitive disjunction rules. Reconstruction. |
| [∗4·79](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1244) | [127](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/149) · ∗4·1 and ∗4·39 precede ∗4·78, ∗2·15 and the definition of product. | Builds the cases with ∗3·41–42 and ∗3·44. Reconstruction. |
| [∗5·14](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1409) | [129](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151) · Simp, Transp and ∗2·21. | Uses ∗2·16, one of the four Transp forms on p. 103. Variant. |
| [∗5·15](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1414) | [129](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151) · Two parallel implications give disjunctions that ∗4·41 combines. | Expands negated equivalence and uses cases. Reconstruction. |
| [∗5·16](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1423) | [129](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151) · The printed argument uses ∗4·82, absorption, ∗4·65 and ∗4·51. | Uses ∗4·82–83 and ∗2·65. Reconstruction. |
| [∗5·17](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1436) | [129](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151) · The two directions use ∗4·64 with ∗4·21 and ∗4·63 with Transp. | Uses ∗4·51 and ∗2·53. Reconstruction. |
| [∗5·18](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1444) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · The bracket cites ∗5·15–16 and a substitution into ∗5·17. | Uses ∗5·15–16 directly. Reconstruction. |
| [∗5·23](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1467) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · ∗5·18 and ∗5·22 followed by ∗4·13 and ∗4·36. | Uses ∗4·39 and explicit product commutation. Variant. |
| [∗5·3](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1486) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · Simp, Comp and Syll. | Uses both projections, composition and syllogism with an identity step. Propose expanded route. |
| [∗5·31](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1492) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · Simp and Comp. | Uses ∗3·21 and importation. Retain as reconstruction for this revision. |
| [∗5·33](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1506) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · ∗4·73, ∗4·84 and ∗5·32. | Supplies the conditional equivalence from ∗3·2 and ∗3·27. Variant. |
| [∗5·35](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1512) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · Comp and ∗5·1. | Applies ∗3·43 then lifts ∗5·1 by syllogism. Propose expanded route. |
| [∗5·36](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1517) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · Ass and ∗4·38. | Uses assertion with explicit projections and composition. Reconstruction. |
| [∗5·42](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1533) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · ∗5·3 and ∗4·87. | Expands the required directions of ∗4·87 by exportation and importation. Variant. |
| [∗5·44](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1539) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · ∗4·76, ∗5·3 and ∗5·32. | Uses composition and exportation directly. Reconstruction. |
| [∗5·54](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1566) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · ∗4·73, ∗4·44, Transp and ∗5·1. | Uses ∗5·13 and ∗4·71. Reconstruction. |
| [∗5·6](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1587) | [130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · ∗4·87 with a negated argument, then ∗4·64 and ∗4·85. | Expands ∗4·87 with ∗3·3 and ∗3·31. Variant. |
| [∗5·7](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1622) | [131](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153) · The list begins with ∗4·74 and includes ∗5·1 and ∗4·37. | Uses syllogism under a hypothesis and ∗4·37. Reconstruction. |
| [∗5·71](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1639) | [131](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153) · Distribution by ∗4·4, then ∗4·62, ∗4·51, ∗4·74 and transitivity. (Corrected 30 December 2026 from ∗2·51: the page prints "∗4·62·51", read again on the image by Claude.) | Uses transposition and ∗2·56. Reconstruction. |
| [∗5·75](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L1660) | [131](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153) · Line (1) uses ∗5·6. Line (2) uses ∗3·27 and ∗4·77. Lines (3) and (4) use projection and composition. | Uses ∗2·53 and importation forward, addition and composition back. Reconstruction. |

[PR #14](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/14) revised ∗3·24, ∗4·32, ∗5·31 and ∗5·75 on a branch based on #13. [CI for 8f683d4](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50444772478) passed with the original statements and coverage counts. Both pull requests remain subject to independent review.

### First-edition source checks

The page links include both the scan and the transcription. Checked items record a first image comparison. Independent review and full second-edition collation remain open.

- [x] First-edition pilot image inspected. See the Chapter 3 facsimile review above for E-003 and the remaining scope question.
- [x] [p. 127](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/149) · ∗4·87. The four expressions are separated by three equivalences. Exp, Comm and Imp support the adjacent-pair reading. [∗4·02 on p. 122](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/144) defines the three-term case. Applying it to a four-term chain is an editorial extension.
- [x] [p. 130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) · ∗5·53. The bracket cites ∗4·77. [∗2·33 on p. 110](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/132) and [∗4·34 on p. 124](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/146) explicitly group the triple disjunction and triple product to the left.
- [x] [p. 131](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153) · ∗5·75. The separate projections in lines (2) and (3) identify the common hypothesis as (r → ¬q) ∧ (p ↔ (q ∨ r)). Lines (1) and (4) establish the two directions of (p ∧ ¬q) ↔ r.
- [x] [1910 p. 113](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/135) confirms ∗2·38 in ∗2·8. The index omits the citation.
- [x] Compare ∗2·15, ∗2·67, ∗2·33 and all 11 ∗1 dispositions with the candidate in an AI-assisted review.
- [ ] Independently assess the ∗2·15 step order, the Syll expansion at ∗2·67 and the scope of ∗1·72.
- [ ] [Independent review] Recheck the selected 1963 readings on pp. 99–100, 102, 107–108 and 111 and reconcile the printed errata with the ledger.
- [ ] Record independent decisions on the merged proofs, with the changes from #14 to #106.

### Review of the foundations and three ∗2 entries

**19 December 2026 · AI-assisted source and code comparison** against [PR #13 at d08019c](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean). The two derivations below use only earlier numbered results. “In print order” describes their position among theorems. For ∗2·15, the order of steps inside the proof differs.

| [1910 p. 106](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/128) and [p. 107](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/129) · ∗2·15 | [Lean proof](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L245) | Comparison |
|---|---|---|
| (1)–(3) | l1, l2 | l1 is printed (2). l2 instantiates ∗2·05 at ¬p, q, ¬¬q and detaches l1 to obtain (3). |
| (4) | l3 | ∗2·03 at ¬p and ¬q gives the intermediate implication. |
| (5)–(6) | l5, l6 | l5 supplies ∗2·14. l6 applies (5) to it. Lean postpones this branch until after (9). |
| (7)–(9) | l4 | Nested detachment combines (4) and (3) by ∗2·05. |
| (10)–(11) and conclusion | final expression | ∗2·05 takes l6 and then l4, yielding (¬p → q) → (¬q → p). |

**[∗2·67, p. 112](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/134)** follows the three printed applications of Syll. [Lean](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L428) uses ∗2·06 twice with ∗2·54 and ∗2·24 respectively, then ∗2·05 to compose the results. The common intermediate formula is (¬p → q) → q. The imported dependency list omits the direct Lean calls to ∗2·06. Preserve the printed shorthand and record the expansion separately.

**[∗2·33, p. 110](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/132)** defines the triple disjunction as (p ∨ q) ∨ r. The [Lean definition](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean#L319) and the [1963 image on p. 105](SECTION-A-COLLATION.md#second-edition-collation-record) agree. This entry contributes no theorem.

#### How the 11 entries of ∗1 are represented

Comparison of the [chapter report](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/CHAPTER-1.md), [calculus](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Calculus.lean) and [solution](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d08019c3e9dc78db61451a17751dbabed97df8bb/Solution.lean) gives the following dispositions.

| Entries | Count | Representation and limits |
|---|---:|---|
| ∗1·01 | 1 | The definition of implication expands to ¬p ∨ q. |
| ∗1·2–6 | 5 | Each primitive proposition has a corresponding constructor of Derives. In particular, Assoc exchanges p and q inside p ∨ (q ∨ r). |
| ∗1·7, ∗1·71 | 2 | Negation and disjunction form new formulas directly in the syntax. |
| ∗1·1, ∗1·11 | 2 | Both use Derives.mp. It matches the antecedent exactly. This rule alone cannot express the historical distinction between truth and assertion or enforce ramified types. |
| ∗1·72 | 1 | Disjunction forms a schema from two open formulas. The separate instantiate theorem preserves derivability under substitution. This leaves the historical conditions on propositional functions for M2. |

Independent review remains open. This comparison changes no proof or count and includes no fresh CI run.

## What the evidence establishes

| Record | Status | Evidence and limits |
|---|---|---|
| M1a · Verification infrastructure | Passed in project record | The detachment test checks a modern interpretation. A deliberately changed conclusion compiled but failed comparison as intended. No historical theorem credit. |
| M1b–c · Identity and E-001 | Verified within ∗2 | ∗2·08 and ∗2·06 are included in 67. The [separate reading of E-001](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50232095135) adds no numbered theorem. |
| M1d · ∗1 | Calculus implemented | Calculus.lean contains the formula grammar, primitive schemata and detachment. Independent review of all 11 source entries remains unconfirmed. |
| M1e · ∗2 | 67 proofs plus one audited definition | [Run 31](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50315010145) passed according to the project notes. The [∗2·33 ledger audit](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/fc42916417e89e05354f749c6c45df37bc7b5bde) resolved the earlier pending entry. Independent historical review remains open. |
| M1f–h · ∗3–∗5 | Merged in #13 | 122 theorem entries across 127 source entries. Historical review pending. |

**Historical baseline before #13.** I matched all 69 comparator theorem names to declarations in the [Principia project](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed) on 18 December. Solution.lean contains 67 numbered ∗2 theorems and no visible sorry or admit. The two additional targets are detach and E001_printed. PM_2_33 appears in the definition list. The [research notes](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed/notes) report acceptance by Lean, Nanoda and Con-Ron and rejection of the altered conclusion. This review inspected the files without rerunning the build.

## Proof dependencies and attempted strategies

The [chapter register](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/main/CHAPTER-2.md) covers all 68 entries. The table tracks places where source order, proof order or notation affects the reconstruction.

| Entry | Printed route or question | Lean result and remaining issue |
|---|---|---|
| ∗2·06 · E-001 | ∗2·04 and ∗2·05, then ∗1·11, give (p ⊃ q) ⊃ ((q ⊃ r) ⊃ (p ⊃ r)). | The marked reading ends in p ⊃ q. The same detachment fails there, but Add proves that reading separately. Derivability alone cannot decide the text. |
| ∗2·08 · Identity | In ∗2·05 substitute p ∨ p for q and p for r. Apply Taut, then ∗2·07, detaching each time. | Verified p ⊃ p. This tests the historical inference chain even though Lean can prove modern identity directly. |
| ∗2·15 | ∗2·12 and Syll, ∗2·03, then ∗2·14 and Syll. | An earlier proof used the later ∗2·16. The merged proof uses only earlier results, in print order. |
| ∗2·33 · Triple disjunction | Read p ∨ q ∨ r as (p ∨ q) ∨ r. | Definition with no proof premises. ∗2·31 and ∗2·32 justify changes of grouping in opposite directions. |
| ∗2·43 | Test both scopes against ∗2·42. | Right nesting failed the type check. Unfolding supports (p ⊃ (p ⊃ q)) ⊃ (p ⊃ q). |
| ∗2·67 | Printed route cites ∗2·54 and ∗2·24. | An earlier proof detached ∗2·2 from an instance of ∗2·06. The merged proof uses the printed pair with Syll. |
| ∗2·83 → ∗2·85 → ∗2·86 | ∗2·83 uses ∗2·82 with ∗2·31–32 to regroup. ∗2·85 needs a common hypothesis. | Add supplies the missing hypothesis in ∗2·85. Substituting ¬p in ∗2·85 yields ∗2·86 by unfolding implication. |

**Proof fidelity in ∗2 · 60 direct, 7 with supplementary steps.** Supplementary steps occur at ∗2·37, ∗2·38, ∗2·74, ∗2·75, ∗2·82, ∗2·83 and ∗2·85. ∗2·15 and ∗2·67 were alternatives until they were rewritten in print order; see [CHAPTER-2.md](CHAPTER-2.md).

## Original text and modern logic

| Distinction | Editorial decision |
|---|---|
| 1910 text and later witnesses | Use the [first edition](https://hdl.handle.net/2027/mdp.39015002922881) as the historical target. Preserve printed symbols, OCR, normalized formula and second-edition reading separately. For ∗2·52, substitution in ∗2·49 supports ¬p ⊃ ¬q. The 1963 second-edition image on p. 107 confirms the final ¬q. |
| Assertion and truth | Formula represents syntax. Derives records which historical rules establish a formula. The separate holds interpretation evaluates it in Lean Prop. A semantic proof alone leaves the historical route open. |
| Implication and grouping | PM defines p ⊃ q by ¬p ∨ q. Lean’s function arrow has a different role. Expand punctuation into an explicit syntax tree before comparing formulas. |
| Types and assumptions | At ∗9 record admissible types and orders. At ∗12 expose reducibility explicitly. Track infinity and choice separately, including the formulations at ∗88. A proof using an assumption establishes sufficiency. Necessity needs a separate argument. |

## Volume I roadmap and remaining effort

The [roadmap](ROADMAP.md#volume-i-schedule-and-release-criteria) has the schedule and the exit criteria in force. M1–M6 cover every starred chapter of Volume I; the preface, Introduction, summaries and the Note to Section D are [outside them](ROADMAP.md#outside-the-milestones). M7–M9 cover the later volumes and the second edition. December 2027 to June 2028 is a planning scenario for a provisional release, with December as the earliest case. It is not a forecast.

Use the [evidence register](EVIDENCE.md) to match previous work by revision and scope. The 902 classified routes omit ∗1–∗13 and the chapters after ∗37. They cannot supply a percentage complete for Volume I.

<details>
<summary><strong>Superseded estimate of 18 December 2026, kept as a record</strong></summary>

**Do not plan from this table.** It was written before the proofs of ∗3–∗5 and the drafts of ∗9–∗37, and it divides the volume into eight phases. Its M2–M8 are not the milestones M2–M8 of the roadmap. The words below are those of the time.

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

</details>

## Session record

| Date | Evidence reviewed | Coverage change | Open handoff |
|---|---|---|---|
| 2 Jan 2027 | The counts, links, CI runs and schedule on `main` at `6e09e76` and in [#248](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/248), by Claude | None. All reported counts were recomputed and agree. Documents only. | Rulings on the readings of pp. 272 and 308; confirmation of the exit criteria; independent review. |
| 31 Dec 2026 | The joined work on Section A and ∗9–∗37, with Codex's reviews | Merged as provisional work. Section A stays at 189/189; 67 of its proofs were rewritten, 30 of them with other references; no statement changed. | Independent review of all of it. |
| 17 Dec 2026 | Initial ledger of 206 ∗1–∗5 entries | Inventory only | Establish a reproducible historical proof. |
| 29 Dec 2026 | `main`, the open pull requests and the [review package](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/ab583db658ca50720f18fe7208682e6884619683/handover/cc-190/CC-190-REVIEW-PACKAGE.md) | This tracker brought up to date. Section A 189/189 on `main` since 20 December; nothing merged there since. | Independent review of Section A; review of the ∗9–∗25 drafts. |
| 18 Dec 2026 | PR #13 and CI run 83 | 189 candidate signatures checked. Merged coverage unchanged. | Review the 24 reconstructions first. |
| 18 Dec 2026 | Project notes, comparator configuration, Calculus.lean and Solution.lean | Baseline confirmed at 67/189. No new proofs in this review. | Begin ∗3·01–03. Keep scan review and alternative proofs open. |

**Reusable theorem record** · PM number and page · entry kind · diplomatic reading and normalized formula · printed premises · Lean declaration and actual premises · strategy and first failed inference · verification run and axioms · fidelity · next action.

**Session close** · Date and revision · hours spent · newly verified IDs · revised numerator and denominator · unresolved source readings · first task for the next session.

**Provenance** · *Use Principia as Source* established the first-edition target and early ledger. *Formalization Proposal* supplied the infrastructure milestones and planning horizon. *Finding Last Conversation* identified the chapter audit and remaining scan checks. The dated project records above take precedence over earlier progress snapshots.
