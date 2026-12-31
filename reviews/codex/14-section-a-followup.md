# Section A — follow-up review for Jack

**My recommendation stands. Merge the two groups as provisional work, with corrections to the historical record. I found no proof among the 67 that must be replaced before merging.**

I read all 67 old and new proof bodies. I found no circularity in the historical numbering, no new primitive assumption, and no weakening of the mathematical results.

The claim that the revisions follow the print more closely is fair **in aggregate**, although it is too broad as a description of all 67. The distinction matters particularly at ∗4·32 and ∗5·54.

The corrected plan's count of one remaining different route is reproducible from the chapter classifications. It needs a qualification about what those classifications measure.

## Sources and scope

I used the following commits.

| Reference | Commit |
|---|---|
| Main | `d372d5d1` |
| PR 243 | `25775e17` |
| PR 180 | `55e32c43` |

I compared `Solution.lean` at main and PR 243, read the relevant helpers, and calculated the direct and transitive references in memory using the project's `scripts/lean_refs.py`. I compared those results with `ledger/ledger-m1.csv` at PR 180.

For historical fidelity I used `CHAPTER-2.md` through `CHAPTER-5.md`, `SECTION-A.md`, `SECTION-A-COLLATION.md`, `VOLUME-I-TRACKER.md` and `handover/section-a/SECTION-A-RECONCILIATION.md` at PR 243, the corresponding main classifications, and the correction records at PR 180. I read §§5, 6 and 8 of `../merge-plan-2.md`.

I did not independently consult the printed pages or a public transcription. Statements below about what is printed are therefore judgments against the project's recorded readings.

---

# 1. The 67 proofs

## Overall dependency findings

I obtained the following results.

| Check | Result |
|---|---:|
| Proof pairs read | 67 |
| Changed sets of numbered dependencies, after expanding helpers | 30 |
| Of those, gaining at least one citation in the corrected ledger | 27 |
| Losing a previously used citation in that ledger | 0 |
| Introducing a direct reference outside that ledger's citation list | 23 |
| Using a later-numbered proposition, directly or transitively | 0 |
| Changing the set of primitive propositional rules used transitively | 0 |

For the last comparison I followed the primitive constructors including Taut. In particular, I found no case where a previously contraction-free proof was replaced by one requiring Taut.

The 23 cases of additional references require interpretation. Some are citations omitted by the index, some are members of an abbreviated family, and some are genuinely supplied inferences.

### Reading the tables

- **P** means presentation only, including explicit arguments, intermediate types and names.
- **O** means a change in the order or arrangement of the demonstration, retaining its substantive method.
- **R** means a change of route, including a change of cited lemma or substantive intermediate inference.
- **Sound** includes my verdict that the new proof establishes the same result without stronger foundational assumptions.

The last column describes the change and flags additions to the old direct route that are absent from the corrected ledger. I omit routine detachment and definitional reductions throughout.

## ∗2 — 31 entries

Sources for every row are `Solution.lean` at `d372d5d1` and `25775e17`, `CHAPTER-2.md` at `25775e17`, and the corrected ledger at `55e32c43`.

| Entry | Change | Verdict | Reason |
|---|---|---|---|
| ∗2·36 | P | Sound | Names and types the output permutation and Sum separately. |
| ∗2·37 | P | Sound | Makes the antecedent permutation and ∗2·06 instance explicit. |
| ∗2·38 | R | Sound | Replays Sum and the two permutations instead of invoking ∗2·36 as a lemma. |
| ∗2·4 | P | Sound | Displays regrouping and left contraction separately. |
| ∗2·41 | P | Sound | Displays exchange and right contraction separately. |
| ∗2·45 | P | Sound | Gives the arguments of ∗2·16 explicitly. |
| ∗2·46 | P | Sound | Gives the transposition of Add explicitly. |
| ∗2·47 | P | Sound | Names the substituted instance of ∗2·2. |
| ∗2·48 | P | Sound | Names the substituted instance of Add. |
| ∗2·49 | P | Sound | Names the instance of ∗2·2 with both arguments negated. |
| ∗2·5 | P | Sound | Exhibits the expanded consequent before folding implication. |
| ∗2·51 | P | Sound | Same specialization of ∗2·48, now displayed. |
| ∗2·52 | P | Sound | Same specialization of ∗2·49, preserving the double negation needed for the selected reading. |
| ∗2·521 | P | Sound | Exhibits the precise negative arguments required by ∗2·17. |
| ∗2·53 | P | Sound | Writes out the disjunction obtained by ∗2·38 and ∗2·12. |
| ∗2·54 | P | Sound | Makes the reverse double-negation substitution explicit. |
| ∗2·55 | P | Sound | Instantiates Comm explicitly. |
| ∗2·56 | P | Sound | Displays the antecedent adjustment by Perm and Syll. |
| ∗2·6 | P | Sound | Separates the two intermediates previously nested in the final application. |
| ∗2·61 | P | Sound | Makes the interchange of hypotheses explicit. |
| ∗2·62 | P | Sound | Identifies the middle formula of Syll. |
| ∗2·621 | P | Sound | Makes the Comm instance explicit. |
| ∗2·64 | P | Sound | Names the two permutation steps. Their editorial character is acknowledged. |
| ∗2·68 | P | Sound | Displays the definitional identification in the instance of ∗2·67. |
| ∗2·69 | P | Sound | Names the intermediate after Perm. |
| ∗2·75 | P | Sound | Types the two existing intermediate implications. The supplied Perm remains visible. |
| ∗2·8 | P | Sound | Makes explicit the implication obtained before ∗2·38. |
| ∗2·81 | P | Sound | Types the two existing lines. |
| ∗2·82 | P | Sound | Displays the right-grouped instance before the three regroupings. |
| ∗2·83 | P | Sound | Displays the left-grouped instance before conversion to nested implications. |
| ∗2·85 | P | Sound | Separates the first detachment of ∗2·83 and explains the supplied Add step. |

At ∗2·38 I prefer the new reconstruction. The instruction to prove something analogously to ∗2·36 is reasonably read as repeating its method. The earlier reading remains defensible. Keeping it in `Research/SectionA/Alternatives.lean` is appropriate.

There is no newly introduced direct dependency outside the corrected ledger in these 31 proofs.

The existing supplied steps at ∗2·37, ·38, ·75, ·82, ·83 and ·85 remain relevant to fidelity. A clearer proof does not remove the need for them.

## ∗3 — nine entries

Sources for every row are the two versions of `Solution.lean`, `CHAPTER-3.md` at `25775e17`, and the ledger and correction materials at `55e32c43`.

| Entry | Change | Verdict | Reason |
|---|---|---|---|
| ∗3·22 | P | Sound | Corrects the identification of printed line (1). The final ∗2·17 was already used. |
| ∗3·24 | R | Sound | Replaces ∗2·12 with ∗3·14. The chapter records ∗3·14 as printed but omitted from the index. |
| ∗3·26 | P | Sound | Displays the expansion and regrouping, and places ∗2·53 within printed line (2). |
| ∗3·3 | R | Sound | Restores both explicit Id steps and retains the correct forms of Transp. |
| ∗3·37 | O | Sound | Presents Exp and Imp as separate premises of the final chain. The intermediate association is editorial. |
| ∗3·43 | P | Sound | Aligns the line divisions with the recorded demonstration. Same derivation. |
| ∗3·44 | R | Sound | Starts with the product form of Syll, exports, commutes and imports before using ∗2·53. |
| ∗3·45 | R | Sound | Replaces the disjunction route with Syll at ¬r, Transp and Id. Newly uses ∗2·06 directly, an appropriate orientation of Syll. |
| ∗3·47 | R | Sound | Uses the common middle product q.r and conjoins the two lines. Newly supplies ∗3·31 to adapt ∗2·83. |

The additional ∗3·31 at ∗3·47 is a genuine supplied inference. The record correctly identifies it. The cited ∗2·83 is curried, whereas the preceding application of ∗3·03 has produced a product. Importation effects the required conversion.

At ∗3·44, Imp on ∗2·06 is also consequential. It yields the product form of syllogism needed to recover the recorded line (1). The reconstruction is convincing, provided it continues to be labelled an expansion.

## ∗4 — eight entries

Sources for every row are the two versions of `Solution.lean`, `CHAPTER-4.md` at `25775e17`, and the ledger at `55e32c43`.

| Entry | Change | Verdict | Reason and new unlisted dependencies |
|---|---|---|---|
| ∗4·2 | R | Sound | Uses ∗3·2 and two detachments of identity, replacing the pairing helper. |
| ∗4·32 | R | Sound | Restores ∗4·15, ∗4·22 and ∗4·11. Uses ∗2·03 twice in place of the printed ∗4·12. |
| ∗4·38 | R | Sound | Regroups and exchanges the middle implications before Fact. Adds ∗2·08 through `middleFactors`. |
| ∗4·39 | R | Sound | Same regrouping, followed by ∗3·48 in both directions. Adds ∗2·08. |
| ∗4·71 | P | Sound | Names the forward and reverse implications previously given inline. |
| ∗4·72 | R | Sound | Follows the equivalence chain through ∗4·71 and ∗4·12. Adds ∗3·21, ∗3·26 and ∗4·21. |
| ∗4·78 | R | Sound | Replaces the direct disjunction proof with the cited equivalence chain. Adds ∗3·26 and ∗4·21. |
| ∗4·79 | R | Sound | Transposes both implications, applies ∗4·78 and uses ∗2·15 both ways. No new unlisted numbered dependency. |

I checked `middleFactors` itself at `25775e17`, lines 1358–1366. The operation on the four factors is correct. The surrounding applications of ∗4·32 and the exchange under fixed factors by Fact occur in the appropriate directions.

I also checked the local helpers at ∗4·72 and ·78. Their names do not conceal any later theorem.

## ∗5 — 19 entries

Sources for every row are the two versions of `Solution.lean`, `CHAPTER-5.md` at `25775e17`, and the ledger and relevant corrections at `55e32c43`.

| Entry | Change | Verdict | Reason and new unlisted dependencies |
|---|---|---|---|
| ∗5·15 | R | Sound | Keeps the two recorded disjunctions and combines them by ∗4·41. Supplies Perm, ∗1·4. |
| ∗5·16 | R | Sound | Uses the restricted common hypothesis, derives ¬p and ¬q and proceeds through ∗4·65 and ∗4·51. Adds ∗3·22, ∗3·33 and ∗3·47. |
| ∗5·17 | R | Sound | Uses ∗4·64 and ∗4·63. Adds ∗3·26, ∗4·12 and ∗4·31. The Transp reading remains provisional. |
| ∗5·18 | R | Sound | Applies the recorded substitution into ∗5·17. Adds ∗3·26 to extract its forward implication. |
| ∗5·23 | R | Sound | Restores ∗4·36 after commuting the product. The combination by ∗4·39 was already present. |
| ∗5·31 | R | Sound | Projects the hypothesis and combines the consequences by Comp. Adds ∗3·03, ∗3·26, ∗3·27 and ∗3·43. |
| ∗5·33 | R | Sound | Restores ∗4·73 and exchanges the product before ∗4·84. Adds ∗4·3 and ∗4·22. |
| ∗5·36 | R | Sound | Uses ∗4·38 under the common hypothesis and Ass in each direction. Adds ∗2·02 and ∗4·2. |
| ∗5·42 | R | Sound | Selects the appropriate part of ∗4·87 instead of deriving it anew. Adds ∗3·26 and ∗4·21. |
| ∗5·44 | R | Sound | Uses ∗4·76, ∗5·3 and ∗5·32 in the required directions. Adds ∗3·26. |
| ∗5·54 | R | Sound | Replaces the ∗5·13 route with the absorption and transposition route. Adds ∗1·3, ∗2·16, ∗2·54, ∗3·03, ∗3·22, ∗3·27, ∗3·43 and ∗4·11. |
| ∗5·55 | P | Sound | Adds a type to the negative case. The proof was already the same. |
| ∗5·6 | R | Sound | Projects the first equivalence of ∗4·87 using ∗3·26, then applies ∗4·85. |
| ∗5·62 | R | Sound | Uses the entire ∗4·7 backwards with explicit replacements. Adds ∗4·21, ∗4·22, ∗4·3, ∗4·31 and ∗4·85. |
| ∗5·63 | R | Sound | Replaces the locally proved disjunction congruence with ∗4·39. |
| ∗5·7 | R | Sound | Restores ∗4·74 under ¬r. Adds ∗4·21, ∗4·22 and ∗4·31. |
| ∗5·71 | R | Sound | Restores distribution and the elimination of q.r. Adds ∗4·21, ∗4·3, ∗4·31 and ∗4·39. |
| ∗5·74 | O | Sound | Combines the two ∗5·41 instances in the recorded direction and reverses the completed chain once. |
| ∗5·75 | R | Sound | Recovers the four lines using ∗5·6, ∗4·77 and Comp. No new unlisted numbered dependency. |

The new `exportEquiv` at `25775e17`, lines 1939–1943, is legitimate. ∗4·87 is a left-associated product of three equivalences. Two applications of ∗3·26 extract the first equivalence. Its use in ∗5·42 and ∗5·6 is historically ordered.

### What “new dependency” means here

The additional references in the tables compare local proof dependencies after opening helpers. Several additional references were already reached indirectly by the old proof.

For instance, ∗4·38 and ∗4·39 newly use ∗2·08 locally, but their old proofs already reached identity transitively.

There are also cases where the new proof genuinely reaches an additional proposition outside the old proof's entire dependency closure. Among the important ones are:

- ∗3·47 — ∗3·31.
- ∗4·72 — ∗3·21 and ∗4·21.
- ∗4·78 — ∗3·26 and ∗4·21.
- ∗5·16 — ∗3·33 and ∗3·47.
- ∗5·31 — ∗3·03, ∗3·26, ∗3·27 and ∗3·43.
- ∗5·54 — ∗4·11.
- ∗5·62 — all five additional references listed above.

These do not weaken the theorems. They qualify claims about following the printed demonstrations.

---

# 2. Do the revisions follow the print more closely?

**Generally yes. The claim should be made about the collection, with explicit exceptions.**

The strongest numerical evidence is that 27 of the 30 changes in dependency sets introduce at least one previously unused corrected-ledger citation, and none drops a previously used corrected-ledger citation.

That is a useful result. It measures agreement with an index, which is itself subject to corrections and omissions.

## 2.1 Cases where the route did not become closer

All the entries marked **P** in the tables retain their substantive old routes.

They are:

- **∗2:** all 31 except ·38.
- **∗3:** ·22, ·26 and ·43.
- **∗4:** ·71.
- **∗5:** ·55.

Their presentation often becomes much better. The printed line divisions can be important evidence even when the derivation remains unchanged.

I would distinguish ∗3·37 and ∗5·74 from those cases. Their revised order genuinely improves correspondence with the recorded demonstrations, without introducing a new substantive method.

Of the 30 changed dependency sets, three do not gain a corrected-ledger citation:

| Entry | My assessment |
|---|---|
| ∗3·24 | A genuine improvement on the project's recorded page evidence. The ledger lacks the second printed citation, ∗3·14. |
| ∗5·62 | More plausibly realizes the intended use of ∗4·7, but the short bracket cannot establish the intervening route. |
| ∗5·63 | Uses a more natural numbered replacement lemma. The record does not establish that PM intended ∗4·39 specifically. |

The last two should remain **Expanded**, with no claim to a uniquely recovered proof.

## 2.2 Cases needing particular qualification

### ∗4·32 — retain Reconstruction

`Solution.lean`, `CHAPTER-4.md`, `25775e17`.

This remains the clearest difference of substantive route.

The required step has the form

\[
(u\supset\sim v)\equiv(v\supset\sim u).
\]

The printed reference, ∗4·12, has the form

\[
(u\equiv\sim v)\equiv(v\equiv\sim u).
\]

The new proof establishes the former using ∗2·03 twice and joins the implications by `eqv`. That is a good derivation and restores much more of the recorded surrounding argument.

The check `transp_shapes_ne` is relevant. The mismatch is genuine at the level of direct instantiation.

I would change the docstring's description of “expanding” the ∗4·12 step to say explicitly that the reconstruction **substitutes an implication-level argument for the cited equivalence-level proposition**. Whether the authors intended shorthand or made a mistaken reference remains a page and historical question.

### ∗5·54 — keep the ledger decision and expose the difference

`Solution.lean`, `CHAPTER-5.md`, `25775e17`; `Research/SectionA/DependencyProposals.lean` and `ledger/corrections/CL-147-DEPENDENCY-INVESTIGATION.md`, `55e32c43`.

The revised proof uses the three principal cited results ∗4·73, ∗4·44 and ∗5·1. That is an improvement.

It nevertheless uses ∗2·16 twice and subsequently ∗2·54. The approved record retains ∗2·03 provisionally.

The investigation shows that the first transposition can use ∗2·03 directly, exploiting the expansion of equivalence as a negation. That route avoids ∗2·54. Both routes still require substantial supplied work.

I agree with retaining both derivations and the provisional ledger decision. I would keep the chapter's **Expanded** classification under its present broad convention, explicitly linking to the alternative. I would not describe the present numbered Lean proof as matching all the corrected citations.

### ∗5·16 — the record contradicts itself

`CHAPTER-5.md` and `Solution.lean`, `25775e17`.

The detailed new account of the restricted hypothesis and the three intermediate lines is correct against the Lean proof.

A later note still says that ∗5·16 establishes both \(p\) and \(\sim p\) and then applies ∗2·65. That describes the old proof. The new proof does not use ∗2·65.

**Correct that note.**

The ledger's ∗2·04 is also absent from the new local proof. The chapter explains the actual use of the product form of syllogism, Fact and product exchange. The precise interpretation of the omitted or abbreviated printed instruction should remain open pending examination of the page.

### ∗5·17 and ∗5·18 — distinguish the proposed reading from the old route

`CHAPTER-5.md`, `25775e17`.

The identification of Transp with ∗4·12 at ∗5·17 is mathematically intelligible. Reversing ∗4·63 gives the needed equivalence to which ∗4·12 applies. The final reversal yields the recorded direction.

The ledger has ∗2·03. The page abbreviation needs independent adjudication. I agree with the chapter's qualification that its reading is provisional.

The note on ∗5·18 still says that ∗5·17 itself uses a different proof. This conflicts with the revised classification and explanation of ∗5·17. Update the note to identify the outstanding Transp uncertainty.

### ∗5·31 and ∗5·75 — Comp versus Comm

`CHAPTER-5.md`, `Solution.lean`, `25775e17`; corrected ledger, `55e32c43`.

The project's distinction is convincing. ∗3·43 is Comp, and the proofs actually require combination under a common hypothesis. ∗2·04 is Comm.

I support the selected proofs. The continued presence of ∗2·04 in the comparison column should be explained as the index reading. It does not describe the Lean applications.

### ∗5·71 — conflicting references

`VOLUME-I-TRACKER.md`, `CHAPTER-5.md`, `Solution.lean`, `25775e17`; ledger, `55e32c43`.

The tracker's facsimile comparison lists ∗2·51. The corrected ledger, chapter report and revised proof give ∗4·51.

The revised proof explicitly uses the reverse direction of ∗4·51 after ∗4·62 to establish the negation of \(q.r\). This is mathematically apt.

**Resolve the discrepancy in the record.** I have not seen the page and cannot determine from these files alone whether the tracker contains a transcription mistake or the later reading silently corrects one.

## 2.3 Other qualifications worth retaining

The records already identify most of these adequately.

- **∗2·38:** analogy permits a plausible reconstruction without determining a unique proof.
- **∗2·52:** the formal consequence of the chosen reading is clear. The origin and authority of the disputed printed mark remain a separate matter.
- **∗3·44 and ∗3·47:** the supplied product conversions matter. Both Expanded classifications are justified.
- **∗3·45:** the Transp identification is well supported. The exact scope of the closing Id remains a reasonable question for the page.
- **∗4·38 and ∗4·39:** the `middleFactors` construction is a proposed expansion of the citation list.
- **∗4·72 and ∗4·78:** symmetry, replacement and reassociation are supplied steps. The proofs explain their necessity for these implementations.
- **∗5·15, ·23, ·33, ·36, ·42, ·44, ·6, ·7 and ·71:** the expansions are reasonable, but their precise intermediate sequences cannot all be recovered from short citation lists.

The old comparisons in `SECTION-A-COLLATION.md` and `VOLUME-I-TRACKER.md` should be dated or clearly identified as comparisons of earlier proofs. For example, the collation still describes ∗4·2 as using ∗3·03. The current proof uses ∗3·2.

### Suggested wording for the plan

> The revisions preserve all 189 numbered statements. Of the 67 changed proofs, 30 change their sets of numbered dependencies. Twenty-seven of those gain citations from the corrected ledger, and none loses a previously used ledger citation. Several others clarify printed line divisions or the order of the demonstration. The proposed expansions and remaining differences are recorded in the chapter reports. Independent historical review remains open.

---

# 3. The 24 routes and the ledger note

## 3.1 Do 24 different routes become one?

**Yes, as a count of the project's classifications.**

I counted the individual rows of `CHAPTER-3.md`, `CHAPTER-4.md` and `CHAPTER-5.md` at main and PR 243.

| Chapter | Main Reconstruction | PR 243 Reconstruction |
|---|---:|---:|
| ∗3 | 4 | 0 |
| ∗4 | 7 | 1 |
| ∗5 | 13 | 0 |
| **Total** | **24** | **1** |

The remaining entry is **∗4·32**.

The revised classification totals for the 121 entries in those three reports are:

| Chapter | Cited | Expanded | Variant | Reconstruction |
|---|---:|---:|---:|---:|
| ∗3 | 11 | 5 | 9 | 0 |
| ∗4 | 44 | 12 | 1 | 1 |
| ∗5 | 13 | 25 | 0 | 0 |
| **Total** | **68** | **42** | **10** | **1** |

The pilot ∗3·03 is separate.

There is an important qualification. **Three of the 23 removals from Reconstruction result from reclassification of unchanged proofs.**

| Entry | Revised classification | Basis |
|---|---|---|
| ∗4·73 | Cited | Simp read as ∗2·02. |
| ∗5·3 | Expanded | Recognizes the supplied identity and the roles of Simp and Comp. |
| ∗5·35 | Cited | Comp read as ∗3·43. |

I checked those three proof bodies against main specifically to verify the count.

So the plan should say that 24 entries **classified as different routes** become one under the revised assessment. It should not imply that 23 different demonstrations were all replaced, or that only one historically uncertain demonstration remains.

These categories are the Section A chapter classifications. The figure cannot be interpreted as a count under the later five-class fidelity standard without a separate assessment.

## 3.2 Is `ledger/ledger-m1.md` wrong on ∗3·22?

**Its current instruction is superseded. Its explanation of the formulas is useful and should be preserved.**

I checked `ledger/ledger-m1.md` at both `25775e17` and `55e32c43`, and the PR 180 correction record.

The Markdown says to retain ∗2·03 as imported metadata. The approved correction in `CORRECTIONS.csv` changes the operative dependency to ∗2·17.

Taking \(A=p.q\) and \(B=q.p\), the recorded printed line is

\[
\sim B\supset\sim A.
\]

The required conclusion is \(A\supset B\). The single transposition giving that conclusion is ∗2·17. The application of ∗2·03 gives \(A\supset\sim\sim B\), requiring a further inference.

The Lean evidence in `DependencyProposals.lean` establishes precisely the distinction. I take the reading of the printed line from the recorded examination by Spook.

I recommend replacing the current instruction with:

> PM-MATS supplied ∗2·03. The approved correction uses ∗2·17 for the final Transp step, on the evidence of printed line (1). The original ∗2·03 annotation is retained in the correction history.

That preserves the original evidence and makes the operative dependency unambiguous.

---

# 4. Merge recommendation

**Yes. My recommendation for both groups stands.**

| Group | Recommendation |
|---|---|
| #14–107, excluding the separately listed four | Merge as provisional work. |
| #81–84, #111, #113, #123, #125 | Merge as provisional work, retaining the alternatives and checks. |

**No numbered proof among the 67 requires mathematical correction before merging.**

I would include the following record corrections in the integration:

1. Qualify the claim that all changed proofs follow the print more closely.
2. Update the Section A classification totals and distinguish the three reclassifications.
3. Correct the operative ∗3·22 ledger instruction.
4. Remove the obsolete accounts of ∗5·16 and ·17 in `CHAPTER-5.md`.
5. Flag the ∗5·71 citation disagreement and retain the explicit qualifications at ∗4·32 and ∗5·54.
6. Date the earlier collation and tracker comparisons so that their descriptions of old Lean proofs remain intelligible.

The existing requirement for the complete checks on the integrated commit stands.

## What I did and did not verify

**I read all 67 proof pairs. None was omitted.** I also examined the relevant derived rules, the new helpers, the chapter classifications, the pertinent correction evidence, and the three unchanged proofs whose classifications affected the count of 24.

I checked reference sets and their transitive closure from source. I did not extract the elaborated kernel terms.

I did not run Lean, Lake, the comparator, CI, the merge scripts or `wording.py`. I did not inspect the final joined tree or the underlying page images. I did not reopen the remainder of the older base or ∗37.

Nothing was changed, pushed, merged, commented on or published.

The mathematical recommendation is therefore positive for provisional integration. Historical verification remains open in the specific respects identified above. This is my review for Jack, not an approval on Jack's behalf.
