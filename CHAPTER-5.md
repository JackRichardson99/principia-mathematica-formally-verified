# ∗5 · Miscellaneous propositions

**Volume I, Section A · Chapter report · 18 December 2026 · Status: partial first-edition collation · independent review pending**

All 38 theorem entries of ∗5 (pp. 128–131) now have Lean derivations in the elementary calculus. With ∗1–∗4, Section A, the theory of deduction, stands at **189 of 189 theorem entries (100%)**. ∗5 has no definitions of its own.

## What was and was not checked

- **Machine verification.** `bash verify.sh` passed locally on `leanprover/lean4:v4.35.0`. Lean, Nanoda and Con-Ron accepted all 191 theorem targets and six definitions, every ∗5 result reports no axioms, and both changed-conclusion controls were rejected. Consult the GitHub Actions run for this revision as the evidence of record.
- **Statements.** Each statement is the ledger's `statement_pm` with scope dots replaced by grouping, as in ∗3 and ∗4. In ∗5·53 the triple disjunction is grouped to the left, following ∗2·33, and the triple product follows ∗4·34. The ledger's `lean_statement` column records each statement.
- **Proofs.** The initial reconstruction used the ledger and PM-MATS index. The [subsequent facsimile review](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d9d47e5f597d5d269e31acf090415df140668f0c/VOLUME-I-TRACKER.md#chapters-4-and-5-facsimile-review) compared eighteen priority routes on pp. 129–131. The revised ∗5·31 and ∗5·75 read Comp as composition (∗3·43, p. 115). Comm denotes ∗2·04 on p. 103. The table retains the original index categories for comparison. Numerical disagreement with the index alone does not establish a departure from the printed proof.

## Citation corrections on page 129 · 1 January 2027

The [1910 transcription](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151) cites ∗2·51 at ∗5·11 and ∗2·52 at ∗5·12. The [1912 errata, vol. II, p. viii](https://www.gutenberg.org/files/78255/78255-src/78255-src.htm#Page_viii) redirect these to ∗2·5 and ∗2·51 respectively. The table below already uses the corrected references. At ∗5·12 the old citation works only with the shorter reading of ∗2·52 if we hold the indicated application of ∗2·54 fixed. See [E-002 and the controlled comparison](Research/SectionA/Errata1912/README.md).

## Change to the negative control

`verify.sh` used to restate ∗2·86 as p ⊃ p and check that the comparator rejects it. ∗5·41 depends on ∗2·86, so that mutated solution no longer compiled. The control now restates whichever theorem is last in `Challenge.lean`, found when the script runs. Nothing can depend on the last theorem, so the control keeps working as chapters are added. For this revision it is ∗5·75.

## Derived rules

The rules of [CHAPTER-4.md](CHAPTER-4.md) are reused. ∗5 adds six, again proved and not assumed, none a comparator target.

| Rule | What it does | Built from |
| --- | --- | --- |
| `etrans`, `esymm` | chain two equivalences; turn one round | ∗4·22, ∗4·21 |
| `conjCongr` | replace both factors of a product by equivalents | ∗3·47 each way |
| `cases` | from a ⊃ c and b ⊃ c, infer a ∨ b ⊃ c | ∗3·03 and ∗3·44 |
| `chain` | Syll under a hypothesis | ∗2·83 |
| `mpUnder` | detachment under a hypothesis | ∗2·77 |

## How to read the classifications

The categories and the meaning of **cited** are those of [CHAPTER-4.md](CHAPTER-4.md). **Variant** marks a proof that uses an equivalent form of a printed citation. **Reconstruction** marks a different route. Every entry now has a proposed reading using the printed citations. These classifications await independent review.

## Proposition register

Pages are 1910. *Lean references* include the numbered propositions behind each derived rule a proof uses. ∗1·01, ∗1·11, ∗3·01 and ∗4·01 are left out of both reference columns. The column is computed by `scripts/lean_refs.py`, and `Tests/test_lean_refs.py` fails if it drifts from the proofs.

| Entry | Page | Name | Printed statement | Lean references | Printed citations (PM-MATS) | Classification |
| --- | ---: | --- | --- | --- | --- | --- |
| ∗5·1 | 129 |  | `⊢: p.q .⊃. p≡q` | ∗2·05, ∗3·03, ∗3·22, ∗3·4, ∗3·43 | ∗3·22, ∗3·4 | Cited |
| ∗5·11 | 129 |  | `⊢: p⊃q .∨. ∼p⊃q` | ∗2·5, ∗2·54 | ∗2·5, ∗2·54 | Cited |
| ∗5·12 | 129 |  | `⊢: p⊃q .∨. p⊃∼q` | ∗2·51, ∗2·54 | ∗2·51, ∗2·54 | Cited |
| ∗5·13 | 129 |  | `⊢: p⊃q .∨. q⊃p` | ∗2·521, ∗2·54 | ∗2·521 | Expanded (∗2·54 turns ∗2·521 into the disjunction) |
| ∗5·14 | 129 |  | `⊢: p⊃q .∨. q⊃r` | ∗2·02, ∗2·05, ∗2·16, ∗2·21, ∗2·54 | ∗2·02, ∗2·03, ∗2·21 | Expanded (Transp as ∗2·16, ∗2·54 supplies the closing disjunction) |
| ∗5·15 | 129 |  | `⊢: p≡q .∨. p≡∼q` | ∗1·4, ∗2·05, ∗2·54, ∗3·03, ∗3·26, ∗3·27, ∗4·12, ∗4·41, ∗4·61, ∗5·1 | ∗2·54, ∗4·12, ∗4·41, ∗4·61, ∗5·1 | Expanded (Perm aligns both lines for ∗4·41 and restores the conclusion) |
| ∗5·16 | 129 |  | `⊢. ∼(p≡q . p≡∼q)` | ∗2·01, ∗2·05, ∗2·08, ∗3·03, ∗3·22, ∗3·26, ∗3·27, ∗3·3, ∗3·33, ∗3·43, ∗3·47, ∗4·51, ∗4·65, ∗4·82 | ∗2·01, ∗2·04, ∗2·05, ∗2·08, ∗3·26, ∗3·27, ∗3·3, ∗4·51, ∗4·65, ∗4·82 | Expanded (Fact lifts the projections, ∗3·22 aligns line 3, ∗4·51 closes the outer product) |
| ∗5·17 | 129 |  | `⊢: p∨q . ∼(p.q) .≡. p≡∼q` | ∗3·03, ∗3·26, ∗4·12, ∗4·21, ∗4·22, ∗4·31, ∗4·38, ∗4·63, ∗4·64 | ∗2·03, ∗4·21, ∗4·38, ∗4·63, ∗4·64 | Expanded (∗4·31 supplied in line 1, Transp read as ∗4·12) |
| ∗5·18 | 130 |  | `⊢: p≡q .≡. ∼(p≡∼q)` | ∗3·03, ∗3·26, ∗5·15, ∗5·16, ∗5·17 | ∗5·15, ∗5·16, ∗5·17 | Cited |
| ∗5·19 | 130 |  | `⊢. ∼(p≡∼p)` | ∗3·26, ∗4·2, ∗5·18 | ∗4·2, ∗5·18 | Cited |
| ∗5·21 | 130 |  | `⊢: ∼p . ∼q .⊃. p≡q` | ∗2·05, ∗3·27, ∗4·11, ∗5·1 | ∗4·11, ∗5·1 | Cited |
| ∗5·22 | 130 |  | `⊢:. ∼(p≡q) .≡: p.∼q .∨. q.∼p` | ∗3·03, ∗4·22, ∗4·39, ∗4·51, ∗4·61 | ∗4·39, ∗4·51, ∗4·61 | Cited |
| ∗5·23 | 130 |  | `⊢:. p≡q .≡: p.q .∨. ∼p.∼q` | ∗3·03, ∗3·26, ∗4·13, ∗4·21, ∗4·22, ∗4·3, ∗4·36, ∗4·39, ∗5·18, ∗5·22 | ∗4·13, ∗4·36, ∗5·18, ∗5·22 | Expanded (commute to use ∗4·36, combine by ∗4·39) |
| ∗5·24 | 130 |  | `⊢:. ∼(p.q .∨. ∼p.∼q) .≡: p.∼q .∨. q.∼p` | ∗3·03, ∗3·26, ∗4·11, ∗4·21, ∗4·22, ∗5·22, ∗5·23 | ∗5·22, ∗5·23 | Expanded (∗4·11 negates both sides of ∗5·23) |
| ∗5·25 | 130 |  | `⊢:. p∨q .≡: p⊃q .⊃. q` | ∗2·62, ∗2·68, ∗3·03 | ∗2·62, ∗2·68 | Cited |
| ∗5·3 | 130 |  | `⊢:. p.q .⊃. r :≡: p.q .⊃. p.r` | ∗2·02, ∗2·05, ∗2·08, ∗3·03, ∗3·26, ∗3·27, ∗3·43 | ∗2·02, ∗2·04, ∗2·05 | Expanded (Id holds the given implication fixed alongside Simp) |
| ∗5·31 | 130 |  | `⊢:. r . p⊃q :⊃: p .⊃. q.r` | ∗2·02, ∗2·05, ∗3·03, ∗3·26, ∗3·27, ∗3·43 | ∗2·02, ∗2·04 | Expanded (Simp projections and Syll supply both inputs to Comp) |
| ∗5·32 | 130 |  | `⊢:. p .⊃. q≡r :≡: p.q .≡. p.r` | ∗3·03, ∗3·26, ∗3·3, ∗3·31, ∗4·21, ∗4·22, ∗4·38, ∗4·76, ∗5·3 | ∗3·3, ∗3·31, ∗4·76, ∗5·3 | Expanded (∗4·38 combines the two converted factors) |
| ∗5·33 | 130 |  | `⊢:. p . q⊃r .≡: p : p.q .⊃. r` | ∗2·02, ∗2·05, ∗3·03, ∗3·26, ∗3·43, ∗4·22, ∗4·3, ∗4·73, ∗4·84, ∗5·32 | ∗4·73, ∗4·84, ∗5·32 | Expanded (commute q.p after ∗4·73) |
| ∗5·35 | 130 |  | `⊢:. p⊃q . p⊃r .⊃: p .⊃. q≡r` | ∗2·05, ∗3·43, ∗5·1 | ∗2·04, ∗5·1 | Cited (Comp is ∗3·43) |
| ∗5·36 | 130 |  | `⊢: p . p≡q .≡. q . p≡q` | ∗2·02, ∗2·05, ∗2·08, ∗3·03, ∗3·26, ∗3·27, ∗3·35, ∗3·43, ∗4·2, ∗4·38 | ∗3·35, ∗4·38 | Expanded (∗4·2 preserves the common factor under ∗4·38, Ass detaches both ways) |
| ∗5·4 | 130 |  | `⊢:. p .⊃. p⊃q :≡. p⊃q` | ∗2·02, ∗2·43, ∗3·03 | ∗2·02, ∗2·43 | Cited |
| ∗5·41 | 130 |  | `⊢:. p⊃q .⊃. p⊃r :≡: p .⊃. q⊃r` | ∗2·77, ∗2·86, ∗3·03 | ∗2·77, ∗2·86 | Cited |
| ∗5·42 | 130 |  | `⊢:: p .⊃. q⊃r :≡:. p .⊃: q .⊃. p.r` | ∗3·03, ∗3·26, ∗4·21, ∗4·22, ∗4·87, ∗5·3 | ∗4·87, ∗5·3 | Expanded (project the first link of ∗4·87 twice by ∗3·26) |
| ∗5·44 | 130 |  | `⊢:: p⊃q .⊃:. p⊃r .≡: p .⊃. q.r` | ∗2·05, ∗3·03, ∗3·26, ∗3·27, ∗4·76, ∗5·3, ∗5·32 | ∗4·76, ∗5·3, ∗5·32 | Expanded (project C before reversing ∗4·76) |
| ∗5·5 | 130 |  | `⊢:. p .⊃: p⊃q .≡. q` | ∗2·02, ∗3·03, ∗3·3, ∗3·35, ∗3·43 | ∗2·02, ∗3·3, ∗3·35 | Cited |
| ∗5·501 | 130 |  | `⊢:. p .⊃: q .≡. p≡q` | ∗2·05, ∗2·08, ∗3·03, ∗3·26, ∗3·3, ∗3·35, ∗3·43, ∗3·47, ∗5·1 | ∗3·3, ∗3·35, ∗5·1 | Expanded (Simp before ∗3·35) |
| ∗5·53 | 130 |  | `⊢:. p∨q∨r .⊃. s :≡: p⊃s . q⊃s . r⊃s` | ∗3·03, ∗3·26, ∗3·27, ∗3·47, ∗4·2, ∗4·21, ∗4·22, ∗4·77 | ∗4·77 | Expanded (replacement inside the product spelled out) |
| ∗5·54 | 130 |  | `⊢:. p.q .≡. p :∨: p.q .≡. q` | ∗1·3, ∗2·05, ∗2·16, ∗2·54, ∗3·03, ∗3·22, ∗3·26, ∗3·27, ∗3·43, ∗4·11, ∗4·21, ∗4·44, ∗4·73, ∗5·1 | ∗2·03, ∗4·44, ∗4·73, ∗5·1 | Expanded (Transp via ∗2·16 and ∗4·11) |
| ∗5·55 | 130 |  | `⊢:. p∨q .≡. p :∨: p∨q .≡. q` | ∗1·3, ∗1·4, ∗1·6, ∗2·02, ∗2·05, ∗2·08, ∗2·38, ∗2·54, ∗3·03, ∗3·26, ∗3·43, ∗4·21, ∗4·22, ∗4·31, ∗4·74, ∗5·1 | ∗1·3, ∗4·74, ∗5·1 | Expanded (∗2·54, ∗4·21, ∗4·22 and ∗4·31 adjust the cases) |
| ∗5·6 | 130 |  | `⊢:. p.∼q .⊃. r :≡: p .⊃. q∨r` | ∗3·03, ∗3·26, ∗4·22, ∗4·64, ∗4·85, ∗4·87 | ∗4·64, ∗4·85, ∗4·87 | Expanded (project the first link of ∗4·87 twice by ∗3·26) |
| ∗5·61 | 130 |  | `⊢: p∨q . ∼q .≡. p.∼q` | ∗2·02, ∗2·05, ∗2·08, ∗3·03, ∗3·26, ∗3·43, ∗4·21, ∗4·22, ∗4·3, ∗4·31, ∗4·74, ∗5·32 | ∗4·74, ∗5·32 | Expanded (∗4·22, ∗4·31 and ∗4·3 adjust and reorder) |
| ∗5·62 | 130 |  | `⊢:. p.q .∨. ∼q :≡. p∨∼q` | ∗3·03, ∗3·26, ∗4·21, ∗4·22, ∗4·3, ∗4·31, ∗4·7, ∗4·85 | ∗4·7 | Expanded (exchange factors under q ⊃ and commute the outer sums) |
| ∗5·63 | 131 |  | `⊢:. p∨q .≡: p .∨. ∼p.q` | ∗3·03, ∗3·26, ∗4·13, ∗4·2, ∗4·21, ∗4·22, ∗4·3, ∗4·31, ∗4·39, ∗5·62 | ∗5·62 | Expanded (∗4·39 lifts product exchange and double negation) |
| ∗5·7 | 131 |  | `⊢:. p∨r .≡. q∨r :≡: r .∨. p≡q` | ∗1·3, ∗2·02, ∗2·05, ∗2·54, ∗3·03, ∗3·26, ∗3·27, ∗3·3, ∗3·43, ∗3·44, ∗4·21, ∗4·22, ∗4·31, ∗4·37, ∗4·74, ∗5·1 | ∗1·3, ∗4·37, ∗4·74, ∗5·1 | Expanded (commute and chain under ∼r) |
| ∗5·71 | 131 |  | `⊢:. q⊃∼r .⊃: p∨q . r .≡. p.r` | ∗2·02, ∗2·05, ∗3·03, ∗3·26, ∗3·27, ∗3·43, ∗4·21, ∗4·22, ∗4·3, ∗4·31, ∗4·39, ∗4·4, ∗4·51, ∗4·62, ∗4·74 | ∗4·22, ∗4·4, ∗4·51, ∗4·62, ∗4·74 | Expanded (commute factors and sums to match the numbered lines) |
| ∗5·74 | 131 |  | `⊢:. p .⊃. q≡r :≡: p⊃q .≡. p⊃r` | ∗3·03, ∗3·26, ∗4·21, ∗4·22, ∗4·38, ∗4·76, ∗5·41 | ∗4·22, ∗4·38, ∗4·76, ∗5·41 | Cited |
| ∗5·75 | 131 |  | `⊢:. r⊃∼q : p .≡. q∨r :⊃: p.∼q .≡. r` | ∗2·05, ∗3·03, ∗3·26, ∗3·27, ∗3·43, ∗4·77, ∗5·6 | ∗2·04, ∗3·26, ∗3·27, ∗4·77, ∗5·6 | Expanded (explicit projections in lines 1 and 2, Comp as ∗3·43) |

**Summary.** 13 cited, 25 expanded, 0 variant, 0 reconstruction. These counts describe this branch only.

**∗5·14 on [p. 129](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151).** The bracket names Simp, Transp and ∗2·21. [Page 103](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/125) groups four formulas under Transp, including ∗2·16. Simp gives q ⊃ (p ⊃ q), so ∗2·16 gives ∼(p ⊃ q) ⊃ ∼q. Chain with ∗2·21 and use ∗2·54 to form the disjunction. The index lists ∗2·03, which requires an explicitly negated consequent. The Lean proof is unchanged.

**∗5·23 on [p. 130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152).** Applying ∗5·22 at p,∼q after ∗5·18 gives p.∼∼q ∨ ∼q.∼p. Since ∗4·36 acts on the first factor, commute p.∼∼q to ∼∼q.p, use ∗4·13 backwards with ∗4·36 and commute q.p back to p.q. Commute the second product separately. Lean supplies ∗4·39 to combine the results. The bracket leaves these commutations and the combination implicit.

**∗5·44 and ∗5·54 on [p. 130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152).** Both brackets list citations without intermediate lines. These are proposed expansions.

- For ∗5·44 let H = p ⊃ q, B = p ⊃ r and C = p ⊃ q.r. By ∗4·76, H.B ≡ C. Applying ∗5·3 to the forward direction gives H.B ⊃ H.C. For the converse, ∗3·27 gives H.C ⊃ C and ∗4·76 backwards gives C ⊃ H.B. Syll composes these without a separate use of Fact or Id. Now ∗5·32 backwards gives H ⊃ (B ≡ C).
- For ∗5·54 let M = p.q and A = (M ≡ p). Symmetry after ∗4·73 gives q ⊃ A. Commuting M, adding q and reversing ∗4·44 gives M ⊃ q. Transposing both implications gives ∼A ⊃ ∼q and ∼q ⊃ ∼M. Under ∼A use ∗5·1 on ∼M and ∼q, then ∗4·11 backwards to get M ≡ q. Finally ∗2·54 yields the disjunction. The ledger keeps ∗2·03 provisionally, and this proof does not use it: it uses ∗2·16 twice and then ∗2·54. A second derivation, `route554_by_2_03` in `Research/SectionA/DependencyProposals.lean`, takes ∗2·03 at the first transposition and needs no ∗2·54. The bracket does not decide between them, so the numbered proof does not match all the citations in the ledger.

**∗5·36 on [p. 130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152).** The bracket gives Ass and ∗4·38. One possible expansion puts H = (p ≡ q), A = p.H and B = q.H. Under H, combine H with H ≡ H by ∗4·2 and Comp. Then ∗4·38 gives A ≡ B under H. Since A supplies H, it supplies A ⊃ B. Ass applied to A.(A ⊃ B) yields B. The reverse direction uses B to supply H. All intermediate steps are supplied for review.

**∗5·7 and ∗5·71 on [p. 131](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153).** In ∗5·7, ∗4·74 under ∼r gives p ≡ r∨p and q ≡ r∨q. Commute the sums and chain through the hypothesis. For ∗5·71, line (1) distributes r over p∨q, then moves r to the right in each product. In line (2), ∗4·62 and ∗4·51 give ∼(q.r). Applying ∗4·74 gives p.r ≡ q.r ∨ p.r. Lean supplies symmetry and commutation before chaining the two lines with ∗4·22.

**∗5·75 on [p. 131](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153).** Under Hp, line (1) extracts p ⊃ q∨r by ∗3·27 then ∗3·26 before applying ∗5·6 backwards. Line (2) extracts q∨r ⊃ p, uses ∗4·77 backwards and projects r ⊃ p. Line (3) is the left factor of Hp. For (4), Comp first pairs (2) and (3) under Hp, then combines their consequents under r. The final Comp pairs (1) and (4). These uses agree with the name on [p. 115](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/137). The extra projections explain the expanded classification. The comparison column preserves ∗2·04.

**∗5·15 on [p. 129](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151).** Write E for p ≡ ∼q. Lines (1) and (2) give (p ⊃ q) ∨ E and (q ⊃ p) ∨ E. Only line (2) requires ∗4·12. The printed last step cites ∗4·41, whose common disjunct is on the left. Lean supplies two permutations before applying its reverse implication, then one more to put p ≡ q first. This expansion preserves both numbered lines.

**∗5·16 on [p. 129](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151).** Lines (1) and (2) assume (p ≡ q).(p ⊃ ∼q). Their conclusions are ∼p and ∼q. In (2) the product form of Syll is ∗3·33 and Abs is ∗2·01. Line (3) combines them in print order. Lean supplies ∗3·22 before applying ∗4·65 at q,p in reverse. Exp and Id expose the disjunction of the negated implications. The reverse of ∗4·51 first negates the inner equivalence and then discharges the outer product. This second use spells out the final inference.

**∗5·17 on [p. 129](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151).** Line (1) needs p∨q ≡ (∼q ⊃ p). Reversing ∗4·64 at q,p gives q∨p on the left, so Lean supplies ∗4·31. In line (2), put M = p.q and X = (p ⊃ ∼q). Reverse ∗4·63 to get M ≡ ∼X. [∗4·12](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/144) gives X ≡ ∼M, which reverses to the printed ∼M ≡ X. This reading of Transp is provisional. ∗4·38 pairs the two lines and ∗4·21 reverses the inner equivalence.

**Reading [p. 130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152).** For ∗5·18 let A = (p ≡ q) and B = (p ≡ ∼q). The two preceding results ∗5·15 and ∗5·16 supply A∨B and ∼(A.B). Conjoin them by ∗3·03 and use the forward implication of ∗5·17 at A,B. This follows the printed substitution. ∗5·17 now follows its two printed lines as well; what stays open there is whether Transp means ∗4·12, as its proof takes it, or ∗2·03, as the index has it.

[Page 115](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/137) names ∗3·43 Comp. In ∗5·35 this gives p ⊃ q.r and ∗5·1 carries q.r to q ≡ r. The ∗2·04 references in the comparison column are the reading of the index. The Lean proofs do not use ∗2·04 there. The supplied Id in ∗5·3 and intermediate derivation of p ⊃ r in ∗5·31 are counted as expansions.

## Notes on particular entries

- **∗5·74, direction of the chain.** On [p. 131](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm#Page_131), line (1) applies ∗5·41 to p,q,r and p,r,q. The two implications between p ⊃ q and p ⊃ r form the left side after ∗4·38. On the right, ∗4·76 combines p ⊃ (q ⊃ r) and p ⊃ (r ⊃ q) into p ⊃ (q ≡ r). The demonstration thus reaches the reverse of the displayed equivalence. Lean now uses ∗4·21 once at the end. This is an explicit orientation adjustment. The proof retains its cited dependencies.

- **∗5·71, scope of Hp.** The [p. 131 proof](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153) assumes q ⊃ ∼r to discard q.r. The separate check `condition_571` gives the exact condition for the conclusion, q.r ⊃ p.r. After distribution and exchange, ∗4·86 and ∗4·21 put the equality in the order required by ∗4·72. If p, q and r are all true, the conclusion holds while Hp fails. If only p is false, the conclusion fails. Thus reversing the printed implication or deleting Hp entirely would both be invalid. No new numbered claim.

- **∗5·62–63.** The [p. 130 bracket](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) swaps the arguments of ∗4·7. After commuting the outer sum, the left side of ∗5·62 is q ⊃ p.q. Exchange the factors under the implication, reverse the cited equivalence to reach q ⊃ p, then commute back. The [p. 131 bracket](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153) replaces p by q and q by ∼p simultaneously. Both sums in this instance end in ∼∼p. Lean records the unaltered instance before ∗4·39 lifts the adjustments. The brackets omit the intervening steps, so both entries remain Expanded.

- **∗5·54–55, modern check.** The [1910 brackets on p. 130](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) give different routes. Keep both numbered proofs. In `cross_554`, symmetry and ∗4·71–72 identify (p.q ≡ p) and (p∨q ≡ q) through the same implication p ⊃ q. Interchanging p and q and commuting both connectives gives the other pair. In `cross_555`, ∗4·39 transports the alternatives of ∗5·54, then Perm restores the order in ∗5·55. At p false and q true the product equals p and the sum equals q. Comparing first alternatives directly would fail although both whole disjunctions hold. This check adds no historical dependency or numbered result.

- **∗5·16 and ∗5·19.** Both state an impossibility. ∗5·16 is proved from the restricted hypothesis (p ≡ q).(p ⊃ ∼q), which gives ∼p and ∼q, and then by ∗4·65 and ∗4·51, as set out above. (Corrected 30 December 2026: this note described the earlier proof, which reached p and ∼p and used ∗2·65. How the index reference ∗2·04 is to be understood stays open until the page is examined.)
- **∗5·53.** The printed `p∨q∨r` is read as (p ∨ q) ∨ r by ∗2·33, and `p⊃s . q⊃s . r⊃s` as the triple product of ∗4·34. The [p. 130 transcription](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/152) uses the conventions on [p. 110](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/132) and [p. 124](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/146). The Lean check accepts both left groupings by definition and rejects each right grouping separately as a literal match. Associativity still relates the trees. Independent image review remains open.
- **∗5·75.** Its statement has two scope levels (`:` and `:⊃:`). It is read as (r ⊃ ∼q) . (p ≡ q ∨ r), all implying p.∼q ≡ r. In [line (4)](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153), the first Comp pairs implications under Hp and the second pairs their consequents under r. [Page 103](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/125) names ∗2·04 Comm. The modern check `scope_575` fixes p ≡ q∨r and proves (r ⊃ ∼q) ≡ (p.∼q ≡ r). Only the forward direction uses ∗5·75. For the converse, project r ⊃ p.∼q and then ∼q. This argument checks the roles of the premises and adds no numbered result.

## Follow-up

- [ ] Collate pp. 128–131 of the 1910 edition and the matching pages of the second edition, starting with the readings of ∗5·14 and ∗5·23.
- [ ] Reconstruct the printed routes, which run through ∗4·74, ∗4·77, ∗4·87 and earlier ∗5 results.
- [ ] Independent review. The chapter is tracked in [issue #7](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/7).

**AI assistance.** Claude (Claude Code) wrote the proofs, the derived rules and this report at Jack Richardson's request.
