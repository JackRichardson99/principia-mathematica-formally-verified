# ∗4 · Equivalence and formal rules

**Volume I, Section A · Chapter report · 18 December 2026 · Status: partial first-edition collation · independent review pending**

All 58 theorem entries of ∗4 (pp. 120–127) now have Lean derivations in the elementary calculus, and its three definitions, ∗4·01 (equivalence), ∗4·02 (p ≡ q ≡ r) and ∗4·34 (p.q.r), are compared as definitions. With ∗2 and ∗3, Section A stands at **151 of 189 theorem entries (79.89%)**. The 38 that remained, all in ∗5, are covered in [CHAPTER-5.md](CHAPTER-5.md).

## What was and was not checked

- **Machine verification.** `bash verify.sh` passed locally on `leanprover/lean4:v4.35.0`. Lean, Nanoda and Con-Ron accepted all 153 theorem targets and six definitions, every ∗4 result reports no axioms, and both changed-conclusion controls were rejected. Consult the GitHub Actions run for this revision as the evidence of record.
- **Statements.** Each statement is the ledger's `statement_pm` with scope dots replaced by grouping. `PM_4_01 p q` stands for p ≡ q and `PM_3_01 p q` for p.q, so the comparator checks the defined forms. The ledger's `lean_statement` column matches `Challenge.lean` for all 58.
- **Proofs.** The initial reconstruction used the ledger and PM-MATS index. The [subsequent facsimile review](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/d9d47e5f597d5d269e31acf090415df140668f0c/VOLUME-I-TRACKER.md#chapters-4-and-5-facsimile-review) compared eight priority routes on pp. 123–124 and 126–127. The revised ∗4·32 follows the transitivity note on p. 123. It does not use the printed ∗4·12. It substitutes an argument about implications, ∗2·03 in both directions, for that proposition about equivalences. The table retains the original index categories for comparison. Numerical disagreement with the index alone does not establish a departure from the printed proof.

## Derived rules

∗4 is where Whitehead and Russell begin to use equivalences as rules: an asserted p ≡ q is read as either implication, two implications are combined into an equivalence, and one side of an equivalence is replaced by the other inside a larger formula. The authors apply these steps without numbering them. The Lean files name them once, in `namespace Principia.Rule`, so each ∗4 proof can be read as a short chain.

| Rule | What it does | Built from |
| --- | --- | --- |
| `syll` | from a ⊃ b and b ⊃ c, infer a ⊃ c | ∗2·05 and ∗1·11 |
| `lift` | from a, infer h ⊃ a | ∗2·02 |
| `comp` | from h ⊃ a and h ⊃ b, infer h ⊃ a.b | ∗3·03 and ∗3·43 |
| `fact` | from a ⊃ c and b ⊃ d, infer a.b ⊃ c.d | ∗3·03 and ∗3·47 |
| `middleFactors` | regroup (a.b).(c.d) as (a.c).(b.d) | ∗4·32, ∗3·22, Id, `fact`, `syll`, `mp_of`, `mpr_of` |
| `eqv` | from a ⊃ b and b ⊃ a, infer a ≡ b | ∗3·03 and ∗4·01 |
| `mp_of`, `mpr_of`, `mpe` | read a ≡ b as a ⊃ b or b ⊃ a; detach | ∗3·26, ∗3·27 |
| `impCongr`, `disjCongr` | replace the parts of an implication or a disjunction | ∗2·05, ∗2·06, ∗2·38 and Sum |
| `negDisjCongr` | replace equivalents inside ¬(a ∨ b) | the above and ∗2·16 |

Each rule is proved, not assumed. None adds a constructor to `Derives`, and none is a comparator target. Chaining two equivalences uses ∗4·22 itself, and turning one round uses ∗4·21. Both are cited directly in the proofs that need them.

## How to read the classifications

The categories are those of [CHAPTER-3.md](CHAPTER-3.md). In ∗4 a proof counts as **cited** when it uses every printed citation and adds only the unnumbered steps above: Syll, combining or reading an equivalence, or chaining and reversing equivalences by ∗4·22 and ∗4·21. **Expanded** proofs spell out a replacement of equivalents, or add a lemma, that the printed citations leave implicit. **Reconstruction** marks a different route.

## Proposition register

Pages are 1910. *Lean references* include the numbered propositions behind each derived rule a proof uses. ∗1·01, ∗1·11 and ∗3·01 are left out of both reference columns. The column is computed by `scripts/lean_refs.py`, and `Tests/test_lean_refs.py` fails if it drifts from the proofs.

| Entry | Page | Name | Printed statement | Lean references | Printed citations (PM-MATS) | Classification |
| --- | ---: | --- | --- | --- | --- | --- |
| ∗4·1 | 122 | Transp | `⊢: p⊃q .≡. ∼q⊃∼p` | ∗2·16, ∗2·17, ∗3·03 | ∗2·16, ∗2·17 | Cited |
| ∗4·11 | 122 | Transp | `⊢: p≡q .≡. ∼p≡∼q` | ∗2·05, ∗2·16, ∗2·17, ∗3·03, ∗3·22, ∗3·47 | ∗2·16, ∗2·17, ∗3·22, ∗3·47 | Cited |
| ∗4·12 | 122 |  | `⊢: p≡∼q .≡. q≡∼p` | ∗2·03, ∗2·15, ∗3·03, ∗3·47 | ∗2·03, ∗2·15 | Cited |
| ∗4·13 | 122 |  | `⊢. p≡∼(∼p)` | ∗2·12, ∗2·14, ∗3·03 | ∗2·12, ∗2·14 | Cited |
| ∗4·14 | 122 |  | `⊢:. p.q .⊃. r :≡: p.∼r .⊃. ∼q` | ∗2·05, ∗2·06, ∗2·08, ∗3·03, ∗3·26, ∗3·27, ∗3·37, ∗3·47, ∗4·13 | ∗3·37, ∗4·13 | Expanded (∗4·13 replaced inside the product, spelled out) |
| ∗4·15 | 122 |  | `⊢:. p.q .⊃. ∼r :≡: q.r .⊃. ∼p` | ∗2·05, ∗2·06, ∗2·08, ∗3·03, ∗3·22, ∗3·26, ∗3·27, ∗3·47, ∗4·13, ∗4·14 | ∗3·22, ∗4·13, ∗4·14 | Expanded (∗4·13 replaced inside the product, spelled out) |
| ∗4·2 | 122 |  | `⊢. p≡p` | ∗2·08, ∗3·2 | ∗2·08, ∗3·2 | Cited |
| ∗4·21 | 122 |  | `⊢: p≡q .≡. q≡p` | ∗3·03, ∗3·22 | ∗3·22 | Cited |
| ∗4·22 | 122 |  | `⊢: p≡q . q≡r .⊃. p≡r` | ∗2·05, ∗2·83, ∗3·03, ∗3·26, ∗3·27, ∗3·43 | ∗2·83, ∗3·26, ∗3·27, ∗3·43 | Cited |
| ∗4·24 | 123 |  | `⊢: p .≡. p.p` | ∗2·43, ∗3·03, ∗3·2, ∗3·26 | ∗2·43, ∗3·2, ∗3·26 | Cited |
| ∗4·25 | 123 |  | `⊢: p .≡. p∨p` | ∗1·2, ∗1·3, ∗3·03 | ∗1·2, ∗1·3 | Cited |
| ∗4·3 | 123 |  | `⊢: p.q .≡. q.p` | ∗3·03, ∗3·22 | ∗3·22 | Cited |
| ∗4·31 | 123 |  | `⊢: p∨q .≡. q∨p` | ∗1·4, ∗3·03 | ∗1·4 | Cited |
| ∗4·32 | 123 |  | `⊢: (p.q).r .≡. p.(q.r)` | ∗2·03, ∗3·03, ∗3·26, ∗4·11, ∗4·15, ∗4·22 | ∗4·11, ∗4·12, ∗4·15, ∗4·22 | Reconstruction (∗4·15, tacit ∗4·22 and ∗4·11 in print order, with ∗2·03 twice, an implication-level argument, in place of the cited ∗4·12) |
| ∗4·33 | 123 |  | `⊢: (p∨q)∨r .≡. p∨(q∨r)` | ∗2·31, ∗2·32, ∗3·03 | ∗2·31, ∗2·32 | Cited |
| ∗4·36 | 124 |  | `⊢:. p≡q .⊃: p.r .≡. q.r` | ∗3·03, ∗3·45, ∗3·47 | ∗3·45, ∗3·47 | Cited |
| ∗4·37 | 124 |  | `⊢:. p≡q .⊃: p∨r .≡. q∨r` | ∗2·38, ∗3·03, ∗3·47 | ∗1·6, ∗3·47 | Variant (Sum in the form ∗2·38) |
| ∗4·38 | 124 |  | `⊢:. p≡r . q≡s .⊃: p.q .≡. r.s` | ∗2·05, ∗2·08, ∗3·03, ∗3·22, ∗3·26, ∗3·27, ∗3·47, ∗4·32 | ∗3·22, ∗3·47, ∗4·32 | Expanded (Id and Fact lift the middle exchange) |
| ∗4·39 | 124 |  | `⊢:. p≡r . q≡s .⊃: p∨q .≡. r∨s` | ∗2·05, ∗2·08, ∗3·03, ∗3·22, ∗3·26, ∗3·27, ∗3·47, ∗3·48, ∗4·32 | ∗3·22, ∗3·47, ∗3·48, ∗4·32 | Expanded (Id and Fact lift the middle exchange) |
| ∗4·4 | 124 |  | `⊢:. p . q∨r .≡: p.q .∨. p.r` | ∗1·3, ∗2·05, ∗2·2, ∗3·03, ∗3·2, ∗3·26, ∗3·27, ∗3·31, ∗3·43, ∗3·44, ∗3·48 | ∗3·2, ∗3·26, ∗3·27, ∗3·31, ∗3·43, ∗3·44, ∗3·48 | Expanded (adds ∗2·2 and Add for the converse) |
| ∗4·41 | 124 |  | `⊢: p∨.q.r :≡. p∨q . p∨r` | ∗1·6, ∗2·05, ∗2·53, ∗2·54, ∗3·03, ∗3·26, ∗3·27, ∗3·43, ∗3·47 | ∗1·6, ∗2·53, ∗2·54, ∗3·26, ∗3·27, ∗3·43, ∗3·47 | Cited |
| ∗4·42 | 124 |  | `⊢:. p .≡: p.q .∨. p.∼q` | ∗2·05, ∗2·11, ∗3·03, ∗3·21, ∗3·26, ∗3·44, ∗4·4 | ∗2·11, ∗3·21, ∗3·26, ∗4·22, ∗4·4 | Expanded (∗3·44 for the converse; Syll for ∗4·22) |
| ∗4·43 | 125 |  | `⊢:. p .≡: p∨q . p∨∼q` | ∗2·05, ∗2·14, ∗2·2, ∗2·53, ∗2·65, ∗3·03, ∗3·31, ∗3·43, ∗3·47 | ∗2·2, ∗2·53, ∗2·65, ∗3·31, ∗3·43, ∗3·47 | Expanded (adds ∗2·14) |
| ∗4·44 | 125 |  | `⊢:. p .≡: p .∨. p.q` | ∗2·08, ∗2·2, ∗3·03, ∗3·26, ∗3·44 | ∗2·08, ∗2·2, ∗3·26, ∗3·44 | Cited |
| ∗4·45 | 125 |  | `⊢: p .≡. p . p∨q` | ∗2·08, ∗2·2, ∗3·03, ∗3·26, ∗3·43 | ∗2·2, ∗3·26 | Cited |
| ∗4·5 | 125 |  | `⊢: p.q .≡. ∼(∼p∨∼q)` | ∗4·2 | ∗4·2 | Cited |
| ∗4·51 | 125 |  | `⊢: ∼(p.q) .≡. ∼p∨∼q` | ∗3·26, ∗4·12, ∗4·21, ∗4·5 | ∗4·12, ∗4·5 | Cited |
| ∗4·52 | 125 |  | `⊢: p.∼q .≡. ∼(∼p∨q)` | ∗1·6, ∗2·05, ∗2·16, ∗2·38, ∗3·03, ∗3·26, ∗3·27, ∗4·13, ∗4·2, ∗4·21, ∗4·22, ∗4·5 | ∗4·13, ∗4·5 | Expanded (replacement of ∗4·13 inside the negated disjunction, spelled out) |
| ∗4·53 | 125 |  | `⊢: ∼(p.∼q) .≡. ∼p∨q` | ∗3·26, ∗4·12, ∗4·21, ∗4·52 | ∗4·12, ∗4·52 | Cited |
| ∗4·54 | 125 |  | `⊢: ∼p.q .≡. ∼(p∨∼q)` | ∗1·6, ∗2·05, ∗2·16, ∗2·38, ∗3·03, ∗3·26, ∗3·27, ∗4·13, ∗4·2, ∗4·21, ∗4·22, ∗4·5 | ∗4·13, ∗4·5 | Expanded (replacement of ∗4·13 inside the negated disjunction, spelled out) |
| ∗4·55 | 125 |  | `⊢: ∼(∼p.q) .≡. p∨∼q` | ∗3·26, ∗4·12, ∗4·21, ∗4·54 | ∗4·12, ∗4·54 | Cited |
| ∗4·56 | 125 |  | `⊢: ∼p.∼q .≡. ∼(p∨q)` | ∗1·6, ∗2·05, ∗2·16, ∗2·38, ∗3·03, ∗3·26, ∗3·27, ∗4·13, ∗4·2, ∗4·21, ∗4·22, ∗4·54 | ∗4·13, ∗4·54 | Expanded (replacement of ∗4·13 inside the negated disjunction, spelled out) |
| ∗4·57 | 125 |  | `⊢: ∼(∼p.∼q) .≡. p∨q` | ∗3·26, ∗4·12, ∗4·21, ∗4·56 | ∗4·12, ∗4·56 | Cited |
| ∗4·6 | 126 |  | `⊢: p⊃q .≡. ∼p∨q` | ∗4·2 | ∗4·2 | Cited |
| ∗4·61 | 126 |  | `⊢: ∼(p⊃q) .≡. p.∼q` | ∗3·03, ∗3·26, ∗4·11, ∗4·21, ∗4·22, ∗4·52, ∗4·6 | ∗4·11, ∗4·52, ∗4·6 | Cited |
| ∗4·62 | 126 |  | `⊢: p⊃∼q .≡. ∼p∨∼q` | ∗4·6 | ∗4·6 | Cited |
| ∗4·63 | 126 |  | `⊢: ∼(p⊃∼q) .≡. p.q` | ∗3·03, ∗3·26, ∗4·11, ∗4·21, ∗4·22, ∗4·5, ∗4·62 | ∗4·11, ∗4·5, ∗4·62 | Cited |
| ∗4·64 | 126 |  | `⊢: ∼p⊃q .≡. p∨q` | ∗2·53, ∗2·54, ∗3·03 | ∗2·53, ∗2·54 | Cited |
| ∗4·65 | 126 |  | `⊢: ∼(∼p⊃q) .≡. ∼p.∼q` | ∗3·03, ∗3·26, ∗4·11, ∗4·21, ∗4·22, ∗4·56, ∗4·64 | ∗4·11, ∗4·56, ∗4·64 | Cited |
| ∗4·66 | 126 |  | `⊢: ∼p⊃∼q .≡. p∨∼q` | ∗4·64 | ∗4·64 | Cited |
| ∗4·67 | 126 |  | `⊢: ∼(∼p⊃∼q) .≡. ∼p.q` | ∗3·03, ∗3·26, ∗4·11, ∗4·21, ∗4·22, ∗4·54, ∗4·66 | ∗4·11, ∗4·54, ∗4·66 | Cited |
| ∗4·7 | 126 |  | `⊢:. p⊃q .≡: p .⊃. p.q` | ∗2·05, ∗2·08, ∗3·03, ∗3·27, ∗3·3, ∗3·43 | ∗2·05, ∗2·08, ∗3·27, ∗3·3, ∗3·43 | Cited |
| ∗4·71 | 126 |  | `⊢:. p⊃q .≡: p .≡. p.q` | ∗3·03, ∗3·21, ∗3·26, ∗4·22, ∗4·7 | ∗3·21, ∗3·26, ∗4·22, ∗4·7 | Cited |
| ∗4·72 | 126 |  | `⊢:. p⊃q .≡: q .≡. p∨q` | ∗2·05, ∗3·03, ∗3·21, ∗3·26, ∗4·1, ∗4·12, ∗4·21, ∗4·22, ∗4·31, ∗4·57, ∗4·71 | ∗4·1, ∗4·12, ∗4·22, ∗4·31, ∗4·57, ∗4·71 | Expanded (symmetry before ∗4·12 and replacement under q ≡ _) |
| ∗4·73 | 127 |  | `⊢:. q .⊃: p .≡. p.q` | ∗2·02, ∗2·05, ∗3·26, ∗4·71 | ∗3·31, ∗4·71 | Cited (Simp as ∗2·02, see below) |
| ∗4·74 | 127 |  | `⊢:. ∼p .⊃: q .≡. p∨q` | ∗2·05, ∗2·21, ∗3·26, ∗4·72 | ∗2·21, ∗4·72 | Cited |
| ∗4·76 | 127 |  | `⊢:. p⊃q . p⊃r .≡: p .⊃. q.r` | ∗3·26, ∗4·21, ∗4·41 | ∗4·41 | Cited |
| ∗4·77 | 127 |  | `⊢:. q⊃p . r⊃p .≡: q∨r .⊃. p` | ∗1·3, ∗2·06, ∗2·2, ∗3·03, ∗3·43, ∗3·44 | ∗1·3, ∗2·2, ∗3·44 | Cited |
| ∗4·78 | 127 |  | `⊢:. p⊃q .∨. p⊃r :≡: p .⊃. q∨r` | ∗3·03, ∗3·26, ∗4·2, ∗4·21, ∗4·22, ∗4·25, ∗4·31, ∗4·33, ∗4·37 | ∗4·2, ∗4·22, ∗4·25, ∗4·31, ∗4·33, ∗4·37 | Expanded (explicit reassociation and outer commutations) |
| ∗4·79 | 127 |  | `⊢:. q⊃p .∨. r⊃p :≡: q.r .⊃. p` | ∗2·15, ∗3·03, ∗4·1, ∗4·2, ∗4·22, ∗4·39, ∗4·78 | ∗2·15, ∗4·1, ∗4·2, ∗4·22, ∗4·39, ∗4·78 | Cited |
| ∗4·8 | 127 |  | `⊢: p⊃∼p .≡. ∼p` | ∗2·01, ∗2·02, ∗3·03 | ∗2·01, ∗2·02 | Cited |
| ∗4·81 | 127 |  | `⊢: ∼p⊃p .≡. p` | ∗2·02, ∗2·18, ∗3·03 | ∗2·02, ∗2·18 | Cited |
| ∗4·82 | 127 |  | `⊢: p⊃q . p⊃∼q .≡. ∼p` | ∗2·21, ∗2·65, ∗3·03, ∗3·31, ∗3·43 | ∗2·21, ∗2·65, ∗3·31, ∗3·43 | Cited |
| ∗4·83 | 127 |  | `⊢: p⊃q . ∼p⊃q .≡. q` | ∗2·02, ∗2·61, ∗3·03, ∗3·31, ∗3·43 | ∗2·02, ∗2·61, ∗3·31, ∗3·43 | Cited |
| ∗4·84 | 127 |  | `⊢:. p≡q .⊃: p⊃r .≡. q⊃r` | ∗2·05, ∗2·06, ∗3·03, ∗3·22, ∗3·47 | ∗2·06, ∗3·47 | Cited |
| ∗4·85 | 127 |  | `⊢:. p≡q .⊃: r⊃p .≡. r⊃q` | ∗2·05, ∗3·03, ∗3·47 | ∗2·05, ∗3·47 | Cited |
| ∗4·86 | 127 |  | `⊢:. p≡q .⊃: p≡r .≡. q≡r` | ∗2·05, ∗3·03, ∗3·26, ∗3·3, ∗3·43, ∗4·21, ∗4·22 | ∗4·21, ∗4·22 | Cited |
| ∗4·87 | 127 |  | `⊢:. p.q .⊃. r :≡: p .⊃. q⊃r :≡: q .⊃. p⊃r :≡: q.p .⊃. r` | ∗2·04, ∗3·03, ∗3·3, ∗3·31 | ∗2·04, ∗3·3, ∗3·31 | Cited |

**Summary.** 44 cited, 12 expanded, 1 variant, 1 reconstruction.

**∗4·73.** [Page 127](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/149) cites Simp and ∗4·71. [Page 103](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/125) names ∗2·02 Simp. It supplies exactly q ⊃ (p ⊃ q), followed by the forward implication of ∗4·71. The other simplifications on [p. 117](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/139) project from a product. The index entry ∗3·31 is retained for comparison because it expresses Importation. This classification concerns the 1910 text only.

**∗4·38–39.** [Page 124](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/146) gives citation lists. The following grouping is a reconstruction of the omitted steps. Set a = p⊃r, b = r⊃p, c = q⊃s and d = s⊃q. Reassociate (a.b).(c.d) to ((a.b).c).d, exchange b and c inside the first triple, and reassociate to (a.c).(b.d). Id holds a and d fixed at different depths. The final application of `fact` combines two instances of ∗3·47 or two of ∗3·48. The latter also uses ∗3·47 through `fact`.

**∗4·72.** On [p. 126](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/148), let M = ∼q.∼p. The first two steps give ∼q ≡ M inside the chain. Lean turns this into M ≡ ∼q by ∗4·21 before using ∗4·12 backwards to obtain q ≡ ∼M. The last two replacements keep q fixed. ∗4·57 with q, p gives q∨p, so ∗4·31 is still necessary. The local rule `underQ` derives replacement in both directions from ∗3·21 and ∗4·22.

## Notes on particular entries

- **∗4·5, ∗4·6 and ∗4·67.** After unfolding, each states that a formula is equivalent to itself, as the printed citation of ∗4·2 indicates for the first two. ∗4·67 nonetheless follows its printed route through ∗4·66, ∗4·11 and ∗4·54.
- **∗4·87.** The statement chains four expressions with three equivalence signs. Following ∗4·02, it is read as the product of three adjacent equivalences, grouped to the left by ∗4·34: `PM_4_34 (A ≡ B) (B ≡ C) (C ≡ D)`. A reviewer should confirm this reading against the scan.
- **∗4·78 and ∗4·79.** PM notes that the analogues of these for classes are false. Both are proved here only for elementary propositions.

## Follow-up

- **∗4·32 (1), citation scope.** In the 1910 transcription, [p. 122](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/144) gives ∗4·12 with two inner equivalences. Put u = q.r and v = p. The second step on [p. 123](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/145) needs (u ⊃ ∼v) ≡ (v ⊃ ∼u). The note explains the composition by ∗4·22. It does not explain the change of connective. In `Solution.lean`, `transp_shapes_ne` separates the schemata under arbitrary substitutions because an expanded equivalence begins with negation and an implication begins with disjunction. The adjacent example checks the actual declarations. This rules out direct instantiation only. Retain Reconstruction pending independent collation of the reference and possible shorthand.
- [ ] Collate pp. 122–127 of the 1910 edition and pp. 117–122 of the second edition, where the numbered entries stand, starting with ∗4·32.
- **Scope check on p. 127.** The [1910 transcription](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/149) illustrates the warning with ∗4·78. In the modern check `Principia.class_limits`, take Q = {false}, R = {true}. For ∗4·78 let P be the universe. P lies in the union but in neither singleton individually. For ∗4·79 let P be empty. The intersection lies in P but neither singleton does. The second example is our dual construction. In both cases the outer disjunction is between inclusion statements. These are semantic controls outside the PM calculus.
- [ ] Independently check the [p. 127](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/149) grouping in ∗4·78 and the paired uses of ∗2·15 in ∗4·79. With a = ∼p, the middle interchange rewrites q∨(a∨r) as a∨(q∨r) inside a larger disjunction. Lean uses ∗4·33 in both directions and commutes the outer operands to apply ∗4·37 on the left. In ∗4·79, put d = ∼q∨∼r. The two instances of ∗2·15 give both implications between (∼p ⊃ d) and (∼d ⊃ p).
- [ ] Independent review. The chapter is tracked in [issue #6](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/6).

**AI assistance.** Claude (Claude Code) wrote the proofs, the derived rules and this report at Jack Richardson's request.
