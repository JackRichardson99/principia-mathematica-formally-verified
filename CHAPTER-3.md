# ∗3 · The logical product of two propositions

**Volume I, Section A · Chapter report · 18 December 2026 · Status: first-edition comparison · independent review pending**

All 26 theorem entries of ∗3 (pp. 116–119) now have Lean derivations in the elementary calculus, and the two definitions ∗3·01 and ∗3·02 are compared as definitions. The derived rule ∗3·03 and the definitions come from the [pilot](CHAPTER-3-PILOT.md). This report covers the other 25 theorems, ∗3·1–∗3·48. With them Section A stands at **93 of 189 theorem entries (49.21%)**, with 96 remaining in ∗4 and ∗5.

## What was and was not checked

- **Machine verification.** `bash verify.sh` passed locally on `leanprover/lean4:v4.35.0`. Lean, Nanoda and Con-Ron accepted all 95 theorem targets and three definitions, every ∗3 result reports no axioms, and both changed-conclusion controls were rejected. Consult the GitHub Actions run for this revision as the evidence of record.
- **Statements.** Each statement is the ledger's `statement_pm` with scope dots replaced by grouping. Every statement uses `PM_3_01 p q` for p.q rather than its expansion, so the comparator checks the defined form. Where equal dots join three disjuncts (∗3·12), the grouping is left, following ∗2·33. The ledger's `lean_statement` column matches `Challenge.lean` for all 25.
- **Proofs.** The initial report used the PM-MATS index. The subsequent AI-assisted comparison with the 1910 page images (pp. 116–119) identified an omitted citation at ∗3·24. The table classifies references against the imported index, preserving that distinction.

## How to read the classifications

- **Cited** — the Lean proof uses exactly the printed citations, plus at most an unnumbered Syll (∗2·05 or ∗2·06) to compose implications.
- **Variant** — the printed citation names a family rather than one proposition, and the Lean proof uses the member that fits the formula. PM cites *Transp* for several forms of transposition. PM-MATS records each as ∗2·03, but in this encoding a product p.q is a negation and an implication is a disjunction, so ∗2·03, (p ⊃ ¬q) ⊃ (q ⊃ ¬p), does not apply in ∗3·13, ∗3·22, ∗3·37 or ∗3·4. The forms used there are ∗2·15, ∗2·16 and ∗2·17. Likewise PM-MATS records *Syll* as ∗2·05 in ∗3·33, ∗3·41 and ∗3·42, where the order of the premises requires ∗2·06.
- **Expanded** — the proof adds a step the printed citations leave implicit: a regrouping, a double negation, or a lemma standing for two primitive propositions.
- **Reconstruction** — the Lean route differs from the printed citations in substance. No row currently has this classification on this branch.

## Proposition register

Pages are 1910. *Lean references* are the distinct earlier propositions and primitive propositions used in the proof term, leaving out ∗1·01, ∗1·11 and ∗3·01, which enter through definitional unfolding and `Derives.mp`. *Printed citations* are the ledger's `deps_pm` with the same three left out. The column is computed by `scripts/lean_refs.py`, and `Tests/test_lean_refs.py` fails if it drifts from the proofs.

| Entry | Page | Name | Printed statement | Lean references | Printed citations (PM-MATS) | Classification |
| --- | ---: | --- | --- | --- | --- | --- |
| ∗3·1 | 116 |  | `⊢: p.q .⊃. ∼(∼p∨∼q)` | ∗2·08 | ∗2·08 | Cited |
| ∗3·11 | 116 |  | `⊢: ∼(∼p∨∼q) .⊃. p.q` | ∗2·08 | ∗2·08 | Cited |
| ∗3·12 | 116 |  | `⊢: ∼p .∨. ∼q .∨. p.q` | ∗2·11 | ∗2·11 | Cited |
| ∗3·13 | 116 |  | `⊢: ∼(p.q) .⊃. ∼p∨∼q` | ∗2·15, ∗3·11 | ∗2·03, ∗3·11 | Variant (Transp is ∗2·15) |
| ∗3·14 | 116 |  | `⊢: ∼p∨∼q .⊃. ∼(p.q)` | ∗2·03, ∗3·1 | ∗2·03, ∗3·1 | Cited |
| ∗3·2 | 116 |  | `⊢:. p .⊃: q .⊃. p.q` | ∗2·32, ∗3·12 | ∗3·12 | Expanded (∗2·32 regroups) |
| ∗3·21 | 116 |  | `⊢:. q .⊃: p .⊃. p.q` | ∗2·04, ∗3·2 | ∗2·04, ∗3·2 | Cited |
| ∗3·22 | 116 |  | `⊢: p.q .⊃. q.p` | ∗1·4, ∗2·05, ∗2·17, ∗3·13, ∗3·14 | ∗1·4, ∗2·03, ∗3·13, ∗3·14 | Variant (Transp is ∗2·17) |
| ∗3·24 | 117 |  | `⊢. ∼(p.∼p)` | ∗2·11, ∗3·14 | ∗2·11 | Expanded (print explicitly supplies ∗3·14, absent from the index) |
| ∗3·26 | 117 | Simp | `⊢: p.q .⊃. p` | ∗2·02, ∗2·31, ∗2·53 | ∗2·02, ∗2·31, ∗2·53 | Cited |
| ∗3·27 | 117 | Simp | `⊢: p.q .⊃. q` | ∗2·05, ∗3·22, ∗3·26 | ∗3·22, ∗3·26 | Cited |
| ∗3·3 | 117 | Exp | `⊢:. p.q .⊃. r :⊃: p .⊃. q⊃r` | ∗2·04, ∗2·05, ∗2·08, ∗2·15, ∗2·17 | ∗2·03, ∗2·04, ∗2·05, ∗2·08 | Variant (Transp as ∗2·15 and ∗2·17) |
| ∗3·31 | 117 | Imp | `⊢:. p .⊃. q⊃r :⊃: p.q .⊃. r` | ∗2·05, ∗2·08, ∗2·31, ∗2·53 | ∗2·08, ∗2·31, ∗2·53 | Cited |
| ∗3·33 | 118 | Syll | `⊢: p⊃q . q⊃r .⊃. p⊃r` | ∗2·06, ∗3·31 | ∗2·05, ∗3·31 | Variant (Syll is ∗2·06) |
| ∗3·34 | 118 | Syll | `⊢: q⊃r . p⊃q .⊃. p⊃r` | ∗2·05, ∗3·31 | ∗2·05, ∗3·31 | Cited |
| ∗3·35 | 118 | Ass | `⊢: p . p⊃q .⊃. q` | ∗2·27, ∗3·31 | ∗2·27, ∗3·31 | Cited |
| ∗3·37 | 118 | Transp | `⊢:. p.q .⊃. r :⊃: p.∼r .⊃. ∼q` | ∗2·05, ∗2·16, ∗3·3, ∗3·31 | ∗2·03, ∗2·05, ∗3·3, ∗3·31 | Variant (Transp is ∗2·16) |
| ∗3·4 | 118 |  | `⊢: p.q .⊃. p⊃q` | ∗2·15, ∗2·51 | ∗2·03, ∗2·51 | Variant (Transp is ∗2·15) |
| ∗3·41 | 118 |  | `⊢:. p⊃r .⊃: p.q .⊃. r` | ∗2·06, ∗3·26 | ∗2·05, ∗3·26 | Variant (Syll is ∗2·06) |
| ∗3·42 | 118 |  | `⊢:. q⊃r .⊃: p.q .⊃. r` | ∗2·06, ∗3·27 | ∗2·05, ∗3·27 | Variant (Syll is ∗2·06) |
| ∗3·43 | 118 | Comp | `⊢:. p⊃q . p⊃r .⊃: p .⊃. q.r` | ∗2·05, ∗2·77, ∗3·2, ∗3·31 | ∗2·05, ∗2·77, ∗3·2, ∗3·31 | Cited |
| ∗3·44 | 118 |  | `⊢:. q⊃p . r⊃p .⊃: q∨r .⊃. p` | ∗2·04, ∗2·05, ∗2·06, ∗2·53, ∗2·6, ∗3·3, ∗3·31 | ∗2·04, ∗2·05, ∗2·53, ∗2·6, ∗3·3, ∗3·31 | Expanded (Imp supplies the product form of Syll before Exp) |
| ∗3·45 | 119 | Fact | `⊢:. p⊃q .⊃: p.r .⊃. q.r` | ∗2·05, ∗2·06, ∗2·08, ∗2·16 | ∗2·03, ∗2·05, ∗2·08 | Variant (Syll ∗2·06, Transp ∗2·16, Id ∗2·08) |
| ∗3·47 | 119 |  | `⊢:. p⊃r . q⊃s .⊃: p.q .⊃. r.s` | ∗2·05, ∗2·83, ∗3·03, ∗3·22, ∗3·26, ∗3·27, ∗3·31, ∗3·45 | ∗2·83, ∗3·03, ∗3·22, ∗3·27, ∗3·45 | Expanded (∗3·26 in print, ∗3·31 supplied) |
| ∗3·48 | 119 |  | `⊢:. p⊃r . q⊃s .⊃: p∨q .⊃. r∨s` | ∗1·6, ∗2·05, ∗2·38, ∗2·83, ∗3·26, ∗3·27 | ∗1·4, ∗1·6, ∗2·83, ∗3·26, ∗3·27 | Expanded (∗2·38 for Perm with Sum) |

**Summary.** 11 cited, 9 variant, 5 expanded, 0 reconstruction on this branch. These labels describe proof routes and leave independent review open.

## Notes on particular entries

- **∗3·1 and ∗3·11.** Once ∗3·01 is unfolded both are instances of identity, as the printed citation of ∗2·08 indicates. Comparing them is still worthwhile: the comparator checks the stated form with `PM_3_01`, and a wrong definition of ∗3·01 would break them.
- **∗3·2.** The printed demonstration cites ∗3·12 alone. ∗3·12 groups its disjunction to the left by ∗2·33, while ∗3·2 unfolds to the right-nested ¬p ∨ (¬q ∨ p.q). ∗2·32 supplies the regrouping, as it does for the pilot ∗3·03.
- **∗3·24.** [The 1910 image on p. 117](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/139) gives two substitutions. ∗2·11 at ¬p yields ¬p ∨ ¬¬p. ∗3·14 with ¬p for q carries that disjunction to ¬(p.¬p). The earlier proof used ∗2·12 after unfolding the product. The new term follows both printed citations.
- **∗3·3.** The [p. 117 facsimile](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/139) has two Id brackets. The first expands the product in the premise. The second reads ¬p ∨ ¬q as p → ¬q under ¬r. Both are definitional equalities in Lean, with explicit ∗2·08 proofs. The two Transp applications use ∗2·15 and ∗2·17.
- **∗3·44.** On [p. 118](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/140), let A = ¬q → r, B = r → p and C = q → p. Line (1) is (A · B) → (C → p). To start with the product form of Syll, Lean supplies Imp on ∗2·06. Exp on line (1), then Comm and Imp under A, give line (2), A → ((C · B) → p). Only after exchanging these premises does ∗2·53 introduce q ∨ r.
- **∗3·45.** The [1910 facsimile, p. 119](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/141) begins with Syll at ¬r. The order requires ∗2·06. Transp applies to (q → ¬r) → (p → ¬r), so ∗2·16 yields ¬(p → ¬r) → ¬(q → ¬r). The definitions ∗1·01 and ∗3·01 make this the desired implication between products. Id on that consequent models the last bracket. The precise scope of Id merits review.
- **∗3·47.** On the same image, line (1) starts with ∗3·26, omitted from the imported index. Line (2) starts with ∗3·27. Fact and ∗3·22 on each line give a common middle product q.r. The last bracket cites both lines, ∗3·03 and ∗2·83. Lean forms their product and uses ∗3·31 to convert the curried ∗2·83 into an implication from that product. This conversion is supplied by the reconstruction. The page does not cite ∗3·31.
- **∗3·48.** The printed citations ∗1·4 and ∗1·6 appear in the Lean proof as ∗2·38, which is Perm followed by Sum, and as Sum itself.

## Follow-up

- [ ] Collate pp. 116–119 of the 1910 edition and pp. 111–114 of the second edition against these proofs, prioritizing independent review of the supplied steps at ∗3·44 and ∗3·47.
- [ ] Decide whether the ledger should record which form of Transp and Syll each demonstration needs, or keep PM-MATS's reading and leave the explanation to this report.
- [ ] Independent review, as for the pilot ([issue #4](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/4)). The rest of ∗3 is tracked in [issue #5](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/5).

**AI assistance.** ChatGPT revised the pp. 117–119 proofs and comparison. Claude (Claude Code) wrote the 25 proofs and this report at Jack Richardson's request. The pilot ∗3·01–∗3·03 was drafted with ChatGPT.
