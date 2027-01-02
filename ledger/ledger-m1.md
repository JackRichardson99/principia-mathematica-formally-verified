# M1 Ledger Skeleton — *1 to *5 (Vol. I, Part I, Section A: The Theory of Deduction)

Prepared 2026-12-16 while the Principia project proposal awaits approval.
Machine-readable ledger: `ledger-m1.csv` (regenerate with `make_ledger_m1.py`).
Source text checked: Wikisource transcription of Vol. I (1910), Part I Section A,
plus Vol. I contents for chapter start pages. Per-proposition 1910 page numbers
were pinned 2026-12-16 (see "Page pinning" below; backup of the pre-pin CSV is
`ledger-m1-pre-pages.csv`).

## Census

206 numbered items total:

| Chapter | Title | Start page | Items |
|---|---|---|---|
| *1 | Primitive Ideas and Propositions | 95 | 11 |
| *2 | Immediate Consequences of the Primitive Propositions | 102 | 68 |
| *3 | The Logical Product of two Propositions | 114 | 28 |
| *4 | Equivalence and Formal Rules | 120 | 61 |
| *5 | Miscellaneous Propositions | 128 | 38 |

By kind: 7 definitions, 5 primitive propositions (*1.2–*1.6: Taut, Add, Perm,
Assoc, Sum), 5 primitive rules (*1.1, *1.11, *1.7, *1.71, *1.72), 189 theorems
(including *3.03, which is meta-rule in form).

## Key scoping insight

M1 does **not** need the ramified-type layer. *1–*5 concern only *elementary*
propositions; p, q, r, s are just propositions. In Lean: `p q r s : Prop`,
with PM's definitions kept literal — implication `p⊃q` defined as `¬p ∨ q`
(*1.01), logical product `p.q` as `¬(¬p ∨ ¬q)` (*3.01), equivalence `p≡q` as
`(p⊃q).(q⊃p)` (*4.01). The faithful-vs-modern decision only becomes real at
*9 (apparent variables / propositional functions), i.e. M2. M1 can land
immediately on approval without prejudging that choice.

Faithfulness rule for M1 proofs: each theorem proved **from the primitive
propositions and earlier ledger entries only**, following PM's own dependency
citations (the `deps_pm` column, to be filled from each *Dem.*), not by
`tauto`/`decide` — otherwise we verify the statements but not Russell &
Whitehead's deduction. A modern bridge check (statement is a classical
tautology) can run separately as a sanity cross-check on transcription.

The 5 primitive rules and *3.03 are not `Prop` theorems: *1.1 is modus ponens,
*1.11 is modus ponens for asserted propositional functions (identification of
type), *1.7/*1.71/*1.72 are well-formedness/type rules, *3.03 is conjunction
introduction for asserted functions. In Lean these are encoded as inference
(function types / typing), documented in the ledger, not as axioms — adding
them as axioms would break the sorry-free/standard-axioms standard.

## Ledger schema (CSV columns)

`pm_id, volume, part, section, chapter, chapter_title, chapter_start_page,
page, page_pm_mats, kind, pm_name, statement_pm, lean_name, lean_statement,
deps_pm, status, errata`

- `lean_name`: `PM_1_01`, `PM_2_08`, … (star dropped, dot → underscore).
- `status`: `todo` → `transcribed` → `stated` → `proved` → `landed`.
- `deps_pm`: PM numbers cited in the original demonstration. **Filled
  2026-12-16 from PM-MATS** (`fill_deps_pm_mats.py`; source
  `pm-mats-repo/src/pmdata.json`, github.com/ui-libraries/principia):
  all 189 theorems have deps (560 citation edges as filled; 561 after the CL-127 correction of ∗3·3 recorded in `ledger/corrections/`), the 17 definitions /
  primitives / rules have none, no self- or forward-citations, no deps
  outside *1–*5, and PM names match our transcription throughout.
  **Abbreviated citations can have several numerical readings.**
  The Lean derivations routinely use more: ∗2·05 or ∗2·06 wherever the
  authors compose implications by an unnumbered Syll, ∗2·31 and ∗2·32 to
  regroup the three-term disjunctions of ∗2·33, and sometimes Perm or an
  intermediate lemma that a demonstration leaves implicit. The distinct
  references actually used by each Lean proof are listed in the "Direct
  references" column of the [∗2 chapter report](../CHAPTER-2.md).
  **Reading an abbreviated citation.** At [∗3·22, p. 116](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/138)
  the last instruction is *Transp*. The imported edge ∗2·03 is one
  member of the [family on p. 103](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/125).
  Write A = p.q and B = q.p. Line (1) is ¬B ⊃ ¬A. Applying ∗2·03
  yields A ⊃ ¬¬B. The [proof of ∗2·17 on p. 108](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/130)
  uses ∗2·14 and Syll to remove the double negation. Accordingly
  [the Lean proof](../Solution.lean) applies ∗2·17 directly. Its
  companion test checks the intermediate formula and rejects it as
  a final answer. PM-MATS supplied ∗2·03. The approved correction uses
  ∗2·17 for the final Transp step, on the evidence of printed line (1).
  The original ∗2·03 annotation is retained in the correction history
  (`corrections/CORRECTIONS.csv`, 23 December 2026).

  **Order matters at [∗3·33 and ∗3·34, p. 118](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm#Page_118).**
  PM-MATS gives ∗2·05 and ∗3·31 for both rows. ∗3·33 was corrected to
  ∗2·06 on 23 December 2026, with the old value in the same file. Both demonstrations
  cite Syll and Imp. With A = p ⊃ q, B = q ⊃ r and C = p ⊃ r, ∗2·05
  gives B ⊃ (A ⊃ C). Imp yields ∗3·34 directly. For ∗3·33, Comm
  exchanges the premises before Imp, as in ∗2·06. The comparison in
  [Lean](../Solution.lean) also checks exchange by ∗3·22 after Imp.
  These are distinct expansions of the shorthand. The imported
  numbers alone do not determine the order.
- `page`: 1910 printed page of the formal statement/definition/rule in the
  body (not the chapter-summary listing), pinned 2026-12-16 — see below.
- `page_pm_mats`: PM-MATS page numbers, which track the reset
  (second-edition) pagination, **not** our 1910 base text — cross-reference
  only.
- `errata`: discrepancy notes; seeded items below.

## Errata / discrepancy seeds — checked 2026-12-16

Checked 2026-12-16 against the 1910 print itself: Wikisource djvu page
images (printed page P = djvu page P+22) for every item, with Project
Gutenberg #78050 as an independent transcription. Caution: Gutenberg
silently applies the printed Errata (its transcriber's note says so) and
gives intended readings elsewhere, so Gutenberg alone cannot distinguish
a print error from a Wikisource slip. E-001 and E-002 illustrate why
the evidence for each reading must be recorded separately. The Wikisource scan copy also carries hand corrections
(ink), noted where relevant. Page numbers below are 1910.

- E-001 *2.06 summary: **genuine 1910 print error.** Summary p.103 prints
  the conclusion `p⊃q` for `p⊃r` (not `p⊃qr` — the seed misread the
  hand-corrected scan, where the printed `q` is inked out and `r` written
  in). The printed Errata lists it: "p. 103, line 25, at end of line, for
  q read r" (same page, line 7: "assumption" → "assertion", also
  hand-corrected in the scan). Gutenberg applies the Errata and prints
  `p⊃r`. Formal statement p.104 is correct.
- E-002 ∗2·52 and ∗5·12. **Published corrections identified. Origin of the mark open.**
  The [Wikisource text of p. 112](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/134)
  repeats ∗2·51. A mark before the second `p` in the scan cannot yet be
  attributed. The [1912 errata, vol. II, p. viii](https://www.gutenberg.org/files/78255/78255-src/78255-src.htm#Page_viii)
  restore `∼p⊃∼q` in the consequent and redirect the reference on
  [p. 129](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151)
  at ∗5·12 to ∗2·51. These support the adopted reading of 2026-12-16,
  also in [Gutenberg](https://www.gutenberg.org/files/78050/78050-src/78050-src.htm#Page_112).
  Both formulas are derivable. Only the restored reading fits the substitution
  in ∗2·49 and the specified use at ∗2·521. Only the shorter one works directly
  at ∗5·12 with the old citation. The [summary on p. 128](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/150)
  distinguishes the two conclusions and explains the abbreviated proofs.
  With ∗2·54, the old premise ∗2·51 at ∗5·11 yields ∗5·12. Its replacement
  ∗2·5 yields ∗5·11. See the [paired tests](../Research/SectionA/Errata1912/README.md).
  See [the edition comparison](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/43)
  and [the Lean checks](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/88).
- E-003 *3.03 Dem. cites `(*3·03)` for `(*3·01)`: **genuine 1910 print
  error, confirmed on the page image** (p.116, Dem. step (3):
  `⊢.(2).(*3·03).⊃…`; compare `(*3·01)` in *3.1/*3.11 on the same page).
  **Second-edition correction confirmed.** Volume I, printed p. 111
  (PDF p. 156 in the project copy), Dem. (3), reads `⊢.(2).(*3·01).⊃…`.
  The page image supplied by the project lead confirms that line (3)
  abbreviates the negated disjunction in (2) by the logical product.
  Retain the 1910 reading in transcription and use ∗3·01 in the proof.
  PM-MATS deps correctly use *3.01. Not in the printed Errata. (Gutenberg's
  Dem. additionally garbles φ/ψ to ψ throughout — its own slip.)
- E-004 *3.34 bracket `Syll.Imp]`: **Wikisource transcription error.**
  Print p.118 has `[Syll.Imp]`, as does *3.33; Gutenberg agrees.
- E-005 *4 summary *4.01 `p⊃q⊃p`: **Wikisource transcription error.**
  Summary p.120 prints `p≡q .=. p⊃q . q⊃p` with the dot; Gutenberg
  agrees. Formal Df restated p.122 (the pinned page).
- E-006 *4 summary *4.24/*4.25: **Wikisource transcription error.**
  Summary p.121 prints *4.24 `p≡p.p` and *4.25 `p≡p∨p`; Wikisource
  dropped the *4.25 line and attached its form to *4.24. Gutenberg
  agrees with print.
- E-007 *4.52 `∼(∼q∨q)`: **Wikisource transcription error.** Print p.125
  has `∼(∼p∨q)`; Gutenberg agrees; ledger statement was already correct.
- E-008 (new) *1.4 in Gutenberg: **Gutenberg transcription error.** Its
  TeX prints `p∨q .⊃. p∨p`; print p.100 has `p∨q .⊃. q∨p`. Ledger
  statement correct. Gutenberg also drops the star in the *1.5 heading
  (`1·5.`, p.101) — print has `*1·5.`

## Section A and the printed corrections

**19 December 2026 · AI-assisted comparison.** The [1910 errata leaf](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/15) lists two corrections within pp. 95–131, both on p. 103. The following introductory passages also bear on the interpretation of the rules. The numbers below are printed pages.

| Location | Editorial action | Consequence for the formalization |
|---|---|---|
| [14, line 2](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/36) | Change the wording from stating to licensing an inference. | Distinguish a rule of inference from a formula in the calculus. |
| [14, line 7](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/36) | Add ∗1·7, ∗1·71 and ∗1·72 after ∗3·03. | Retain ∗3·03 in this passage. Link the three formation rules in the commentary without inserting them as direct proof citations. |
| [91, line 8](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/113) | Remove the reference to ∗3·03 from the opening description of the axioms. | Keep the demonstration of ∗3·03 for review as a derived rule. This deletion does not correct the separate self-reference in E-003. |
| [103, line 7](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/125) | Replace “assumption” with “assertion”. | Prose correction only. |
| [103, line 25](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/125) | Replace final q with r in the summary of ∗2·06. | E-001. Use the [numbered statement on p. 104](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/126) and retain the variant separately. |

### E-008 · Digital transcription

The [1910 text on p. 100](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/122) gives (p ∨ q) → (q ∨ p). The alternative (p ∨ q) → (p ∨ p) fails for p false and q true. The [Gutenberg HTML](https://www.gutenberg.org/files/78050/78050-h/78050-h.htm) explains permutation correctly in prose. The formula image was unavailable as text in this pass, so the TeX discrepancy above retains its earlier attribution. The same HTML drops the star at 1·5, which appears in the [1910 heading on p. 101](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/123). Neither slip calls for a change to the Lean statements.

## Page pinning — done 2026-12-16

`page` pinned for all 206 rows from Gutenberg #78050 `[Pg N]` markers,
by two independent scripts that agree on every row: `pin_pages_1910.py`
(last bold heading in pp.95–131) and `fill_pages_1910.py` (sequential
ledger-order search from each chapter's formal-body start — *1 p.98,
*2 after "We now proceed to formal deductions.", *3 p.116, *4 p.122,
*5 p.129 — so chapter-summary listings and cross-references are never
taken as the formal statement; *3.01/*3.02/*4.01 are pinned to their
body restatement, not the summary). Body ranges: *1 pp.98–101,
*2 pp.104–113, *3 pp.116–119, *4 pp.122–127, *5 pp.129–131
(*9 begins p.132). Pages are non-decreasing in ledger order, with a
consistent 4–6 page offset from PM-MATS (2nd-ed.) pagination.
Cross-checked against Wikisource djvu page text (printed P = djvu P+22):
188/206 proposition anchors sit on exactly the pinned page, 17 anchors
exist only on the earlier summary page (duplicate-anchor suppression;
body occurrence verified in text), *4.25 is in the body text on p.123
without an anchor, and there are 0 mismatches. Errata pages were
additionally checked on djvu page images.

## Open decisions before M1 starts

1. **Base edition — DECIDED 2026-12-16 (Jack)**: first-edition body with
   1910 pagination, formalized as the historical object. The second
   edition's new material (Introduction, Appendix A/*8, Appendix B/*89,
   Appendix C) is treated as its own later milestone — *8 as an alternative
   foundation, Appendix B as an errata case study — and 2nd-ed. corrections
   are noted in the errata ledger.
2. **Proof-fidelity standard**: PM-dependency proofs only (recommended above),
   with tautology cross-check kept out of the landed files.
3. ~~Per-proposition page pinning~~ — done 2026-12-16 (Gutenberg).

## Next steps on approval

1. ~~Pin `page`; resolve E-001–E-007~~ — done 2026-12-16 against the
   1910 print (djvu page images) with Gutenberg #78050 as cross-check
   (see above). The Section A corrections and E-008 are recorded above. Independent review remains open.
2. ~~Fill `deps_pm`~~ — done 2026-12-16 from PM-MATS (see schema notes).
3. Land *1 (definitions + primitives as Lean theorems/rules) as the first
   file; then *2 in ledger order — every proof is short and deps are local.

### Section A proof comparisons · 2 January 2027

At ∗3·24 the expanded detachment is the same under ∗2·12 and ∗3·14. The
page directs the reader to ∗3·14. At ∗4·4 the display on p. 124 puts
composition after (3) and (4). The integrated reverse proof conjoins inside
each case. A further comparison uses every cited resource in that direction
and still moves composition. See the [seven Lean checks and their dependencies](../Research/SectionA/Errata1912/README.md#editorial-checks-in-lean).
These controls receive no historical numbers or comparator targets.
