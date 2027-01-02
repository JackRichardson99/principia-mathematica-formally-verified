<div align="center">

**1910 · 1912 · 1913**

# Principia Mathematica
### Formally Verified

*A critical edition of Alfred North Whitehead and Bertrand Russell’s* Principia Mathematica *in Lean 4*

[Research project](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed) &nbsp; · &nbsp; [Volume I tracker](VOLUME-I-TRACKER.md) &nbsp; · &nbsp; [Proposition ledger](ledger/ledger-m1.csv) &nbsp; · &nbsp; [Research notes](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed/notes) &nbsp; · &nbsp; [Roadmap](ROADMAP.md) &nbsp; · &nbsp; [Contribute](CONTRIBUTING.md)

</div>

---

> **Status · 31 December 2026** — Two bodies of work on `main`, at different stages.
> - **Section A (∗1–∗5):** all 189 theorem entries, machine-checked since 20 December 2026 ([first run](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50578686073)). 67 of the proofs have since been revised: 30 now use other numbered propositions, in most cases the ones cited in the print, and most of the rest set out the same argument more fully. Independent historical review is open.
> - **Provisional:** ∗9–∗14, ∗20–∗25 and ∗30–∗37. AI-drafted and not independently verified. Being on `main` does not change that. See [Provisional work](#provisional-work--9-to-37).

**Can we reconstruct the arguments of *Principia Mathematica* using the rules Whitehead and Russell gave their readers?** This project follows the first edition page by page. For every numbered item, the aim is to connect the printed text to a precise statement, a record of its dependencies and a proof that another reader can check.

> **Volume I  ·  The theory of deduction**  
> **All 189 Section A theorem entries have machine-checked proofs in Lean 4.** This says nothing yet about the rest of Volume I, and independent historical review of Section A is open. The [ledger](ledger/ledger-m1.csv) maps the 206 numbered entries of Section A (pages 94–131) and records 561 dependency references (560 as filled from PM-MATS, and one more since the correction of ∗3·3; ten entries were corrected on 23 December 2026, see [the corrections](ledger/corrections/CORRECTIONS.csv)). The other 17 entries are definitions, primitive propositions and rules.

**Volume I outlook.** Chapters ∗38 to ∗97 have not been started. The [roadmap](ROADMAP.md#volume-i-schedule-and-release-criteria) sets out a planning scenario, not a forecast, in which a provisional release of Volume I falls between December 2027 and June 2028. An independently reviewed edition has no date. The [evidence register](EVIDENCE.md) says what has been done, on what assumptions, and what still needs checking. Independent review comes next, and then ∗38.

## Verification status of Section A

The [comparator configuration](comparator.json) lists **191 theorem targets**: the 67 numbered theorems of ∗2, all 26 of ∗3 (including the derived rule ∗3·03), all 58 of ∗4, all 38 of ∗5, a detachment control and a separate proof of the printed variant of ∗2·06. It separately compares six definitions: ∗2·33, ∗3·01, ∗3·02, ∗4·01, ∗4·02 and ∗4·34. The [comparator run on the merge commit](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50578686073) passed at `18a14c9`; [GitHub Actions](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/workflows/comparator.yml) holds the run for each later revision. Historical review remains independent of machine verification.

**How to read ∗2·33.** On [page 110 of the first edition](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/132) and page 105 of the second, the authors abbreviate $(p \lor q) \lor r$ as $p \lor q \lor r$. Both Lean modules encode that grouping as `disj (disj p q) r`. Changing the grouping takes a separate argument. Proposition ∗2·32 goes from left to right and ∗2·31 goes from right to left. The ledger records this definition separately from the 67 theorems.

**All 67 numbered theorems in ∗2 now have checked derivations.** The last three are ∗2·83, ∗2·85 and ∗2·86 on page 113. In ∗2·83, two implications under the same hypothesis compose. In ∗2·85, the reconstruction makes explicit how Add places the first line under the hypothesis ¬p. Substituting ¬p for p then yields ∗2·86. Lean, Nanoda and Con-Ron accepted the solution. Lean reported no axiom dependencies for these three proofs.

To inspect a result, compare its statement in [Challenge.lean](Challenge.lean) with its derivation in [Solution.lean](Solution.lean). The [verification script](verify.sh) also tests that changing a conclusion causes comparison to fail. [GitHub Actions](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/workflows/comparator.yml) records subsequent runs.

**All 26 theorems of ∗3 now have checked derivations.** The definitions ∗3·01 and ∗3·02 and the derived rule ∗3·03 are reconstructed in the [pilot report](CHAPTER-3-PILOT.md), and the [∗3 chapter report](CHAPTER-3.md) covers ∗3·1–∗3·48, from Simp and Exp to the *praeclarum theorema* ∗3·47. None of them depends on a Lean axiom. The report classifies each of those 25 proofs against its printed citations. None is classed as a different route any more. **All 58 theorems of ∗4 now have checked derivations too.** The [∗4 chapter report](CHAPTER-4.md) introduces the derived rules for using equivalences, which Whitehead and Russell apply without numbering, and classifies every proof against its printed citations; one, ∗4·32, is still classed as a different route. **All 38 theorems of ∗5 now have checked derivations, so every theorem entry of Section A is machine-checked.** The [∗5 chapter report](CHAPTER-5.md) adds six more derived rules and classifies every proof. All 38 now use the printed citations, 25 of them with steps supplied. The [Section A close report](SECTION-A.md) gives the census of all 206 entries, the evidence and the limits of the model. What remains for M1 is historical. An AI-assisted [first comparison with the page images](SECTION-A-COLLATION.md) covers 121 demonstrations and the ∗3·03 pilot; the dispositions of the 17 non-theorem entries and independent review are open. The ledger flags a missing citation to ∗2·38 in the index for ∗2·8, while the [research notes](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed/notes) explain steps supplied in reconstruction.

## Provisional work · ∗9 to ∗37

**None of this has been independently verified.** It was merged on 31 December 2026 as provisional work, so that it can be read and checked in one place. Codex, another AI, reviewed the records of ∗14 and ∗20 to ∗25 with selected proofs, and then each of ∗30 to ∗37. For ∗37 it read all definitions and statements and selected proofs closely, not every proof. In a last look it confirmed the corrections to ∗37 and examined the changed graph programs and tables with ∗37 at commit 1bb2f87b, without rebuilding the graph or running Lean, and it supports merging them as provisional work. It worked from the files, without running Lean or seeing scans of the printed pages. [Its reviews](reviews/codex/README.md) are here. It also reviewed the older work beneath, mainly its definitions, statements and assumptions: 3 of the 45 M2 files that the chapters use in full and the rest in part, and 38 M3 files in part. The other 65 M2 files are experimental, with selected statements reviewed and proofs not independently reviewed. [What was read, file by file](Research/REVIEW-STATUS.md). [What each pull request held, and what review it had](handover/PULL-REQUESTS.csv), is listed.

The theorems are about calculi defined in Lean under a stated reading of the book, not about the book itself. The [review package](handover/cc-190/CC-190-REVIEW-PACKAGE.md) of 29 and 30 December 2026 covers the work through ∗25 and lists the exact commits, corrections, open questions and commands to reproduce the checks. ∗30 to ∗37 are not in it.

| Text | State | Start with |
| --- | --- | --- |
| ∗9–∗11 · Quantifiers | Derivations in several calculi kept side by side (∗9·6 to ∗9·63 only in part), because the wording of ∗9·1 and the printed proofs of ∗9·21, ∗9·22 and ∗9·3 do not agree on where the rule may be used | [∗9 to ∗11](handover/cc-012/CLAUDE-CODE-HANDOVER.md), [the working reading of ∗9·1](handover/cc-177/PRAC-ADOPTED.md), [the calculi compared](handover/cc-155/COMPARISON.md) |
| ∗12, ∗13 · Reducibility, identity | An experimental calculus with orders; ∗13 sorted by the assumptions its proofs need | [Orders and reducibility](handover/cc-065/CC-065-HANDOVER.md), [∗13](handover/cc-120/CC-120-HANDOVER.md) |
| ∗14, ∗20, ∗21 · Descriptions, classes, relations | All 150 propositions proved; descriptions and classes eliminated as incomplete symbols | [Handover](handover/cc-120/CC-120-HANDOVER.md), [standard and routes](handover/fidelity-standard/AUDIT.md) |
| ∗22–∗25 · Calculus of classes and relations | All 284 propositions proved. ∗23·81, ∗25·37 and ∗25·412 are refutable as printed and are proved in corrected form; the authors' own errata of 1912 correct all three | [∗22](handover/cc-142-audit/AUDIT.md), [∗23](handover/cc-167/ROUTES.md), [∗24](handover/star24/ROUTES.md), [∗25](handover/star25/ROUTES.md) |
| ∗30 · Descriptive functions | All 31 propositions proved as printed | [∗30](handover/star30/ROUTES.md) |
| ∗31 · Converses of relations | All 25 propositions proved as printed | [∗31](handover/star31/ROUTES.md) |
| ∗32 · Referents and relata | All 38 propositions proved as printed | [∗32](handover/star32/ROUTES.md) |
| ∗33 · Domains and fields | All 69 propositions proved, 66 as printed. ∗33·28, ∗33·29 and ∗33·32 are proved with a missing dot supplied over V or Λ | [∗33](handover/star33/ROUTES.md) |
| ∗34 · The relative product | All 53 propositions proved, 50 as printed. ∗34·12 is proved with one letter emended, ∗34·301 and ∗34·32 with missing dots supplied over Λ | [∗34](handover/star34/ROUTES.md) |
| ∗35 · Relations with limited domains | All 97 propositions proved, 96 as printed. ∗35·89 is proved as the authors corrected it in their errata of 1912 | [∗35](handover/star35/ROUTES.md) |
| ∗36 · Relations with limited fields | All 23 propositions proved as printed | [∗36](handover/star36/ROUTES.md) |
| ∗37 · Plural descriptive functions | All 132 propositions proved as printed | [∗37](handover/star37/ROUTES.md) |
| ∗38 onwards | No results yet | |

**A proof in Lean and fidelity to the printed argument are recorded separately.** Each of the 902 propositions of ∗14, ∗20–∗25 and ∗30–∗37 has a provisional class for its route, counted in the [dependency graph](Research/Dependencies/graph/README.md):

| Class | Routes | Meaning |
| --- | ---: | --- |
| EXACT | 322 | Follows every printed line in order and uses the cited propositions where they are cited |
| EXACT-ANALOGUE | 191 | Does the same for a demonstration the authors give by reference to another, such as “Proof as in …” |
| RECONSTRUCTED | 30 | Follows the printed route, but something printed had to be emended or supplied |
| PARTIAL | 351 | Follows the printed route only in part, or needs a proposition that is not cited |
| UNRESOLVED | 8 | ∗14·3, where what is meant is not settled, and seven propositions for which no proof is printed and no note says where to look: ∗33·103, ∗35·101 to ∗35·103 and ∗35·472 to ∗35·474 |

The class describes a route's own demonstration, not everything behind it. Of the 322 routes with local class EXACT, 185 inherit PARTIAL through the printed citations, and 214 through the expanded graph, which adds the references PM say they omit. A proof “as in” another is followed to that model, and not to what the adapted proof uses in place of the model's citations. Another 25 routes, in ∗33, ∗35, ∗36 and ∗37, inherit UNRESOLVED. In ∗35, 16 classes (9 EXACT, 7 EXACT-ANALOGUE) rest on a provisional reading of the authors' notice on p. 272 about omitted final steps; without it those routes would be PARTIAL. In ∗37, two classes (∗37·8 ·81) rest on that notice too, and eight (∗37·702 ·703 ·706 ·707 ·708 ·709 ·712 ·713) on a remark on p. 308 that is read as citing ∗32·12 and ∗32·121. Codex accepted these readings; they stay provisional. ∗1–∗13 have not been classified in this way.

## One page, five lines

Open Volume I at **page 105**. Proposition **∗2·08** says that every proposition implies itself. In modern Lean, a proof can be as short as `fun h => h`. The printed demonstration takes a detour through the disjunction of a proposition with itself. That detour is the argument we want to understand.

Let $A$ abbreviate $p \lor p$. The table replaces the authors’ scope dots with parentheses and retains their implication symbol.

| Line | What follows | Where it comes from |
| ---: | --- | --- |
| 1 | $(A \supset p) \supset ((p \supset A) \supset (p \supset p))$ | Substitute $A$ for $q$ and $p$ for $r$ in ∗2·05 |
| 2 | $A \supset p$ | ∗1·2, **Taut** |
| 3 | $(p \supset A) \supset (p \supset p)$ | Apply ∗1·11 to lines 1 and 2 |
| 4 | $p \supset A$ | ∗2·07, an instance of ∗1·3 |
| 5 | $p \supset p$ | Apply ∗1·11 to lines 3 and 4 |

The [Section A transcription](https://en.wikisource.org/wiki/Russell_%26_Whitehead%27s_Principia_Mathematica/Part_1/Section_A) explains why some later demonstrations omit the rule citation. Recognizing that convention helps distinguish a step a reader can supply from a gap that needs a new argument.

**Try it.** Find `*2.08` in the [CSV](ledger/ledger-m1.csv). Its four direct dependencies match the four distinct citations above. Search [Solution.lean](Solution.lean) for `Principia.PM_2_08` to compare the machine-checked derivation with the five lines above.

## Three questions for every proof

| Question | What we will publish |
| --- | --- |
| What did the authors print? | The edition, page, original notation, interpretation and any variants |
| What did their rules establish? | A checked derivation, including substitutions, implicit steps and assumptions |
| How does the result read today? | A modern counterpart and a proof of the connection wherever possible |

The distinction matters most when the foundations change. A modern proof may use choice or an infinite domain without drawing attention to it. We will track the assumptions used in the historical derivation separately from the axioms Lean reports. Proving that an assumption is **necessary** requires an additional argument.

## Inside the first milestone

| Volume I | Printed pages | Entries |
| --- | ---: | ---: |
| ∗1 · Primitive ideas and propositions | 95–101 | 11 |
| ∗2 · Immediate consequences | 102–113 | 68 |
| ∗3 · Logical product | 114–119 | 28 |
| ∗4 · Equivalence and formal rules | 120–127 | 61 |
| ∗5 · Miscellaneous propositions | 128–131 | 38 |
| **Total** | **95–131** | **206** |

The [original source review](ledger/ledger-m1.md) records the page checks and earlier corrections. In the CSV, `page` gives the printed page and `page_pm_mats` preserves the index reference. Their difference varies. Some statements already incorporate corrections, so consult the accompanying notes before quoting a line as printed.

## From deduction to arithmetic

| Milestone | Text | Research focus |
| --- | --- | --- |
| **M1** | I · ∗1–∗5 | Derivations complete; historical review of Section A open |
| **M2** | I · ∗9–∗14, ∗20–∗25 | Orders, reducibility, descriptions, classes and relations ([provisional](#provisional-work--9-to-37)) |
| **M3** | I · ∗30–∗38, ∗40–∗43 | Relational operations, products and sums (∗30–∗37 [provisional](#provisional-work--9-to-37)) |
| **M4** | I · ∗50–∗56, ∗60–∗65, ∗70–∗74 | Couples, relative types and similarity |
| **M5** | I · ∗80–∗85, ∗88 | Selections and the multiplicative axiom |
| **M6** | I · ∗90–∗97 | Inductive relations and the Volume I report |
| **M7–M8** | II and III | Reconstruct each volume in printed order |
| **M9** | Second edition | Compare the new introduction, appendices and revisions |

We follow the original numbering, including its gaps. Each section closes with a report listing checked results, repairs and unresolved questions. Later corrections remain visible beside the original readings.

## Research infrastructure

- [Milestone roadmap](ROADMAP.md) — planning scenario, exit criteria, baseline census and dependencies.
- [Evidence register](EVIDENCE.md) — work done so far, its assumptions and checks, failed approaches and what needs independent replication.
- [Research governance](Research/README.md) — independent machine-verification and historical-review tracks, discrepancy and attempt registers, and release conventions.
- [Formalization architecture](Principia/README.md) — one repository for all three volumes; root comparator modules remain unchanged for compatibility.
- [Citation metadata](CITATION.cff) — cite a specific commit or release, not progress claims without evidence.
- [Licensing](NOTICE) — Apache-2.0 for the Lean code and scripts; CC BY 4.0 for the project's own editorial material. The text of *Principia Mathematica*, scans and third-party works are excluded.

## How to participate

- **Read a page.** Compare a scan with its [ledger entry](ledger/ledger-m1.csv). Start with ∗2·52 on p. 112, where the ledger records a correction.
- **Check an argument.** Trace a substitution or explain an omitted step in the authors’ notation.
- **Build the formalization.** Begin with the [verification standard](METHOD.md) and review the [current setup](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed/forge).

See [Contributing](CONTRIBUTING.md) for a submission template and [Research notes](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed/notes) for the audit, open questions and source guide.

---

**Project lead** · [Jack Richardson](https://github.com/JackRichardson99)  
**Editorial record** · AI contributions are disclosed individually.
