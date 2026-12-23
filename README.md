<div align="center">

**1910 · 1912 · 1913**

# Principia Mathematica
### Formally Verified

*A critical edition of Alfred North Whitehead and Bertrand Russell’s* Principia Mathematica *in Lean 4*

[Research project](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed) &nbsp; · &nbsp; [Volume I tracker](VOLUME-I-TRACKER.md) &nbsp; · &nbsp; [Proposition ledger](ledger/ledger-m1.csv) &nbsp; · &nbsp; [Research notes](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed/notes) &nbsp; · &nbsp; [Roadmap](ROADMAP.md) &nbsp; · &nbsp; [Contribute](CONTRIBUTING.md)

</div>

---

> **Review update · 18 December 2026** — [PR #13](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/13) includes the ∗3 pilot and all 122 entries beyond ∗2. The [candidate passed CI for 189/189](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50407403189). The [review queue](VOLUME-I-TRACKER.md#review-queue) lists 24 reconstructions and 13 variants. The progress and next steps below describe the merged branch.

**Can we reconstruct the arguments of *Principia Mathematica* using the rules Whitehead and Russell gave their readers?** This project follows the first edition page by page. For every numbered item, the aim is to connect the printed text to a precise statement, a record of its dependencies and a proof that another reader can check.

> **Volume I  ·  The theory of deduction**  
> **All 189 Section A theorem entries verified in Lean 4 (100%).** The [ledger](ledger/ledger-m1.csv) maps 206 entries on pages 95–131 and records 561 dependency references (560 as filled from PM-MATS, with the ∗3·3 entry corrected on 23 December 2026; see [ledger/corrections](ledger/corrections/STAR-3-3-DEPENDENCIES.md)). The other 17 entries are definitions, primitive propositions and rules.

## Verification status · 18 December 2026

The [comparator configuration](comparator.json) lists **191 theorem targets**: the 67 numbered theorems of ∗2, all 26 of ∗3 (including the derived rule ∗3·03), all 58 of ∗4, all 38 of ∗5, a detachment control and a separate proof of the printed variant of ∗2·06. It separately compares six definitions: ∗2·33, ∗3·01, ∗3·02, ∗4·01, ∗4·02 and ∗4·34. The [∗3 pilot run](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50372030948) checked the first 70 targets; [GitHub Actions](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/workflows/comparator.yml) holds the run for each later revision. Historical review remains independent of machine verification.

**How to read ∗2·33.** On [page 110 of the first edition](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/132) and page 105 of the second, the authors abbreviate $(p \lor q) \lor r$ as $p \lor q \lor r$. Both Lean modules encode that grouping as `disj (disj p q) r`. Changing the grouping takes a separate argument. Proposition ∗2·32 goes from left to right and ∗2·31 goes from right to left. The ledger records this definition separately from the 67 theorems.

**All 67 numbered theorems in ∗2 now have checked derivations.** The last three are ∗2·83, ∗2·85 and ∗2·86 on page 113. In ∗2·83, two implications under the same hypothesis compose. In ∗2·85, the reconstruction makes explicit how Add places the first line under the hypothesis ¬p. Substituting ¬p for p then yields ∗2·86. Lean, Nanoda and Con-Ron accepted the solution. Lean reported no axiom dependencies for these three proofs.

To inspect a result, compare its statement in [Challenge.lean](Challenge.lean) with its derivation in [Solution.lean](Solution.lean). The [verification script](verify.sh) also tests that changing a conclusion causes comparison to fail. [GitHub Actions](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/workflows/comparator.yml) records subsequent runs.

**All 26 theorems of ∗3 now have checked derivations.** The definitions ∗3·01 and ∗3·02 and the derived rule ∗3·03 are reconstructed in the [pilot report](CHAPTER-3-PILOT.md), and the [∗3 chapter report](CHAPTER-3.md) covers ∗3·1–∗3·48, from Simp and Exp to the *praeclarum theorema* ∗3·47. None of them depends on a Lean axiom. Those 25 proofs were reconstructed from the printed statements and citations and have not yet been collated against the page images; the report classifies each one and lists four to check first. **All 58 theorems of ∗4 now have checked derivations too.** The [∗4 chapter report](CHAPTER-4.md) introduces the derived rules for using equivalences, which Whitehead and Russell apply without numbering, and classifies every proof against its printed citations; seven take a different route and are listed for collation. **All 38 theorems of ∗5 now have checked derivations, so every theorem entry of Section A is machine-checked.** The [∗5 chapter report](CHAPTER-5.md) adds six more derived rules and classifies every proof; 13 take a different route from the printed one and are listed for collation. The [Section A close report](SECTION-A.md) gives the census of all 206 entries, the evidence and the limits of the model. What remains for M1 is historical: collating ∗3–∗5 against the page images, the dispositions of the 17 non-theorem entries, and independent review. The ledger flags a missing citation to ∗2·38 in the index for ∗2·8, while the [research notes](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed/notes) explain steps supplied in reconstruction.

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
| **M1** | I · ∗1–∗5 | Complete the remaining derivations and audit the printed dependencies across Section A |
| **M2** | I · ∗9–∗14, ∗20–∗25 | Orders, reducibility, descriptions, classes and relations |
| **M3** | I · ∗30–∗38, ∗40–∗43 | Relational operations, products and sums |
| **M4** | I · ∗50–∗56, ∗60–∗65, ∗70–∗74 | Couples, relative types and similarity |
| **M5** | I · ∗80–∗85, ∗88 | Selections and the multiplicative axiom |
| **M6** | I · ∗90–∗97 | Inductive relations and the Volume I report |
| **M7–M8** | II and III | Reconstruct each volume in printed order |
| **M9** | Second edition | Compare the new introduction, appendices and revisions |

We follow the original numbering, including its gaps. Each section closes with a report listing checked results, repairs and unresolved questions. Later corrections remain visible beside the original readings.

## Research infrastructure

- [Milestone roadmap](ROADMAP.md) — baseline census, current issues, dependencies and provisional effort estimates.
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
