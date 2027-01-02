# Volume I evidence register

What has been done on Volume I, at which revision, on what assumptions, how far it was checked and what is still open. Read it before starting a piece of work. The linked records are the evidence. This page is a guide to them and proves nothing by itself.

**Revision.** Everything below describes [`6e09e76`](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/6e09e76764ee7e3939bcc9a2c50367e78a5dee93), the integration of 31 December 2026, unless another commit is named. **Edition.** The first, 1910, by its printed page numbers. **Standing.** Drafted with AI assistance; last revised 2 January 2027. No independent human review of the mathematics or of the page readings is recorded in this repository.

## Terms

| Term | What it means here | What it does not mean |
| --- | --- | --- |
| Machine-checked | Lean accepts the proof of the stated theorem | that the statement, or the calculus it is about, is what the authors meant |
| Local class | how closely a proof follows the printed demonstration of its own proposition | anything about the propositions it cites |
| Inherited class | the weakest local class among the classified routes that it goes back to | a judgment on ∗1–∗13, which have no classes of this kind |
| Reviewed by Codex | another AI read the records, and the Lean text in part, without running Lean or seeing page images | independent human review |
| Provisional | may be quoted only with that word | that an error is known |
| Merged | on `main` | reviewed or verified |

Propositions, definitions, Lean declarations, comparator targets and routes are different units. Never add them together.

## Work completed

| Text and pages | Result | Provisional? | Records | Outstanding |
| --- | --- | --- | --- | --- |
| ∗1–∗5, pp. 94–131 | 206 numbered items: 189 theorem entries, all with proofs, and 17 definitions, primitive propositions and rules. Since `18a14c9`, 67 proofs were rewritten, 30 of them with other references, and no statement changed. | Proofs machine-checked; fidelity not independently reviewed | [Ledger](ledger/ledger-m1.csv), [report](SECTION-A.md), [collation](SECTION-A-COLLATION.md) | Independent review of the 67 proofs, with ∗4·32 first, and of the 17 other items. ∗1·72 has no declaration of its own. |
| ∗9–∗11, pp. 132–167 | Derivations in several calculi kept side by side | Yes | [∗9–∗11](handover/cc-012/CLAUDE-CODE-HANDOVER.md), [calculi compared](handover/cc-155/COMPARISON.md) | Definitions of the calculi. ∗9·6–∗9·63 are stated in Lean only for what they say of types, as typing conditions; what they say of orders is open. ∗10·221, on significance, has no theorem of its own. No fidelity classes. |
| ∗12, ∗13, pp. 168–180 | A calculus with orders; ∗13 sorted by the assumptions used | Yes | [Orders](handover/cc-065/CC-065-HANDOVER.md), [∗13](handover/cc-120/CC-120-HANDOVER.md) | The reading of order and type. No fidelity classes. |
| ∗14, ∗20–∗25, pp. 181–243 | 434 propositions proved and classed | Yes | [Review package](handover/cc-190/CC-190-REVIEW-PACKAGE.md), [standard](handover/fidelity-standard/STANDARD.md) | 91 PARTIAL routes and ∗14·3 |
| ∗30–∗37, pp. 244–310 | 468 propositions proved and classed | Yes | `ROUTES.md` in [∗30](handover/star30/ROUTES.md), [∗31](handover/star31/ROUTES.md), [∗32](handover/star32/ROUTES.md), [∗33](handover/star33/ROUTES.md), [∗34](handover/star34/ROUTES.md), [∗35](handover/star35/ROUTES.md), [∗36](handover/star36/ROUTES.md), [∗37](handover/star37/ROUTES.md) | 260 PARTIAL and 7 UNRESOLVED routes |
| ∗38–∗97 | None | – | – | Everything |

Some propositions are proved in an emended form. Each section's records name them, and the [README](README.md#provisional-work--9-to-37) lists those of ∗22–∗37.

## Assumptions

- **Two kinds of axiom.** A Lean axiom is used by the proof in Lean. A primitive proposition such as ∗12·1 is a rule or premiss of the calculus that the proof is about. An empty list of Lean axioms says nothing about the second kind.
- **∗9.** The reading of ∗9·1 in use, `Prac`, is a [provisional working choice](handover/cc-177/PRAC-ADOPTED.md). It is not claimed to be the authors' calculus. The alternatives are kept.
- **∗14, ∗20–∗25 and ∗30–∗37** are proved in a typed calculus with ∗12·1 and ∗12·11. Conditions such as a well-formed context with enough letters of every type are premisses of the theorems.
- **Comprehension by order.** In ∗37, all 132 propositions follow from ∗12·1 and ∗12·11. For 66 of them comprehension by order was also shown to be enough, without reducibility, **if** all terms are of one type and the letters named in [`DERIVABILITY.csv`](handover/star37/DERIVABILITY.csv) have predicative functions. The other 66 were not examined. Nothing shows that reducibility is necessary for those ([∗37, §5](handover/star37/ROUTES.md#5-derivability)).
- **Vacuous results.** Nine older theorems assume a condition that holds only where there is no model. They are [marked as vacuous](Research/REVIEW-STATUS.md).

## The 902 classified routes

They cover ∗14, ∗20–∗25 and ∗30–∗37. ∗1–∗13 and ∗38 onwards are outside this count, so it gives no percentage for Volume I.

| | Routes | EXACT | EXACT-ANALOGUE | RECONSTRUCTED | PARTIAL | UNRESOLVED |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| ∗14, ∗20–∗25 | 434 | 193 | 129 | 20 | 91 | 1 |
| ∗30–∗37 | 468 | 129 | 62 | 10 | 260 | 7 |
| **All** | **902** | **322** | **191** | **30** | **351** | **8** |

**An EXACT route can rest on weaker ones.** Of the 322, 185 inherit PARTIAL through the printed citations and 214 through the expanded graph, which adds references the authors say they omit. A further 25 inherit UNRESOLVED, the same 25 in both. Quote the 322 only with these figures ([how they are defined](Research/Dependencies/graph/INHERITED-FIGURES.md)).

**Twenty-six classes rest on two provisional readings.** Codex accepted them and the project's coordinator adopted them. The project lead has not yet ruled on them in writing here.

| Passage | Reading | Classes resting on it | If refused |
| --- | --- | --- | --- |
| p. 272, notice | Certain final steps, such as ∗11·11 with ∗21·43, are omitted from here on. | 16 in ∗35 (9 EXACT, 7 EXACT-ANALOGUE) and 2 in ∗37 (·8 ·81) | these 18 become PARTIAL |
| p. 308, running text | The remark that E! holds “in virtue of ∗32·12·121” serves as a citation for what follows it. | 8 in ∗37 (·702 ·703 ·706 ·707 ·708 ·709 ·712 ·713) | these 8 become PARTIAL |
| Both | | 26 | 312 EXACT, 175 EXACT-ANALOGUE, 30 RECONSTRUCTED, 377 PARTIAL, 8 UNRESOLVED |

The notices of pp. 257 (tacit use of ∗20·57) and 291 are applied as well, but no local class rests on them. The notice of p. 221 is older and part of the [standard](handover/fidelity-standard/STANDARD.md).

**∗37** has 132 propositions (35 EXACT, 28 EXACT-ANALOGUE, 69 PARTIAL) and 6 definitions. Of the 35, 24 inherit PARTIAL through the printed citations, 27 through the expanded graph, and 2 inherit UNRESOLVED. Without both readings 79 would be PARTIAL. Its 513 listed declarations include supporting lemmas and are not a count of propositions.

## The mark at ∗2·52

Two questions are easily confused.

- **What the proposition says is settled.** It is ∼(p ⊃ q) .⊃. ∼p ⊃ ∼q. The authors' errata to Volume I, printed in Volume II (1912), p. viii, correct “p ⊃ ∼q” to “∼p ⊃ ∼q”. They also move two references by one number, ∗5·11 from ∗2·51 to ∗2·5 and ∗5·12 from ∗2·52 to ∗2·51. The argument and the 1963 printing agree with the corrected formula.
- **Where the mark on p. 112 comes from is open.** The scan of the 1910 copy used here has a mark before the second p. Whether it was printed or added by hand in that copy needs another 1910 copy. The errata do not decide it ([ledger notes, E-002](ledger/ledger-m1.md)). A contribution by skishore23 on this entry, [#43](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/43), compares the 1925 printing and is waiting for a decision.

## Checks performed

| Check | Result | Limit |
| --- | --- | --- |
| [Comparator workflow at `6e09e76`](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/52871452512) | Passed, 31 December 2026. It builds the Lean files, compares the 191 targets and 6 definitions of Section A with Lean, Nanoda and Con-Ron, and compares the recorded axiom reports of ∗9–∗37. | Nanoda and Con-Ron are used for Section A only. Lean checks proofs, not readings. |
| [Dependency graph workflow](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/52866652553) | Passed on the same commit. It compiles the pinned checkpoints together and regenerates the graph and its class counts. | It checks the audits against their own citations, not against the page. Some [known faults of the checker](Research/Dependencies/graph/README.md#known-limits-found-by-codex-on-30-december-2026-and-not-mended) are not mended. |
| Record count, 2 January 2027 | A count written separately from the repository's programs gave the same numbers of entries, routes, classes, inherited classes and declarations as this page. | It reads tables. It is no Lean build and no reading of pages. |
| Page readings | [One copy of 1910 and the 1912 errata](handover/page-readings/CC-186-187-PAGE-REVIEW.md), read by Claude. Pp. 269–310 were read twice, both times by Claude. | The second reading is not independent. Most other pages were read once, and a few only in transcription. |
| Codex reviews | [Sixteen exchanges](reviews/codex/README.md), and [what was read in the older files](Research/REVIEW-STATUS.md) | No Lean run and no page images. ∗37: all statements, selected proofs. |

## Still to be replicated independently

Repeating these is not wasted work, provided someone else does it with their own evidence.

1. Section A against the page: the 67 rewritten proofs, ∗4·32 first, then the rest.
2. The definitions of the calculi, on which every result after ∗5 depends.
3. Statements and demonstrations of ∗9–∗37 against the page, by a human reader and, at the places listed in the records, on a second copy of 1910.
4. The readings of pp. 272 and 308, on their own merits, before the 26 routes are looked at.
5. The 214 EXACT routes with a PARTIAL route behind them, separately from local discrepancies.
6. Lean replay of a pinned revision on a machine outside this project.

## Approaches that failed

A failed attempt does not show that something cannot be derived. Where non-derivability is proved, the record names a theorem.

| Subject | Outcome | Record |
| --- | --- | --- |
| Strength of `Prac`, and ∗9 with more letters | four attempts that did not work; what was proved is in the same file | [§4](handover/cc-177/STRENGTH-LIMITS.md#4-tried-and-what-did-not-work) |
| `Trace`, `XTrace` and `GTrace` compared | six attempts; two inclusions recorded as open | [§4](handover/cc-189/TRACE-COMPARISON.md#4-tried-and-what-did-not-work) |
| Soundness of `Trace` from `StepsHold` | withdrawn: the condition has no model | [corrections](Research/M2/CORRECTION-NOTICES.md) |
| ∗25·37 and ∗25·412 as printed | refuted in Lean; the 1912 errata correct both | [∗25, §5](handover/star25/ROUTES.md) |
| ∗14·3 on two wider readings | does not settle what is meant | [record](handover/fidelity-standard/STAR14-3.md) |
| A second copy of the 1910 printing of Volume I | none found that could be opened | [§1](handover/page-readings/CC-186-187-PAGE-REVIEW.md) |
| Tools and early programmes | dated lists | [December 2026](handover/FAILED-APPROACHES.md), [Programme II](handover/programme-ii/FAILED-APPROACHES.md) |

## Evidence that is not here

- No second physical copy of the 1910 volume, and no human reader's record, is in the repository.
- The notes on the literature are [held privately](handover/cc-190/CC-190-REVIEW-PACKAGE.md#2-state-of-the-other-assignments), and so are [three archives](handover/OPEN-QUESTIONS.md) that the project lead has mentioned. Nothing on this page relies on them. Do not reconstruct them, and ask the project lead before starting on a question that the repository lists as open.
- Eight pull requests were [left out of `main`](handover/README.md#what-was-left-out), with reasons. The graph reads one of them, [#192](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/192), at a fixed commit.
- The [pull request table](handover/PULL-REQUESTS.csv) lists the 227 that were open at the integration, from #10 to #246. Earlier merged ones are not in it. [#247](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/247) describes the state before the integration and is superseded by this page. [#249](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/249), on the 1912 errata in Section A, was an open draft on 2 January 2027.

## Reproduce the counts

Run from the repository root at the revision above with Python 3. This counts records only. A Lean replay and independent inspection of the pages are separate checks.

```python
import csv
from collections import Counter
from pathlib import Path

def census(file, key, *fields, where=None):
    with Path(file).open(encoding="utf-8", newline="") as source:
        rows = list(csv.DictReader(source))
    assert len({row[key] for row in rows}) == len(rows)
    for field in fields:
        kept = [row[field] for row in rows if not where or where(row)]
        print(len(kept), field, dict(Counter(kept)))

exact = lambda row: row["local_class"] == "EXACT"
graph = "Research/Dependencies/graph/"
census("ledger/ledger-m1.csv", "pm_id", "kind")
census(graph + "fidelity.csv", "number", "local_class")
census(graph + "fidelity.csv", "number", "inherited_class", "inherited_class_with_omitted", where=exact)
census("handover/star37/ROUTE-CLASSES.csv", "number", "local_class")
census("handover/star37/VERIFIED-DECLARATIONS.csv", "declaration", "axioms")

for file, page in (("notice-routes.csv", "notice_page"), ("text-citations.csv", "page")):
    with Path(graph + file).open(encoding="utf-8", newline="") as source:
        print(Counter((r[page], r["local_class"]) for r in csv.DictReader(source) if r["class_rests_on_it"] == "yes"))
```

Expected, in order:

- 206 ledger items: 189 theorems, 7 definitions, 5 primitive propositions, 5 primitive rules.
- 902 routes: 322, 191, 30, 351 and 8, as in the table above.
- Among the 322 EXACT routes, 185 inherit PARTIAL and 25 UNRESOLVED; with the omitted references, 214 and 25.
- ∗37: 132 entries (35 exact, 28 exact analogues, 69 partial).
- ∗37: 513 declarations. The recorded axiom lists are empty for 45, contain `propext` and `Quot.sound` for 97, and include `Classical.choice` as well for 371.
- Classes resting on p. 272: 10 EXACT and 8 EXACT-ANALOGUE. On p. 308: 8 EXACT-ANALOGUE.

To rebuild the proofs, follow [`verify.sh`](verify.sh) for Section A. For ∗9–∗37, with Lean 4.35.0:

```sh
lake build Solution Challenge Calculus
python3 scripts/check_cc012.py
```

The second command compiles the research modules and compares each recorded axiom report. The [graph README](Research/Dependencies/graph/README.md#6-reproduction) has the commands for the graph.

## Before repeating an investigation

Match the proposition, edition and page, calculus, source revision and test performed. Reuse an existing result when these agree. Where they differ, record the difference and test the affected dependencies. Preserve independent replication as a distinct review with its own evidence. AI review, formal derivation and historical adjudication have separate records.

When you finish, add what you did here: the revision, the assumptions, the pages and copy read, the check run and its result, and what failed.
