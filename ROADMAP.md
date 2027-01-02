# Research programme roadmap

[Project overview](README.md) · [Method](METHOD.md) · [Research index](Research/README.md) · [Live issues](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues)

This roadmap is a planning document, not a verification certificate. It keeps the definitions of M1–M9 in the [overview](README.md#from-deduction-to-arithmetic). Effort ranges are provisional person-hours of remaining research, not booked work or measured agent time; review and hard proof problems may exceed them. Actual hours are not known for past sessions.

## Volume I schedule and release criteria

**Planning scenario: December 2027 to June 2028, if work restarts in January 2027.** This is arithmetic on assumed durations. It is not a forecast, because no working hours have been measured, and it is not a deadline. Revised 2 January 2027.

| Case | Assumption | Release |
| --- | --- | --- |
| Base | 50 uninterrupted weeks from Monday 4 January 2027 | 17 December 2027 |
| Base and 10 weeks | some revision of the foundations or of the routes | late February 2028 |
| Base and 25 weeks | longer revision, or waiting for reviewers | June 2028 |

All three assume 10–20 focused hours a week, no holidays, and reviewers who are available when a milestone needs them. The base case is therefore the earliest date, not the likely one. The allowance of 10–25 weeks is a judgment and has no measurement behind it.

**What the window covers.** It is for a *provisional release*: every starred chapter of Volume I proved, or listed as an exception, with the open fidelity questions stated. An *independently reviewed edition* needs human readers who did not take part in the work. None is recorded so far, so it has no date. The project lead decides which of the two a release announces.

| Stage | Pages, 1910 | Weeks | Earliest finish | Main work |
| --- | --- | ---: | --- | --- |
| M1 · ∗1–∗5 | 94–131 | 4 | Jan 2027 | Review the 67 revised proofs first and record exceptions across all 189 theorem entries. |
| M2 · ∗9–∗14, ∗20–∗25 | 132–243 | 12 | Apr | Resolve or bound the partial ∗9·6–∗9·63 results. Document types, orders and reducibility across the 434 later propositions. |
| M3 · ∗30–∗38, ∗40–∗43 | 244–344 | 8 | Jun | Audit the 468 existing propositions. Inventory and reconstruct ∗38 and ∗40–∗43. |
| M4 · ∗50–∗56, ∗60–∗65, ∗70–∗74 | 345–499 | 9 | Aug | Check couples, relative types and similarity against the reviewed relation theory. |
| M5 · ∗80–∗85, ∗88 | 500–568 | 6 | Oct | Distinguish use of the multiplicative axiom from necessity. |
| M6 · ∗90–∗97 | from 569 | 7 | Nov | Complete inductive relations and reconcile the Volume I inventory. |
| Release review | – | 4 | Dec | Replay a pinned revision and publish source comparisons, dependencies and all exceptions. |

### Where the plan is tight

- **Review time.** The base case is 500–1,000 hours. M2 and M3 have 200–400 of them. Spread over their 902 existing propositions alone, that is 13 to 27 minutes each, with nothing left for ∗9–∗13, ∗38 or ∗40–∗43. A complete reading of every route does not fit. Either the review is sampled, and says so, or the weeks grow.
- **M1.** Four weeks are 40–80 hours. The older task table below asks for 77–154, though part of that work has been done since.
- **M4–M6.** They cover more than half of the pages of the numbered chapters and have no inventory yet. Their weeks are placeholders until each chapter has been counted from the page.
- **Order of work.** M2 supports M3, and M3 supports M4–M6. A change in the calculi of ∗9–∗13, in the encoding of classes and relations, or in the reading of a notice can reopen later chapters.
- **People.** Independent reading, rulings by the project lead and a second copy of the 1910 volume do not depend on weekly hours.
- **Technical debt.** The [known faults of the graph checker](Research/Dependencies/graph/README.md#known-limits-found-by-codex-on-30-december-2026-and-not-mended) should be mended before it is used for new chapters. The graph still reads one unmerged pull request from GitHub. Lean is pinned at 4.35.0, and an upgrade needs its own replay.

Recalculate after four working weeks, from hours per reviewed entry, disputed cases reopened, reviewer availability and the source census. A later restart shifts every date.

### Exit criteria

Proposed on 2 January 2027 for the project lead to confirm. **A milestone closes only when a dated report shows all of these at one pinned commit:**

1. **Inventory.** Every numbered item in its chapters has one record, and a second count from the page agrees.
2. **Proof.** Every proposition has a machine-checked proof, or is on the exceptions list with its reason: refuted as printed, open, or not formalized. No `sorry` and no undeclared axiom.
3. **Assumptions.** For every result the record names the calculus, its primitive propositions and the Lean axioms, and keeps “sufficient” apart from “necessary”.
4. **Fidelity.** Every proposition has a local class and an inherited one, or a stated reason for having none. Every PARTIAL or UNRESOLVED route has a written disposition: mended, accepted with its reason, or left open.
5. **Page reading.** All statements and definitions have been compared with the page by a human reader who did not write the proofs. For demonstrations the number read and the way they were chosen are stated.
6. **Replay.** The workflows pass at that commit, and someone else has replayed it from a clean checkout.

If criterion 5 is not met, the milestone may be reported as *provisionally complete*, in those words.

| Milestone | In addition |
| --- | --- |
| M1 | All 206 items have a reviewer's decision, among them the 67 rewritten proofs, ∗4·32, and the 17 definitions, primitive propositions and rules. The 1912 errata are recorded. |
| M2 | The definitions of the calculi are reviewed. A reading of ∗9·1 is chosen, or the alternatives are published side by side. ∗9·6–∗9·63 are settled for orders or listed as exceptions. ∗9–∗13 are classed, or the report says why not. The 91 PARTIAL routes and ∗14·3 have dispositions. |
| M3 | The readings of pp. 272 and 308 are accepted or refused in writing and the figures recomputed. The 260 PARTIAL and 7 UNRESOLVED routes of ∗30–∗37 have dispositions. ∗38 and ∗40–∗43 meet the criteria above. |
| M4 | The treatment of relative types and typical ambiguity in ∗63–∗65 is written down and reviewed before the chapters that use it are closed. |
| M5 | Every result that uses the multiplicative axiom says so. Necessity is claimed only where it is proved. |
| M6 | The treatment of the ancestral relation is reviewed. The inventories of M1–M6 together account for every starred number of Volume I. |
| M7, M8 | The same criteria for Volumes II and III, after a census and a check of what they take from earlier volumes. No dates. |
| M9 | A register of textual variants between the editions, and a census of the new introduction and appendices. No dates. |

### Outside the milestones

M1–M6 cover every starred chapter of Volume I. They do not cover the preface, the Introduction (Chapters I–III), the summaries of parts and sections, the Note to Section D (p. 314) or the lists and errata at the front and back. The Introduction explains types, reducibility and incomplete symbols, on which M2 depends. The release report should say whether this text is transcribed, used only as a source for interpretation, or left out.

### If a reconstruction fails

An item that resists does not hold up its chapter. Record the attempts and where they stopped, put it on the exceptions list, and mark every later result that needs it. Call it underivable only if that is proved for a named calculus. If a printed statement is refuted, give the counterexample and the emendation with its authority, and keep the printed form on record.

### Before publication

- Pin the release commit, its workflow runs and the toolchain.
- Publish the exceptions list, the class tables with inherited figures, and the provisional readings in force.
- Check [CITATION.cff](CITATION.cff), [NOTICE](NOTICE) and the credits of every contributor and AI system.
- Have the release text read by someone outside the project, for the claims it makes.

The [governance page](Research/Methodology/README.md#release-and-reproducibility) has the release conventions. See the [evidence register](EVIDENCE.md) before repeating work. The task estimates below are historical records and are not part of this schedule. Volumes II–III and the second-edition material remain unscheduled.

## Historical baseline — 20 December 2026

At [`18a14c9`](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/18a14c93ed0c2667229beca59f119d443aba0fb3), the merge of [#13](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/13), the [Comparator run](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50578686073) is successful. The Section A CSV contains 206 entries and 560 historical dependency references. Its 189 `proved` theorem rows are the 189 numbered theorem targets in `comparator.json`; the two other theorem targets are controls or editorial readings. Six definitions are compared separately.

| Chapter | Numbered items | Theorem targets checked | Remaining theorem entries | Non-theorem entries |
| --- | ---: | ---: | ---: | ---: |
| ∗1 — primitive ideas | 11 | 0 | 0 | 11 |
| ∗2 — immediate consequences | 68 | 67 | 0 | 1 |
| ∗3 — logical product | 28 | 26 | 0 | 2 |
| ∗4 — equivalence and formal rules | 61 | 58 | 0 | 3 |
| ∗5 — miscellaneous | 38 | 38 | 0 | 0 |
| **Section A** | **206** | **189** | **0** | **17** |

The 189 theorem entries include ∗3·03, a meta-rule in form. All 189 are machine-checked, not independently adjudicated as historically faithful. See the [close report](SECTION-A.md). Of 11 ∗1 entries, the ledger records ten `stated` and one `todo` (∗1·72, modeled without a declaration of its own); see the [∗1 representation audit](CHAPTER-1.md). Do not count them as new theorems.

## M1 — Volume I, Section A (proofs merged, review open)

| Task | Issue | State | Remaining estimate | Dependency / exit condition |
| --- | --- | --- | ---: | --- |
| M1a — harden reproducibility | [#1](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/1) | Working infrastructure; improvements proposed | 2–4 h | Green clean-checkout comparator and metadata validation; no changed coverage |
| ∗1 — foundation review | [#2](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/2) | Dispositions proposed in [CHAPTER-1.md](CHAPTER-1.md); review pending | 4–8 h | Explain each primitive/rule and its limitations |
| ∗2 — historical review | [#3](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/3) | Proofs checked; editorial review open | 8–16 h | Visual collation and direct/expanded/alternative audit |
| ∗3·01–03 pilot | [#4](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/4) | Merged; independent review pending | 3–6 h | Explicit definitions and rule, ∗3·03 derivation and E-003 report |
| Remaining ∗3 | [#5](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/5) | All 25 machine-checked ([CHAPTER-3.md](CHAPTER-3.md)); [first AI-assisted collation](SECTION-A-COLLATION.md) done, independent review pending | 12–24 h | Pilot and required ∗1–∗2 results |
| ∗4 | [#6](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/6) | All 58 machine-checked ([CHAPTER-4.md](CHAPTER-4.md)); [first AI-assisted collation](SECTION-A-COLLATION.md) done, independent review pending | 28–56 h | Relevant ∗3 and earlier dependencies |
| ∗5 / Section A close | [#7](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/7) | All 38 machine-checked ([CHAPTER-5.md](CHAPTER-5.md)); close report in [SECTION-A.md](SECTION-A.md); first AI-assisted collation done, independent review pending | 20–40 h | Relevant ∗1–∗4 dependencies; 206-entry disposition |
| **M1 subtotal** | | | **77–154 h** | Includes remaining infrastructure and editorial work |

The estimates date from 18 December, before the ∗3–∗5 proofs were finished, and have not been revised. They are planning assumptions, not promises.

## Later milestones

| Milestone | First-edition scope | Gate | Task estimate, December 2026 |
| --- | --- | --- | --- |
| M2 | I · ∗9–∗14, ∗20–∗25 | M1 report; explicit foundational encoding decision | 8–16 h design spike [#8](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/8), started in [Research/M2](Research/M2/README.md); **provisional work on `main`**, see below |
| M3 | I · ∗30–∗38, ∗40–∗43 | Stable relation/class layer | TBD after source census |
| M4 | I · ∗50–∗56, ∗60–∗65, ∗70–∗74 | Stable relational operations | TBD |
| M5 | I · ∗80–∗85, ∗88 | Explicit multiplicative axiom; dependence vs necessity | TBD |
| M6 | I · ∗90–∗97 | Inductive relation architecture; Volume I report | TBD |
| M7 | II | Volume I interface and full source inventory | TBD |
| M8 | III | Volume II interface and full source inventory | TBD |
| M9 | Second-edition new introduction and appendices/revisions | Baseline editions and textual variation register | TBD |

### M2 and M3, provisional — 31 December 2026

`main` now has work on every chapter of M2, ∗9–∗14 and ∗20–∗25; ∗9·6 to ∗9·63 are only partly formalized. It was merged on 31 December 2026 as provisional work and is not independently verified. Codex, another AI, reviewed the older work beneath the chapters, mainly its definitions, statements and assumptions: 3 of the 45 M2 files that the chapters use in full and the rest in part, and 38 M3 files in part. The other 65 M2 files are experimental, with selected statements reviewed and proofs not independently reviewed. [What was read, file by file](Research/REVIEW-STATUS.md). The [review package](handover/cc-190/CC-190-REVIEW-PACKAGE.md) is the place to start, and the [tracker](VOLUME-I-TRACKER.md#where-each-part-stands) lists the work by chapter. Before M2 can close:

- the definitions of the calculi need review, since every result depends on them;
- the encoding is still to be settled. The reading of ∗9·1 used for now is a provisional working choice, and the alternatives are kept;
- the 91 routes classed PARTIAL and the one UNRESOLVED need a disposition;
- the page readings need a second reader and, at a few places, a second copy of the first edition;
- the older work needs a full reading: Codex reviewed its statements and only part of its proofs.

M3 has begun, on the same provisional footing:

| Chapter | Propositions | EXACT | EXACT-ANALOGUE | RECONSTRUCTED | PARTIAL | UNRESOLVED | Pull request |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| ∗30 | 31 | 25 | 0 | 0 | 6 | 0 | [#229](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/229) |
| ∗31 | 25 | 9 | 2 | 0 | 14 | 0 | [#232](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/232) |
| ∗32 | 38 | 6 | 10 | 0 | 22 | 0 | [#234](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/234) |
| ∗33 | 69 | 7 | 7 | 6 | 48 | 1 | [#237](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/237) |
| ∗34 | 53 | 15 | 2 | 4 | 32 | 0 | [#239](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/239) |
| ∗35 | 97 | 20 | 13 | 0 | 58 | 6 | [#241](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/241) |
| ∗36 | 23 | 12 | 0 | 0 | 11 | 0 | [#243](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/243) |
| ∗37 | 132 | 35 | 28 | 0 | 69 | 0 | [#245](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/245) |

The first-edition body remains the formalization base; log variants alongside propositions now, rather than delaying them until M9. Milestone ranges preserve gaps in the original numbering and are not a claim of complete coverage of any omitted matter. Each milestone begins with a census and ends with a reproducible release candidate and independent editorial review.

## Next steps

1. Independent review of Section A, beginning with ∗4·32 and the 67 proofs rewritten since the close report.
2. Independent review of ∗9–∗25 in the order given in §10 of the [review package](handover/cc-190/CC-190-REVIEW-PACKAGE.md), then ∗30 to ∗37, with the proofs of ∗37 that Codex did not read first.
3. Decide on the pull requests that were left out: [#10](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/10), [#43](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/43), [#176](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/176) and [#192](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/192).
4. Inventory ∗38 from the printed pages before its proofs are attempted.

[Research tracking and governance](Research/Methodology/README.md) specifies review states, working issue fields and release gates. AI assistance: ChatGPT drafted this roadmap under the project lead's direction. Claude brought it up to date on 29 and 30 December 2026, and revised the schedule and added the exit criteria on 2 January 2027.
