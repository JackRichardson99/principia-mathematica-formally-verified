# Handovers

Claude's records of the work, by round and by section. AI-drafted, provisional and not independently verified.

**They are dated.** Each page says what was true on its day. "Nothing is merged", "draft only" and "not for merging" were true then. The work was merged on 31 December 2026 as provisional work, at Jack Richardson's request. **Merging was no review.** What Codex reviewed is in [reviews/codex](../reviews/codex/README.md).

## Start here

| For | Read |
|---|---|
| ∗9 to ∗25 as a whole | [Review package](cc-190/CC-190-REVIEW-PACKAGE.md) |
| ∗30 to ∗37 | `ROUTES.md` in `star30` to `star37` |
| How fidelity to the print is judged | [Standard](fidelity-standard/STANDARD.md) |
| What rests on what | [Dependency graph](../Research/Dependencies/graph/README.md) |
| Each open pull request and what became of it | [PULL-REQUESTS.csv](PULL-REQUESTS.csv) |

## What was left out

Eight pull requests are not in `main`. They stay on GitHub.

| | Why |
|---|---|
| [#10](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/10) | four wording changes on ∗3·03 (E-003) wait for an independent review |
| [#43](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/43) | contribution on ∗2·52, waits for a decision; no check has run |
| [#72](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/72) | adds nothing, newer versions of its files are here |
| [#167](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/167) | an older handover, superseded by #170 and the later logs. Its 22 files in `handover/cl-125` are not carried over and stay on the branch of #167 |
| [#173](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/173) | superseded, #179 has the same content |
| [#174](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/174) | #180 applies the same eight corrections; the ledgers agree. The approval is in the update of 23 December in its description and in its CORRECTIONS.csv |
| [#176](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/176) | context weakening for the six calculi, not reviewed |
| [#192](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/192) | XTrace against GTrace, further cases, not reviewed |

The dependency graph and the inventories also read #192, at `ad5fc30f`. They are evidence about a set of earlier commits, not about the files of `main` as they stand. To rebuild them, fetch that commit too: `git fetch origin ad5fc30f52b0f3c40cc0beac605fefbc499ed37e`.

## What has been superseded

Old pages keep their text. Where they say the following, the later finding holds.

| Older claim | Later finding |
|---|---|
| `Trace` is sound given `StepsHold`, and conservative over Section A by that route (CL-040, CL-041, CL-053) | The condition can only hold where there is no model, so these results are vacuous. So are the results of CL-062 to CL-071 that rest on them. All nine are marked in the Lean files. See [the correction notices](../Research/M2/CORRECTION-NOTICES.md) |
| It is open whether `Trace` proves the instance of ∗9·21 in `Obstruction921.lean`, and whether `XTrace` proves the "drinker" formula | Both are proved: `mono_traced` in `TraceQuantified.lean`, `DR_extended` in `Separation911.lean` |
| Propositions of ∗9 at quantified matrices are "out of reach" in `Trace` | The primitives do not apply directly, but `TraceQuantified.lean` proves ∗9·2 to ∗9·25 and ∗9·32 to ∗9·521 there |
| "The historical calculus" for ∗13, ∗14, ∗20 and ∗21, also in Lean comments | One reconstruction among others, with ∗9·1 kept to elementary functions. Since 26 December 2026 it is called the elementary-restriction reconstruction |
| The readings of "predicative" agree "with reducibility" | They agree if reducibility holds at every number of arguments. That is sufficient, and not shown to be necessary |
| 114 and 137 of 193 EXACT routes inherit PARTIAL | True of the graph through ∗25. Through ∗37 it is 185 and 214 of 322. See [the figures](../Research/Dependencies/graph/INHERITED-FIGURES.md) |
| Eight dependencies of ∗3 and ∗5 are corrected only as a proposal | Approved by Codex and Jack Richardson on 23 December 2026 and now in the ledger |
| 24 proofs of Section A take a different route from the print | One is still classed so, ∗4·32. Three others are unchanged proofs that were classed anew. See the [Section A report](../SECTION-A.md) |

## Checksums

`SHA256SUMS` in each folder lets a reader see whether a file was changed later. Three old lists do not match a file that was corrected after them: the one in this folder, and those in `programme-ii` and `programme-iii`. The lists in `complete`, `programme-iv` and `programme-v` are to be read from the top folder of the repository. The logs that `section-a/cl-128` lists are not here.
