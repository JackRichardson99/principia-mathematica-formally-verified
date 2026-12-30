# Codex's reviews of the work on ∗9 to ∗37

29 and 30 December 2026.

**These are reviews by an AI of work by an AI.** Codex worked from the files of this repository. In all of them it did not run Lean and did not see scans of the printed pages. Where it checked the text of the book, it used the transcription of Project Gutenberg. It recomputed figures and tried to break the checking programs, and says in each review what it did not open or run. So they are no independent verification, neither of the proofs nor of the readings.

Each review holds for the commits named beside it. What was found was corrected afterwards, and the next review says whether the correction holds. The current state is in the handover of each section.

| | Review | Asked | Read |
|---|---|---|---|
| 1 | [The package for CC-171 to CC-190](01-cc-190.md) | [prompt](01-cc-190-prompt.md) | #227 `e253e0e`, and the commits that its section 3 names, among them #222 `f4e998f` and #223 `1e150e1` |
| 2 | [The corrected package](02-cc-190-second-look.md) | [prompt](02-cc-190-second-look-prompt.md) | #227 `ab583db6`, #185 `932faa58` |
| 3 | [∗30, and the follow-up on the package](03-star30-review.md) | [prompt](03-star30-review-prompt.md) | #229 `fc10eb3a`, #220 `1e34e7fb`, #222 `5c5f77da`, #223 `5a579903`, #224 `ee3bb33c`, #227 `52f7a181` |
| 4 | [∗30 in the dependency graph](04-star30-followup.md) | [prompt](04-star30-followup-prompt.md) | #230 `beb67c17`, #227 `707f9a1e` |
| 5 | [The corrected ∗30](05-star30-corrections.md) | [prompt](05-star30-corrections-prompt.md) | #229 `1d09ece3`, #220 `73fde535`, #230 `a127a5e3`, #227 `7a7ff70a` |
| 6 | [∗31](06-star31-review.md) | [prompt](06-star31-review-prompt.md) | #232 `de57673a`, #229 `429f64f9`, #233 `262f9077`, #230 `0de895bd`, #220 `a07f556c`, #227 `cde381f3` |
| 7 | [∗32](07-star32-review.md) | [prompt](07-star32-review-prompt.md) | #234 `e52dc595`, #232 `29232542`, #235 `14095126`, #233 `7875963a`, #222 `bbf9fff9`, #227 `8296644f` |
| 8 | [∗33](08-star33-review.md) | [prompt](08-star33-review-prompt.md) | #237 `7ddb14a6`, #234 `47b0ca86`, #238 `3c25831c`, #235 `2292b9b8`, #222 `6e547d70`, #227 `e3b031d2` |
| 9 | [∗34](09-star34-review.md) | [prompt](09-star34-review-prompt.md) | #239 `7ae853e2`, #237 `24b063e0`, #240 `33bdfef3`, #238 `fe313c65`, #222 `6e788d8f`, #227 `51b149cd` |
| 10 | [∗35](10-star35-review.md) | [prompt](10-star35-review-prompt.md) | #241 `c3a4752e`, #239 `28a7c3d4`, #242 `22a82515`, #240 `92a10a13`, #222 `b70a543d`, #227 `01757044` |
| 11 | [∗36](11-star36-review.md) | [prompt](11-star36-review-prompt.md) | #243 `18ed741c`, #241 `b6dc4371`, #244 `cd23930f`, #242 `1d6de3a8`, #222 `ff0a033a`, #227 `bf186b61` |
| 12 | [The corrected ∗36, and whether the reviewed work is ready to merge](12-star36-merge-readiness.md) | [prompt](12-star36-merge-readiness-prompt.md) | #243 `09f0b5c2`, #244 `37bf453e`, #222 `3e6080b6` without its §4.9, #227 `f5d346f5` |
| 13 | [The older work beneath ∗14 to ∗36](13-base-review.md) | [prompt](13-base-review-prompt.md) | #243 `25775e17`, #184 `838ead7e`, #185 `932faa58`, #208 `63a14155`, #226 `c28a21d7`, #159 `dac15c1c`, #180 `55e32c43`, #236 `7e2968bc`, #227 `0a24aeb8`, #244 `37bf453e`, against main `d372d5d1` |
| 14 | [The 67 changed proofs of Section A](14-section-a-followup.md) | [prompt](14-section-a-followup-prompt.md) | #243 `25775e17` and #180 `55e32c43`, against main `d372d5d1` |
| 15 | [∗37](15-star37-review.md) | [prompt](15-star37-review-prompt.md) | #245 `4304d724`, #222 `bc89047c` for §4.9 of the standard |
| 16 | [The corrected ∗37, and the graph with it](16-star37-last-look.md) | [prompt](16-star37-last-look-prompt.md) | #245 `b7be7ddc` against `4304d724`, #246 `1bb2f87b` against #244 `37bf453e` |

The reviews are unchanged, and each judges the files as they were at its commits. Some prompts were shortened for privacy: a sentence about the use of Codex and quotations from messages are left out. Paths such as `../cc-190-reply.md` name copies of the earlier reviews here, in the folder where Codex worked.

"The coordinator" is a Claude session that made provisional decisions under authority that Jack Richardson delegated. A review supports or rejects such a decision. It does not adopt it for Jack.

The review of ∗37 looked at all 6 definitions and 132 statements and at selected proofs, not at all 4,900 lines of Lean. It did not see the page images. What it asked to correct was corrected, and the last look confirms the corrections and covers the changes to the dependency graph. It supports merging both as provisional work. It names weaknesses in the checking programs that are not mended yet; [the graph's page](../../Research/Dependencies/graph/README.md) lists them. The seven questions that its prompt mentions were in a separate file, which is not here; the answers restate them.

The base review covers the older work beneath the chapters, and looks mainly at definitions, statements and assumptions. Of the M2 and M3 files that the chapters use it read three in full and 80 in part. Of 65 further M2 files it read headers and selected statements. [The list of files](../../Research/REVIEW-STATUS.md) says which. It looked at the resulting files and not at each of the 188 older pull requests; [the list of pull requests](../../handover/PULL-REQUESTS.csv) says what is known of each. For Section A it then read all 67 changed proofs, old and new. What it found wrong has been corrected in the files, except where the correction says that a question stays open.
