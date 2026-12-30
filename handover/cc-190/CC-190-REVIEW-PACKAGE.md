# Review package for CC-171 to CC-190

29 and 30 December 2026 · Claude (AI-assisted) · provisional, for review by Jack and Codex.
**Nothing here has been independently verified.** A review by Codex is no independent verification. As of this edition, 30 December 2026, every pull request below was an open draft, and nothing had been merged or published. On that day Jack allowed the reviewed work to be merged; where a later status page says that it has been, that page holds. No earlier finding was removed.
The theorems are about calculi defined in Lean, not about PM itself.

This is the thirteenth edition. It takes in Codex's reviews of the second edition (`e253e0e1`), of the third (`ab583db6`) and, together with ∗30, of the fourth (`52f7a181`) and the fifth (`7a7ff70a`), and what its reviews of ∗31 to ∗36 say about the material here, with its second look at ∗36 (`star36-merge-readiness-reply.md`), which supports the reviewed work for provisional integration. The findings are in §6. The first edition is at `2262c5c7`. The questions of §7 keep their numbers.

This page can be read by itself. The earlier parts stay as they were written: `cc-170/CC-170-HANDOVER.md` for CC-146 to CC-170, and `cc-170-2/UPDATE.md` for the round after it. Where they differ from this page, this page is later.

| File here | Contents |
|---|---|
| `EVIDENCE.csv` | the claims of this round: what kind of evidence each has, where it is, who read the page, and what would overturn it |
| `THEOREMS.csv`, `CHANGED-FILES.csv` | every new theorem with its axioms, and every changed file |
| `HISTORICAL-CLASSES.csv` | the 292 classes of ∗14, ∗20, ∗21, ∗23 and ∗25 as they now stand. ∗24 is unchanged (`cc-170-2`), and so is ∗22 (`cc-145-3`) |
| `CI-EVIDENCE.csv` | each GitHub run on each commit, with its number and result. Made by `scripts/ci_evidence.py` |

## 1. The review decisions, and how each was carried out

| | Decision of 28 December | Carried out | Effect |
|---|---|---|---|
| CC-171 | give both inherited figures, with their scope | `graph/INHERITED-FIGURES.md`, #220 | 114 and 137 of 193, each defined |
| CC-172 | p. 221 reaches ∗24 and later, for four propositions only | `STANDARD.md` §4.5 (1), #222; a test of its range in #220 | no class changes. Pp. 257 and 272 add to it later; none withdraws it |
| CC-173 | uncited commutative and associative laws are not tacit | §4.5 (2), #222 | ∗24 keeps its classes |
| CC-174 | ∗14·3 stays UNRESOLVED | `STAR14-3.md`, #222 | the truth-functional reading is documented apart |
| CC-175 | restricted readings of ∗20·53 ·54, ∗21·53 ·54 | `ALTERNATIVE-READINGS.csv`, #222 | they stay EXACT. On the wider reading all four would be PARTIAL |
| CC-176 | definitions by proved equivalence | §5.1 and `DEFINITIONS-BY-EQUIVALENCE.csv`, #222 | one case, ∗10·01, with the reasoning it adds |
| CC-177 | `Prac` is the provisional working reconstruction | `cc-177/PRAC-ADOPTED.md`, #221 | `Hist`, `LeftC`, `RightC`, `Own` are kept. No historical claim |
| CC-178 | ∗23·84 ·85 stay RECONSTRUCTED | `cc-167/ROUTES.md` §8, #223 | unchanged. The typography is now read: §7, question 4 |
| CC-179 | p. 212 authorizes analogy, but not missing ∗11 counterparts | the same, and `AUDIT.md` §10 | on 28 December five routes of ∗23 became PARTIAL. **Superseded by the next row** |
| CC-179, 29 December | pp. 161 and 226 authorize analogues that PM never state, on five conditions | `STANDARD.md` §4.6 (version 2.3), #222; `cc-167/ROUTES.md` §9 and `UNNUMBERED-ANALOGUES.csv`, #223; a kind of edge of its own, #220 | **the five routes are EXACT-ANALOGUE again.** Codex has reviewed and accepts all five. ∗21·13 and ∗21·14 lose their third ground and stay PARTIAL |
| CC-180 | #208's wording goes into #184 | #184, two commits that name their originals | texts and comments only. Codex's review accepts the corrected text |

## 2. State of the other assignments

| | Result | State | Where |
|---|---|---|---|
| CC-181 to 184 | ∗25: 3 definitions, 70 propositions, all proved, with four separate records of fidelity and derivability. It is the last number before ∗30 | done, for review | #224 |
| CC-185 | Graph through ∗25 | done, for review | #220 |
| CC-186 | ∗23·81: PM's own errata of 1912 quote the misprint and correct it | a printed witness found; **no second physical copy** | #225 |
| CC-187 | Pages | done, but for five pages (§7, 13) | #225 |
| CC-187 | Literature | done as far as open sources go. The state of each work is in §7, 14 | held privately |
| CC-188 | PM's notices about omitted references: 35 found (five of them on 29 December), each about something named; no general convention | done, for review | #222 |
| CC-189 | Restricted calculi: two limits on `Prac`, no least calculus without a side condition, three letters at once | done; four points open | #221 |
| CC-189 | M2 calculi | `Prac` lies within `Trace`; a limit on structures `PValues` with finitely many truth values; what follows for `XTrace` and `GTrace` depends on an interpretation that is not formalized (§5). **Two inclusions stay open** | #226 |
| CC-190 | This package | | the pull request that holds this file, on #220 |

## 3. Exact commits

| PR | Branch | Head | Built on | New theorems |
|---|---|---|---|---|
| #184 | `claude/wonderful-noether-6qdxbd` | `838ead7e07cd17f0f067fa31135f29cc88d5083e` | was `a863a248` | none; comments only |
| #185 | `claude/historical-calculus-cc066` | `932faa5883868a4c4ce70a64ff3d83aa6ee4f7b9` | was `5f04b2aa` | none; texts and comments only |
| #220 | `claude/graph-review-decisions` | `d0ee22c7c989e936c864d0deb8848ace08afa495` | #219 `02d57f88` | none |
| #221 | `claude/prac-adopted-cc177` | `712434ce6881fb9857e06428dd14b47819405980` | #217 `5f7c0d7f` | 31 |
| #222 | `claude/standard-decisions-cc172` | `bc89047cfb3bbabd31f75a9b584c3accac340641` | #216 `b9bb758a` | 11 |
| #223 | `claude/star23-24-decisions-cc178` | `a7d79f2f1eb90d60b2a2c6e6023c538df05f8dfb` | #218 `82052fb2` | 10 |
| #224 | `claude/project-thread-sygs6p` | `87b637daa46f5f59d34ab3ab91163b394a35734c` | #223 | 112 |
| #225 | `claude/page-review-cc186` | `b52f9008c870b6f672f569f06923c4642a8db4ba` | #191 `0a7ae8af` | none |
| #226 | `claude/m2-trace-cal-cc189` | `c28a21d7998eee73a4b74bcdf0be04e2cd97ce92` | #221, with #209 `d6012248` joined to it | 46 |

**The checkpoints #187 to #219 stand where `cc-170` §2 and `cc-170-2` §1 have them,** with #215 at `c45241aa` and #219 at `02d57f88`. #208 is at `63a14155`. Of the older ones only #184 and #185 have moved, in texts and comments. #220 and #222 to #224 have been continued since the first edition; their former heads are ancestors of the present ones. Since the sixth #222 has moved from `5c5f77da` by way of `2ee7eaa3`, `6e547d70`, `6e788d8f`, `b70a543d`, `86e61b6d` and `5e9483e9`, in texts, comments and rows of `NOTICES.csv`; #223 from `5a579903` and #224 from `ee3bb33c`, in texts and comments that say what Codex has reviewed; and #220 from `a07f556c`, in its sensitivity table (§6, 54). The graph of #220 still pins `5c5f77da`, `5a579903` and `ee3bb33c`. No class table differs, and no Lean file but in comments. Codex has reviewed #222 up to `5e9483e9`; §4.9 of the standard, on the remark of p. 308, came after and concerns ∗37 alone.

- **Files.** 151 changes in 127 files, 45 of them new. #226 contains #221, so four files of #221 are counted there again (`StrengthLimits.lean` and three under `handover/cc-177/`), besides the shared lists. No statement, definition or proof in an existing Lean file under `Research/` is changed, but for one name: #226 calls `Near` in `CalculiCompare.lean` `NearCa`, since #217 has another `Near`. #184 and #185 change comments in `MatrixPredicativity.lean`, #223 the opening comments of the files of ∗22 to ∗24 and one more in `Star24Premisses.lean`, and #221 in its own `StrengthLimits.lean`.
- **Theorems.** 210 new. None uses more than `propext`, `Classical.choice` and `Quot.sound`. No new trusted primitive.
- **Checks.** None was removed or relaxed. No change to `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `verify.sh`, `Challenge*`, `Solution.lean` or the ledger.

## 4. Classes

| Local class | ∗14, ∗20, ∗21 | ∗22 | ∗23 | ∗24 | ∗25 | All | in `cc-170-2` |
|---|---|---|---|---|---|---|---|
| EXACT | 89 | 58 | – | 46 | – | **193** | 193 |
| EXACT-ANALOGUE | 16 | 4 | 61 | 1 | 47 | **129** | 82 |
| RECONSTRUCTED | 16 | 2 | 2 | – | – | **20** | 21 |
| PARTIAL | 28 | 8 | 9 | 23 | 23 | **91** | 67 |
| UNRESOLVED | 1 | – | – | – | – | **1** | 1 |
| All | 150 | 72 | 72 | 70 | 70 | **434** | 364 |

**Inherited fidelity.** "Of the 193 routes with local class EXACT, 114 inherit PARTIAL through the printed citations, and 137 through the expanded graph, which adds the references PM say they omit." A proof "as in" another is followed to that model, and not to what the adapted proof uses in place of the model's citations; this limit goes with the figures wherever they are quoted (Codex, review of ∗36). None of these routes is in ∗23 or ∗25. For the routes there, "what stands behind it" has further readings, which the graph now keeps apart by name: §6, 24. The expanded graph is not the graph of what the Lean proofs use. The four propositions of p. 221 account for the whole difference.

| EXACT-ANALOGUE routes | inherit PARTIAL, printed citations | expanded graph |
|---|---|---|
| ∗23 | 33 of 61 | 55 of 61 |
| ∗25 | 42 of 47 | 43 of 47 |

**History of ∗23.** The earlier classes are kept in the column "class_before".

| ∗23 | #211 | 28 December | now |
|---|---|---|---|
| EXACT-ANALOGUE | 61 | 56 | **61** |
| RECONSTRUCTED | 3 | 3 | **2** |
| PARTIAL | 8 | 13 | **9** |

The 61 are not the same as in #211. ∗23·351 ·45 ·551 ·59 ·73 left and came back. ∗23·81 went from RECONSTRUCTED to EXACT-ANALOGUE, by the coordinator's provisional choice (§7, 3). ∗23·74 went to PARTIAL, a finding of ours: its model uses ∗22·45 as an equivalence, and ∗23·45 is printed with ⊃ only (§7, 5).

**Unnumbered analogues.** Seven uses, each with a row for the five conditions and the form for (x, y) proved by itself in Lean, without comprehension or reducibility:

| Route | Analogue of | Pages |
|---|---|---|
| ∗21·13 | ∗10·321 | 161, 212 |
| ∗21·14 | ∗10·322 | 161, 212 |
| ∗23·351 | ∗10·251 | 161, 226 |
| ∗23·45, ∗23·59 | ∗10·413 | 161, 226 |
| ∗23·551, ∗23·73 | ∗10·411 | 161, 226 |

The ruling names pp. 161 and 226 and the five routes of ∗23. That p. 212 does for ∗21 what p. 226 does for ∗23 was our application of it, and Codex's review supports it. It changes no class. T5 covers two variables only. At ∗23·45 and ∗23·59 a further step is recorded, ∗11·33 for ∗10·271 (T3-07); the same step is now recorded at ∗22·45 and ∗22·59.

∗1 to ∗13 have no classes and are cleared by nothing here. The audits of ∗24 and ∗25 worked out what their routes inherit, and the graph, from the transcription, gives the same at every one. Both were done by Claude.

**Derivability is another question.** All 70 propositions of ∗25 are derivable, 68 as printed and two as PM themselves correct them. Given strict comprehension, 46 need no reducibility, and ∗25·37 needs none if x and y are of the same order; for different orders it is open. For the other 23, `star25_not_free` has counterexamples: 27 statements that something is not derivable, since four propositions are tested at two places. Each puts particular relations for the letters, listed in `star25/COUNTEREXAMPLES.csv`, among them one relation letter of order 2 or more between individuals. None of these instances is derivable in the calculi `Hist` of the statement, where reducibility holds at no more than one argument. So the general proposition is not derivable there. Nothing is said of other instances.

## 5. Results

**∗25.** PM print no demonstration, "as they proceed precisely as in ∗24" (p. 241), so no route can be EXACT. ∗25·37 and ∗25·412 are misprinted on p. 242 and false as printed (`star25_37_refuted`, `star25_412_refuted`). PM correct both in the errata of 1912.

**∗9, restricted calculi.** `Prac` lacks an instance of q ∨ q .⊃. q ∨ q that meets the condition `Ap`, which was the necessary one known before (`ap_not_enough`). The instance breaks a new necessary condition (`prac_two`). The exact strength of `Prac` is open. Whatever functions ∗9·1 is allowed at, no calculus within both `LeftC` and `RightC` gives ∗9·21, ∗9·22 or ∗9·3 (`none_least_all`).
For every n there is a formula with n+1 apparent variables, `tower n`, such that ∗1·5 and ∗1·6 with it for all three letters are at stage n+1 of `Own` and not at stage n (`own_three`). This is one family of examples, not every substitution of that size, and it is about `Own`, which is our reading of p. 135 (§7, 9).

**∗9, the broader calculi.** If the context has enough names (`GenX.Supply G`) and p is admissible (`Fine G p`), then every theorem p of `Prac` is a theorem of `Trace` (`prac_trace`). That the inclusion is proper is shown in the context of the examples (`trace_not_prac`). So on those two conditions, and with that reading of ⊊, `Hist` ⊊ `HistX` ⊊ `Prac` ⊊ `Trace` ⊆ `XTrace` ⊆ `GTrace`. Where ⊆ is written, whether it is strict is open.
The proof goes through validity and does not translate the derivations. In a structure `PValues` with finitely many values, if ∗1·2 holds at the values in P, it holds at every value built from them by the quantifiers (`Built`, `contract_finite`). That is all that is proved. **If** formulas are interpreted in such a structure, with elementary formulas at values in P and quantified ones at `Built` values, **and if** the theorems of `XTrace` hold under that interpretation, **then** no finite structure of this kind separates `XTrace` from `GTrace`. Neither condition is in Lean. Nothing is shown of finite models of another kind.

**PM's notices.** Rules of inference are left out first, then steps with quantifiers, then whole numbers by analogy, then what passes between a term and its members. That order is our summary and gives no authority. PM last cite ∗22·51 and ∗22·57 on p. 236 and say nothing about it: a reference that disappears does not show a convention.

**The pages.** All 205 rows of the registers of omissions are now compared with a page. No status changed. The inventory of ∗9·1 and ∗9·11 has 124 rows and not 123, since ∗11·53 had been left out: 123 for ∗9·1 and one for ∗9·11.

## 6. Corrections and changed assumptions

| | Said before | Now | Where |
|---|---|---|---|
| 1 | #184, #185: the two readings of "predicative" agree with reducibility. `cc-170` and the first editions of this page: "only with" reducibility at every number of arguments | reducibility at every number of arguments is sufficient (`strict_with_reducibility`), and ∗12·1 with ∗12·11 alone is not enough (`general_separate`). That nothing else would do is not shown. Branches built on #185 before 29 December still have the old wording | #184, #185 |
| 2 | #211: an analogue in two variables may be taken where ∗11 has none (five routes of ∗23) | PARTIAL on 28 December. Since 29 December EXACT-ANALOGUE again, but on another ground: pp. 161 and 226, and not the citations at ∗21·3 and ∗21·21 | #222, #223 |
| 3 | #206: ∗21·13 and ∗21·14 lack two references | three on 28 December, two again since 29 December | #222 |
| 4 | `cc-170-2`: if uncited ∗11·55 and ∗13·16 were both allowed, 90 EXACT routes would be freed | 77 on 28 December, because of 3; then 90 again; **91**, because of 14. Neither is allowed | #220 |
| 5 | #212: 123 rows in the inventory of ∗9·1 and ∗9·11 | 124, of which one is for ∗9·11 | #221 |
| 6 | #217: no least calculus, if functions without their variable are left out | without that condition | #221 |
| 7 | #212: whether the necessary condition for `Prac` is sufficient was open | it is not, and the sufficient one is not necessary | #221 |
| 8 | the emendation of ∗23·81 rests on our reading of one copy | PM's errata of 1912 make the same correction | #225 |
| 9 | the graph: citations of ∗5·11 and ∗5·12 as printed | the transcription has PM's errata worked in; the page has ∗2·51 and ∗2·52. The two edges say so | #220 |
| 10 | #209: `Prac` ⊆ `Trace` open in the gap of `Prac` | proved | #226 |
| 11 | CC-090, CC-092, CC-120: the hereditary clause of `Predicative` is "our addition", or has no credit | Laan 1994 and Holmes 2011 have it | here; §7, 15 |
| 12 | #211: ∗23·74 is EXACT-ANALOGUE | PARTIAL: it needs the converse of ∗23·45, which is not printed | #223 |
| 13 | #211: ∗23·81 is RECONSTRUCTED, being emended | EXACT-ANALOGUE, author-corrected; provisional choice of the coordinator, supported by Codex's review | #223 |

**Found by Codex in its review of the second edition.** We reproduced each before changing anything. All of them hold.

| | Said before | Now | Where |
|---|---|---|---|
| 14 | the graph followed ∗24·42 → ∗24·411, a slip of the transcription, together with the ∗24·41 of the page | only the page is followed, also at ∗22·61. Repairing ∗20·13 and ∗20·14 frees **70** EXACT routes, not 69; with the omitted references **93**, not 92. If uncited ∗11·55 and ∗13·16 were allowed: **91** and **114**, not 90 and 113 | #220 |
| 15 | 28 edges for tacit steps of ∗25 were labelled "in Lean only" | they are steps of PM, by the model | #220 |
| 16 | 14 omitted uses of ∗20·43 in ∗24 and 14 of ∗21·43 in ∗25 gave no edge, since the table says "as above" | they do. The build now stops at a derivation without a number | #220 |
| 17 | this page: 30 notices, 47 routes without reducibility, 124 uses of ∗9·1, and too wide a wording for `ap_not_enough`, `own_three`, `prac_trace`, `contract_finite` and the 23 counterexamples of ∗25 | corrected in §2, §4 and §5; the last two again after the second look (27) | here |
| 18 | this page: Linsky's remark on identity "has not been compared with our results" | it had been, in CC-044 and CC-090 (§7, 15) | here |
| 19 | ∗25: ∗25·101 ·104 ·11 ·17 inherit EXACT by the substituted citations; ∗20·13 and ∗14·202 stood in lists of sources without a path to them; ∗25·313 listed T4.1 | EXACT-ANALOGUE; the lists are worked out again; T4.1 is gone there. The graph now works out the substituted classes of ∗23 and ∗25 itself and stops at a difference. Until the second look it did so only without the omitted references (25) | #224, #220 |
| 20 | ∗22·45 ·551 ·59 and ∗23·45 ·551 ·59 did not record a generalization (T3-01) | recorded: ∗10·11 at the three of ∗22, ∗11·11 at the three of ∗23. No class changes | #223 |
| 21 | T5 (3) was shown for the two-variable forms only | also for the substitution at each of the seven uses, in the column "condition_3_at_this_use" | #222, #223 |
| 22 | ∗20·631 listed ∗20·151 alone | also ∗20·01 and ∗10·121, all three in prose. By the same comparison we found ∗10·122 at ∗20·632, and ∗10·23 and ∗14·11 at ∗14·27. No class changes | #222 |
| 23 | `Own` as our rendering of p. 135; the notice of p. 272 called N21; ∗20·6 unaudited in the entry of ∗22·95 | an experiment; N24; EXACT | #221, #225, #223 |

**The rest of the first review.** These points were met, but the third edition did not list them here:

| Point | What was done | Where |
|---|---|---|
| T5 at three or more variables | the rule covers two variables only; to go further it must be extended first, with the order of every binder | `STANDARD.md` §4.6, #222; §4 here |
| that p. 212 does for ∗21 what p. 226 does for ∗23 | marked as our application of the ruling, not part of it | #222, #220; V76 |
| tests that no step of the audits is lost, and the range of the notice of p. 221 | partly done then, now in full (25, 26) | #220 |
| the version of the standard, and the audits' figures for ∗23 beside those of the index (33 and 55 of 61, against 31 and 53) | both in the README of the graph | #220 |
| #185: sufficient is not necessary | row 1, and §7, 7 | #185 |
| the literature, and the credit to Laan and Holmes | §7, 14 and 15; again after the second look (29) | here |

**Found by Codex in its second look, at the third edition.** We reproduced each here too, and all of them hold. No class and no total changes.

| | Said before | Now | Where |
|---|---|---|---|
| 24 | the graph's list of what stands behind a route "with the omitted references" was given out for the same as the audits' `inherits_with_omitted`. At 57 routes (22 of ∗23, 35 of ∗25) it has ∗21·13 and ∗21·14 besides | the two follow different things, and both are kept, by name. `with_omitted`: the printed model, with the omissions of the model. `substituted_with_omitted`: the relation proof, with the omissions carried over to it. `combined`: the model and the carried-over omissions together, for impact analysis only. `INHERITED-FIGURES.md` defines them, and `inheritance-readings.csv` has every route under each | #220; the audits' fields are defined in #223 and #224 |
| 25 | the check of the substituted classes left out the fields with the omitted references, where 26 routes have another class (24 of ∗23, 2 of ∗25), and never read `INHERITED-FIDELITY.csv` | all four pairs of fields are worked out again, class and sources, each under its own definition; the two tables of ∗25 are compared. No difference at any of the 434 routes | #220 |
| 26 | the test that every step has its edge passed when an edge was missing whose target another step also supplies. The test of p. 221 applied to every section from ∗24 on | steps are counted by source, target, rule, whose they are and lemma, and as often as they occur; the counts are Codex's. Each notice has its place, targets and pages. Those of pp. 257 and 272 are entered with their range and permit nothing until that is decided | #220 |
| 27 | this page said without condition that finite structures `PValues` do not separate `XTrace` from `GTrace`; #224 described the substitutions of the 23 counterexamples incompletely | conditional wherever it occurs; a table of all 27 | here, #224 |
| 28 | the choices of the coordinator were called "accepted" or "closed" after Codex's review | who decided, whether Codex concurs, and whether Jack has adopted it in Jack's own words stand apart, in `AUDIT.md` §14 and `cc-167/ROUTES.md` §12 | #222, #223 |
| 29 | this page: six uses of ∗10·11 (row 20), three files counted again (§3), a "cumulative" list of literature, one draft of Holmes. The audit of ∗22 asked for review of 14 steps of PM. `round_inventory.py` held #185 to one old commit | corrected; 19 steps of PM and 11 of ours; evidence is now checked against the commits of its own checkpoint | here, #223 |

**Found by Codex with its review of ∗30, at the fourth edition.** Rows 24 to 29 it calls resolved, but for the literature (33). We reproduced 30 to 32; no class, no edge and no total changes.

| | Said before | Now | Where |
|---|---|---|---|
| 30 | the graph had the notice after ∗22·63 under p. 222. The paragraph begins there, but the words that restrict the references are on p. 223. The audits' records say 222–223, which hid it | p. 223. A record that names p. 222 alone is refused | #220 |
| 31 | the pages of a record were compared as strings, so p. 1221 passed for p. 221. ∗23 and ∗25 could leave out what a notice allows without a look at the model. The notice of p. 272 had no condition, and lacked ∗10·21 | pages are numbers and short ranges. What ∗23 or ∗25 leaves out must be left out in the model, and as often: so it is at every step recorded. The notice of p. 272 asks for the bare equivalence as the last printed line and the equality of the same two as the proposition. It still permits nothing | #220 |
| 32 | the inherited fields of an audit were checked only if they were there. Without the last pair the table of ∗23 passed | each audit must have the fields that its kind of proof calls for | #220 |
| 33 | Holmes's draft of 2018 stood among the works read, while CC-120 has it as read in part | **it stays there, and the reason is now given** (§7, 14): there was a later, complete reading. Its record is not in the repository, so Codex could not see it | here |

**Found by Codex with its second review of ∗30, at the fifth edition.** It calls rows 30, 32 and 33 resolved, and 31 but for the condition of p. 272. Again no class, no edge and no total changes. Its points on ∗30 itself are met in #229 and #230.

| | Said before | Now | Where |
|---|---|---|---|
| 34 | the check of the condition of p. 272 dropped PM's dots, so that "p .⊃. xRy :≡: xSy" passed for "p .⊃: xRy .≡. xSy". It began at a number put just before ∗34·3 | the scope is read from the dots, and what they do not settle is refused. The hypothesis must be written out, to see that the argument letters are not in it. It begins at ∗34·3 inclusive. Still switched off (§7, 16) | #220 |
| 35 | an audit that is not bound to a model could lose a pair of inherited fields unseen | from ∗30 on, and wherever an audit gives one substituted field, all four pairs are required | #220 |

**Found by Codex with its review of ∗31,** so far as it touches what is here. It found no changed class and reproduced the figures. The corrections are in the graph with ∗31, draft PR #233, and not in #220, which stays as it was reviewed.

| | Said before | Now | Where |
|---|---|---|---|
| 36 | the check of p. 272, as corrected in row 34, still took malformed lines: brackets of two kinds or in the wrong order, an empty bracket, an implication with nothing before it | such a line is refused, and the grammar that is accepted is stated. The audit must confirm that the line is PM's last, that the argument letters have the right types, and that they are not free in the hypothesis. Codex has not looked at this yet; still switched off | #233 |
| 37 | the check of p. 257 could not tell an identity of relations from one of classes | the record must say that it is one of classes; a bare capital letter or Cnvʻ on a side is refused; the lemma must be a theorem that the Lean proof uses. Whether the lemma proves that identity is for the audit to see | #233 |
| 38 | where two readings of "inherited" name different routes, nothing asked why | the difference must come from a route with a model. This matters only from ∗31 on: up to ∗30 no EXACT route goes back to ∗23 or ∗25 | #233 |

**Found by Codex with its review of ∗32,** in the checks of row 36 and in the graph. Again it found no changed class and reproduced the figures. Corrected in the graph with ∗32, draft PR #235.

| | Said before | Now | Where |
|---|---|---|---|
| 39 | the evidence for a notice was joined by " \| ", which is also PM's sign for the relative product. "R = S \| T" came back as "R = S" and would have passed under p. 272. That notice was off, and no route used it | the fields are kept as JSON and come back unchanged. The tests go the whole way from the table to the verdict | #235 |
| 40 | the check of p. 272 took two descriptions with the same arguments for equal, though they may describe nothing. It cut at every "=", also inside a class, and took stray commas and signs | descriptions are refused, the equality is found outside brackets, only known signs are read. The audit must say that no obligation is open. Codex has not looked at this yet; still switched off | #235 |
| 41 | a number that an audit gives as another way to take a step, in brackets, had an edge as if it were used (∗22·32, ∗23·32, ∗31·34) | it stays in the note and has no edge. #220 still has the edges at ∗22·32 and ∗23·32; no class and no figure turns on them | #235 |

**Found by Codex with its review of ∗33.** It changes one class of ∗33 and none here. Corrected in the graph with ∗33, draft PR #238.

| | Said before | Now | Where |
|---|---|---|---|
| 42 | "inherits PARTIAL" was counted in two ways: the weakest class behind a route, and any PARTIAL route behind it. A route with an UNRESOLVED one behind it shows the difference | two counts with two names. A class inherited is the weakest, UNRESOLVED weakest of all; "goes back to a PARTIAL route" is the other. **114 and 137 are the figures through ∗25, and are right in both senses.** The two counts agree at every EXACT route through ∗32, where they are 142 and 165 of 233; from ∗33 on they differ by one route, ∗33·51. `SENSITIVITY.md` and `IMPACT.md` are about going back | #238 |
| 43 | the numbers used and not cited were taken from prose, so that a comparison with another place became a step | they come from a column with numbers only, or for older tables from a list entered by hand. Here that takes away ∗13·183 at ∗20·57 and ∗21·57, and ∗23·45 at ∗23·74 and ∗25·47, where the audit names them for comparison. #220 still has these four edges; no class and no figure turns on them | #238 |
| 44 | the check of p. 272 refused a description written with "℩" and took one written with "ι". It took a formula for a term, and read from prose whether the line had been normalized | one spelling is accepted; each side must be a relation or a class, as the line asks; normalization has a field with fixed words, and PM's wording beside it. Codex has looked at this since: row 45 | #238 |

**Found by Codex with its review of ∗34.** Again no class and no figure here changes. Corrected in the graph with ∗34, draft PR #240.

| | Said before | Now | Where |
|---|---|---|---|
| 45 | the check of p. 272 took "ẑ(12)" for a class, since nothing asked whether the body of an abstract is a formula | it must be one, by a narrow grammar, and no digit is accepted. Codex finds the check fit for restricted use beside a human review. So the notice is **switched on from ∗34·3**, by the coordinator's provisional choice and under Codex's five limits (§7, 16). The graph lists every route whose class rests on it; there is none yet. Rows 31, 34, 36 and 40 say "switched off" as it was when each was written | #222, #240 |
| 46 | at a route classed "as in", every number in PM's running text was taken for the model. ∗14·112 had ∗14·03 in this way, a definition (found by us, at ∗34·26). Our first correction followed only what the audit names, and so could not see a model that the audit forgets (found by Codex) | every number in running text at an audited route is listed with what it is taken for. Where the text could name the model, one that is not classified stops the build. Where PM print references besides, 120 numbers through ∗34, the text has not been looked at one by one. #220 still has ∗14·03 at ∗14·112; no class and no figure turns on it | #240 |

**Found by Codex with its review of ∗35** (`star35-review-reply.md`, 30 December). Again no class and no figure here changes. Corrected in the graph with ∗35, draft PR #242.

| | Said before | Now | Where |
|---|---|---|---|
| 47 | the check of p. 272 looked for descriptions in the two sides only. "ᗡʻP ⊂ α .⊃. P \| α↿R = P \| R" (∗35·48) passed, against the standard, though the audit had refused it. A letter bound twice, "ûû(uRu)", passed as well | a description is refused wherever it stands, by the coordinator's provisional decision; Codex thinks that one in the hypothesis alone could safely be allowed by another rule. Letters bound twice are refused. Where the audit writes "↿", "↾" or "↑" out, the graph does the same from PM's words and compares | #222, #242 |
| 48 | row 45 says that no class rests on the notice of p. 272 | 16 classes of ∗35 do: nine EXACT, seven EXACT-ANALOGUE. Codex reviewed each and accepts all; the coordinator has so decided, provisionally. The graph has a verdict for each, and a refused use may carry no class | #241, #242 |
| 49 | where an audit names an omission with a number, one beside it without a number was lost from the count of grounds. An exchange of quantifiers with an unknown word for its authority passed as "forced by the analogy" | from ∗35 on both have columns of their own, checked against the audit's lists. No route through ∗34 has an omission of the first kind | #241, #242 |
| 50 | row 46 says that running text beside printed references "has not been looked at one by one" | the same, more plainly: it is not examined, 123 numbers through ∗35, and a further direction printed there would be missed | #242 |

**Found with Codex's review of ∗36** (`star36-review-reply.md`, 30 December). Again no class and no inherited figure here changes. Corrected in the graph with ∗36, draft PR #244.

| | Said before | Now | Where |
|---|---|---|---|
| 51 | row 47: the graph writes "↿", "↾" and "↑" out from PM's words and compares. It took "S \| R↾β" for S \| (R↾β), where PM's rule for brackets, ∗35·25, has (S \| R)↾β; it could catch a free letter; and it refused every ending with a hypothesis | the rules ∗35·24 ·25 ·27 are followed and other groupings refused; bound letters are compared by what they bind; a hypothesis must be the same on both sides. The 16 accepted endings are not affected. Where the quoted words have none of the signs the check passes without having looked, and it cannot see whether a line turned by us follows from its model | #244 |
| 52 | row 49: exchanges are checked against the audit's lists. A "directed analogy" passed at a route without a model, and a citation "in the model" at the wrong one; a gap was known for the route and not for the place | the model must be the route's own, the proposition must exchange quantifiers, each gap needs a row for its occurrence, table or no table, and a proposition about (x) is refused for an exchange of (∃x). Not checked: where a route cites more than one number, which of them is the model. No route was classed wrongly by it | #244 |
| 53 | a class was said to rest on a notice if no other notice lets the reference go. So nine classes of ∗36 seemed to rest on p. 291 | a class can have another ground. There it is a definition, ∗36·01, by T2, so no class rests on p. 291. Codex accepts the nine by number. The graph cannot find another ground by itself; it is entered after a review | #222, #243, #244 |
| 54 | `SENSITIVITY.md` says of each PARTIAL number behind a route whether some Lean proof does without it. A step listed beside the proof counted as a proof (found by us) | it no longer does. In the graph of this package four pairs are wrong in this way, at ∗20·56, ∗21·56 and ∗22·5; corrected in #220 on 30 December. In the graph through ∗36, 118 of 3,178 pairs changed. The rule goes by use: a complete proof that another complete proof uses is left out too. No class turns on it | #220, #244 |
| 55 | row 51: PM's rule for brackets is followed. "∸S \| R↾β" was still taken for ∸((S \| R)↾β), where it is (∸S \| R)↾β; and a turned line could have another hypothesis than the proposition quoted beside it (Codex, second look) | a complement before "↿", "↾" or "↑" is refused without a bracket; the two hypotheses must agree, and so must the argument letters on the two sides. No submitted ending is affected | graph with ∗37 |

The totals 114 and 137 of 193, 33 and 55 of 61, and 42 and 43 of 47 did not change.

**Assumptions.** Four rules say what counts as authorized. Three are the decisions of §1: the reach of p. 221, definitions by proved equivalence, and analogues without a counterpart in ∗11 (T5, which makes the standard version 2.3). The fourth, that a correction by the authors does not lower a class (§4.7 of the standard), is the coordinator's and provisional; Codex's review supports it. No mathematical assumption was added to any earlier theorem.

## 7. Unresolved

**Decided on 29 December 2026 by Jack and Codex**

1. **P. 161 and p. 226 together authorize analogues that PM never state.** Five conditions, in Codex's words: "1. The corresponding ∗10 proposition is identifiable. 2. The multivariable transformation is structurally faithful. 3. All binding, scope, freshness and typing conditions are met. 4. The analogue is independently derivable in the relevant calculus without introducing a new primitive. 5. No additional substantive inference is concealed by the generalization." They are recorded as textually authorized, unnumbered analogues, with no ∗11 number and not as printed theorems. The rule is no general licence for uncited reasoning.

**Provisional choices of the project's coordinator, which Codex's review supports**

Three things are kept apart. *Decided:* by the coordinator, which is a Claude session, under the authority that Jack delegated on 29 December for open points. *Concurrence:* Codex has reviewed these four and agrees with each; that is a reviewer's opinion. *Final adoption:* Jack has not adopted any of them in Jack's own words, so all four are provisional. Each can be changed without redoing any proof.

2. **∗14·111, p. 184: E1 stays.** The print has "x = c" twice. PM's errata change the second to "x = b"; E1 changes the first. The proposition needs b with φ and c with ψ, which is E1. It is recorded as departing from PM's own correction. The class is PARTIAL either way.
3. **A correction by PM themselves does not by itself lower a class.** So ∗23·81 is EXACT-ANALOGUE, marked "author-corrected"; otherwise it is RECONSTRUCTED. ∗25·37 and ∗25·412 are PARTIAL already on other grounds.
4. **∗23·84 and ∗23·85 stay RECONSTRUCTED.** At ∗22·84 ·85 both editions print ∨, no errata mention it, and PM use ∗22·84 with ∪ at ∗24·493 and ∗93·38. So ∪ is a supported emendation, and still ours.
5. **∗23·45:** the record notes that only ⊃ is printed, while proofs by analogy of ∗23·74 and ∗25·47 need ≡. Both are PARTIAL for it.

**Codex's answers to the open questions; what is left for Jack**

6. **∗20·81 and ∗20·631.** Codex's review: keep RECONSTRUCTED for ∗20·81 and PARTIAL for ∗20·631. The Lean proof of ∗20·81 carries out a counterpart of the argument from significance (`p20_81_type`, `p20_81_3`). In that of ∗20·631 the reasoning by ∗20·151 and ∗10·121 is not there at all.
7. **#184 and #185.** Codex's review accepts the corrected text of #184 and recommends the same correction in three places of #185. Done on 29 December (`932faa5`). In its second look Codex accepts the correction there too, in all three places.
8. **∗30.** Codex's second look supports a provisional start on six conditions: from PM's own demonstrations, with four separate records, and with p. 221 kept to its four propositions, among others. The coordinator has started it on 29 December in a draft of its own, under the authority that Jack delegated. Jack has not decided on it in Jack's own words and can stop it. Nothing of ∗30 is in this package, nor of ∗31 to ∗36, which the coordinator started in the same way, each after Codex's review of the one before. From there on PM give their own demonstrations for relations, and no notice covers an omitted ∗23·33 ·34 ·35. On the notices of pp. 257 and 272 see 16.
9. **`Own` and p. 135.** Codex's review does not endorse `Own` as an established rendering of the functions that PM allow at a repetition. It is kept as an experiment, for comparison. How many repetitions the text says are enough is one thing, and the least number that a chosen calculus needs is another. `Prac` stays provisional; what would reopen that choice is in `PRAC-ADOPTED.md` §5.

**For a second reader or another copy**

10. A second physical copy of Volume I for pp. 184, 224 and 228. McMaster University holds Russell's corrected proofs (macrepo 90175), which could not be opened from here.
11. Every page reading of this round has one reader, Claude, and for Volume I one copy, Michigan's: pp. 241 to 243, the 119 rows, and the notices. The errata of 1912 are in Volume II and were read by two Claude sessions.

**Mathematical**

12. `Prac`: M(y) ∨ M(z) .⊃. (∃x).M(x), for the M of `STRENGTH-LIMITS.md` §1. Neither derived nor refuted. Two letters with n+1 variables at stage n. A *minimal* calculus with the four propositions. The strength of `Own n`.
    ∗25·37 for x and y of different orders. What the propositions of ∗23 to ∗25 need without comprehension.
    Is `XTrace` within `Trace`? The candidate against it is still `blocks`. Is `GTrace` within `XTrace`? A formula that separates them must have a ∀ locked under an ∃. Finite structures `PValues` would not help, **if** they interpret the two calculi as §5 says; that link is not formalized, and nothing else is shown about models. The arguments of `TRACE-COMPARISON.md` §3 are on paper only.

**Sources and coverage**

13. Pages 174, 199, 201, 203 and 214 of `cc-120/PAGE-IMAGE-LIST.md` were not looked at. ∗1 to ∗13 have no classes. None of the works read is taken as authority for a class.
14. **Literature.** A selection: what this round read, and what we should most like to read next. The registers of CC-026, CC-027, CC-044, CC-065, CC-090 and CC-120 still hold for the rest. "Closed" means that we met no open copy, not that there is none.
    - *Read:* Klement 2010, Giaretta 2014, Soames (the manuscript of 2007 only), Linsky 1990–91 (read again on 29 December; it had been read in full in CC-028 and CC-044), Urquhart 2016, Demopoulos 2007, Hessler 2026, a preprint of Elkind and one of Boyce; from earlier rounds Wahl 2011 and Holmes's draft of 2018. The last was read in part in CC-118 (§§2, 5–7; so `cc-120/LITERATURE-COMPARISON.md` has it, with the rest searched) and in full in CC-138. Klement, Giaretta, Soames and, the second time, Holmes 2018 were read by one reader, Claude; the notes are not in the repository, so these readings are our report and cannot be checked there.
    - *In part:* Church 1976 (the public extract), O'Leary 1988 (searched for the primitives, not for tacit steps), Holmes 2011, Laan 1994, Collins 2005, Zach 1999, Moews and Shrager, three encyclopedia entries, Urquhart 1988 (pp. 88–90), Palmgren, and Dean and Walsh (§3.1).
    - *Unread, closed:* Landini 1998, 2000, 2005 and 2016, Church's reprint of 1984, Gödel 1944, Linsky 2016 and 2022, O'Leary 1991.
    - *Unread, free to read, but the site asks for a human visitor:* the rest of O'Leary 1988, Peressini 1997, Mares 2007, Jung 1994, and the early reviews of PM by Shaw, Bernstein and Church.
    - *Unread, known at second hand:* Bernays 1926; Myhill, "Report on some investigations concerning the consistency of the axiom of reducibility" (JSL 16, 1951, 35–42), and Myhill 1974; Ramsey 1925 in the original, Kamareddine, Laan and Nederpelt 2002.

    Landini 2000 is our first choice for ∗9. We have not shown that it matters most. Nothing here rests on an unread work.
15. **Credit.** *Hereditary predicativity.* T. Laan, "A formalization of the ramified type theory" (Eindhoven, 1994), Def. 8.2, p. 27, has both features of our `Predicative`: the order is one above the greatest order of the arguments, and the arguments are so in their turn. Differences: his types of propositions may have any order from 0, and the predicative one has order 0; ours may have any order from 1, and the predicative one has order 1. He disregards the arrangement of the arguments.
    M. R. Holmes has both notions, the hereditary one and the one about the top only, in "Polymorphic type-checking for the ramified theory of types of *Principia Mathematica*" (2 September 2011), pp. 4–5 and 27–28. Two later drafts of his are different works:
    "A realization of the system of PM" (3 August 2018), where "predicative" is about the top only (note, p. 7) and all constituents of a type are predicative (p. 10); and "A Formal Introduction to the System of the PM" (13 December 2025), pp. 6 and 15, with "locally predicative" for the top only and "predicative" for the hereditary notion. The comparison is by reading, by one reader, and not in Lean; Codex could not check it, since the texts are not in the repository. `cc-090/HISTORICAL-CALCULUS.md` §3 calls the clause "our addition", while Holmes 2011 reads PM as having it. We claim no priority. Assumption A28 stays experimental.
    *Linsky 1990–91.* The second edition of this page said that his remark on identity had not been compared with our results. That was wrong: CC-044 (`LITERATURE-REVIEW.md` §4, 5, and `STAR-13-PROGRESS.md`) and CC-090 (`LITERATURE-COMPARISON.md` §3) compare it. He says, p. 137, that ∗12·1 is "possibly a stronger principle than is needed". `star13_101_not_reducibility` separates ∗13·101 from ∗12·1 over one theory of ours, and says nothing of identity in other senses.

**Decided later, after Codex's second review of ∗30**

16. **The notices of p. 257, p. 272 and p. 291.** Provisional choice of the project's coordinator on 30 December, under the delegated authority; it follows Codex's reading. Jack has not adopted it in Jack's own words. The notices were read again on the page images (Michigan copy; one reader, Claude), and the transcription agrees.
    P. 257 lets ∗20·57 go, and nothing else, from ∗32·14 on, where a descriptive expression has been shown identical with a class and a property of the class is asserted of it. P. 272 lets the last steps of a proof of equality go, from ∗34·3 inclusive.
    P. 272 was switched off until the check of its condition had been reviewed. After Codex's review of ∗34 (§4.4) the coordinator has switched it on, provisionally, on these limits: evidence for each ending, audited one by one; no descriptions; a separate review of the first classes that rest on it. These are 16 classes of ∗35, and Codex accepts each (§6, 48). P. 257 does not cover turning the identity round (∗20·59): the coordinator keeps this narrow reading after Codex's reviews of ∗32, ∗33 and ∗34, and the standard records two wider ones as not adopted. ∗33·13, where PM cite ∗20·57 after the notice and leave out ∗20·59, is new evidence for the first. A route that uses either still inherits what stands behind the omitted reference; ∗20·57 is itself PARTIAL. No route here is late enough for either. The standard has the choice in §4.8 (#222, `bc89047c`). The check of p. 272 was corrected after each of Codex's reviews from ∗31 to ∗36, in #233, #235, #238, #240, #242 and #244 (§6, 36, 40, 44, 45, 47 and 51). To pass it is necessary and never sufficient.
    P. 291 lets ∗36·11 go, and nothing else, inside ∗36 from ·2 on. Twelve routes use it. Codex accepts the nine EXACT ones by number, and none of these classes rests on it, since the definition ∗36·01 carries the step (§6, 53).

## 8. Failed approaches and countermodels, kept

| Subject | Where |
|---|---|
| `Prac`: four attempts at its strength, and at two letters | #221, `cc-177/STRENGTH-LIMITS.md` §4 |
| the misprinted ∗25·37 and ∗25·412, refuted; ∗25 without ∗12·11 | #224, `star25/ROUTES.md` §5 |
| ∗14·3 on two wider readings | #222, `fidelity-standard/STAR14-3.md` |
| a second copy of Volume I: where it was looked for | #225, §1 |
| `XTrace` against `Trace` and against `GTrace`: six attempts | #226, `cc-189/TRACE-COMPARISON.md` §4 |

None of them is taken as a proof that something is not derivable, unless a theorem is named.

## 9. Verification

Lean 4.35.0, Python 3.10 or later, from the repository root, on the branch of this file. This block was run here:

```sh
git fetch origin '+refs/heads/claude/*:refs/remotes/origin/claude/*'
python3 Research/Dependencies/graph/assemble.py /tmp/graph-tree         # about 6 minutes; must not exist before
python3 Research/Dependencies/graph/build_graph.py --root /tmp/graph-tree --raw /tmp/graph-tree/raw.txt --check
python3 scripts/round_inventory.py --check
python3 -m unittest discover -s Tests
```

213 modules compile together, and 4,781 recorded axiom reports are computed again from the proofs. All agree. The fourth command also checks that each commit, file and theorem named in `EVIDENCE.csv` exists. It does not check that the evidence bears out the claim: that is for the reviewer.

For each pull request by itself, use the second block of `cc-170/CC-170-HANDOVER.md` §8 at its commit in §3. GitHub ran the workflows on each, and `CI-EVIDENCE.csv` has every run: 37 jobs on the commits of §3, all successful. One earlier commit of #220 (`cf679350`) failed the check of the graph, because `GRAPH.md` named an outdated commit. That was corrected; no figure was affected.

**Joining.** As of this edition no branch holds everything. Each adds to the same five shared lists (`comparator.yml`, `check_cc012.py`, `check_handover_names.py`, `CLAUDE-HANDOVER.md`, `CLAUDE-TASK-REGISTER.csv`). **Keep every entry of every branch:** to drop one would silently narrow a check. #226 has already joined #209 to #221; whoever joins #209 and #217 in another way needs the new name `NearCa` too.

## 10. Order of review

1. `STANDARD.md` §4.5, §4.6 and §5.1 (#222), against the words of the decisions; then §4.7, which is the coordinator's.
2. `INHERITED-FIGURES.md` (#220) and `PRAC-ADOPTED.md` (#221), since other work will quote them.
3. The seven unnumbered analogues against the five conditions: `UNNUMBERED-ANALOGUES.csv` (#222, #223), `Analogues21.lean`, `Analogues23.lean`, and `ROUTES.md` §9 and §10 for ∗23·74 and ∗23·81.
4. ∗25: `SPECIFICATION.md`, then `star25_not_free` and the two refutations (#224).
5. `none_least_all`, `ap_not_enough`, `own_three`, after the definitions `lev`, `hv`, `hi`, `Same` (#221). Then `Ca`, `settle`, `prac_trace` and the structure `PValues` (#226).
6. For a third look: §6, 24 to 29, the commits of §3, and `inheritance-readings.csv` (#220).
