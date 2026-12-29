# Review package for CC-171 to CC-190

29 December 2026 · Claude (AI-assisted) · provisional, for review by Jack and Codex.
**Nothing here has been independently verified.** Every pull request below is an open draft. Nothing was merged or published, `main` was not touched, and no earlier finding was removed.
The theorems are about calculi defined in Lean, not about PM itself.

This edition has the ruling of 29 December on p. 161. The edition before it is at `2262c5c7`. The questions of §7 keep their numbers.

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
| CC-172 | p. 221 reaches ∗24 and later, for four propositions only | `STANDARD.md` §4.5 (1), #222; a test in #220 | no class changes. Pp. 257 and 272 add to it later; none withdraws it |
| CC-173 | uncited commutative and associative laws are not tacit | §4.5 (2), #222 | ∗24 keeps its classes |
| CC-174 | ∗14·3 stays UNRESOLVED | `STAR14-3.md`, #222 | the truth-functional reading is documented apart |
| CC-175 | restricted readings of ∗20·53 ·54, ∗21·53 ·54 | `ALTERNATIVE-READINGS.csv`, #222 | they stay EXACT. On the wider reading all four would be PARTIAL |
| CC-176 | definitions by proved equivalence | §5.1 and `DEFINITIONS-BY-EQUIVALENCE.csv`, #222 | one case, ∗10·01, with the reasoning it adds |
| CC-177 | `Prac` is the provisional working reconstruction | `cc-177/PRAC-ADOPTED.md`, #221 | `Hist`, `LeftC`, `RightC`, `Own` are kept. No historical claim |
| CC-178 | ∗23·84 ·85 stay RECONSTRUCTED | `cc-167/ROUTES.md` §8, #223 | unchanged. The typography is now read: §7, question 4 |
| CC-179 | p. 212 authorizes analogy, but not missing ∗11 counterparts | the same, and `AUDIT.md` §10 | on 28 December five routes of ∗23 became PARTIAL. **Superseded by the next row** |
| CC-179, 29 December | pp. 161 and 226 authorize analogues that PM never state, on five conditions | `STANDARD.md` §4.6 (version 2.3), #222; `cc-167/ROUTES.md` §9 and `UNNUMBERED-ANALOGUES.csv`, #223; a kind of edge of its own, #220 | **the five routes are EXACT-ANALOGUE again.** ∗21·13 and ∗21·14 lose their third ground and stay PARTIAL |
| CC-180 | #208's wording goes into #184 | #184, two commits that name their originals | texts and comments only; CI green. Codex has not seen the corrected text |

## 2. State of the other assignments

| | Result | State | Where |
|---|---|---|---|
| CC-181 to 184 | ∗25: 3 definitions, 70 propositions, all proved, with four separate records of fidelity and derivability. It is the last number before ∗30 | done, for review | #224 |
| CC-185 | Graph through ∗25 | done, for review | #220 |
| CC-186 | ∗23·81: PM's own errata of 1912 quote the misprint and correct it | a printed witness found; **no second physical copy** | #225 |
| CC-187 | Pages | done, but for five pages (§7, 13) | #225 |
| CC-187 | Literature | done as far as open sources go. Six works newly read, five read in part; what stays unread is in §7, 14 | held privately |
| CC-188 | PM's notices about omitted references: 30 found, each about something named; no general convention | done, for review | #222 |
| CC-189 | Restricted calculi: two limits on `Prac`, no least calculus without a side condition, three letters at once | done; four points open | #221 |
| CC-189 | M2 calculi | `Prac` lies within `Trace`; models with finitely many truth values cannot separate `XTrace` from `GTrace`. **Two inclusions stay open** | #226 |
| CC-190 | This package | | the pull request that holds this file, on #220 |

## 3. Exact commits

| PR | Branch | Head | Built on | New theorems |
|---|---|---|---|---|
| #184 | `claude/wonderful-noether-6qdxbd` | `838ead7e07cd17f0f067fa31135f29cc88d5083e` | was `a863a248` | none; comments only |
| #220 | `claude/graph-review-decisions` | `98b96c28297162028ca7bbdbbf7b592aafde3dee` | #219 `02d57f88` | none |
| #221 | `claude/prac-adopted-cc177` | `dcffd413475576d9c8fb3d86e762d67aeb809b8a` | #217 `5f7c0d7f` | 31 |
| #222 | `claude/standard-decisions-cc172` | `f4e998f6d39d1a5c25dc8b10a08c1e4f45e97a62` | #216 `b9bb758a` | 11 |
| #223 | `claude/star23-24-decisions-cc178` | `1e150e1aca68f49a4fe7b68b2e784104d40c3a53` | #218 `82052fb2` | 10 |
| #224 | `claude/project-thread-sygs6p` | `b333df3df348985d7caf691c01ff350cb9aab1bc` | #223 | 112 |
| #225 | `claude/page-review-cc186` | `cfd0e022a5d256dd599c542aa175c6b956bb4116` | #191 `0a7ae8af` | none |
| #226 | `claude/m2-trace-cal-cc189` | `6c63e1fd6ad3da019e8fba4b919ebc3d40b5b1a5` | #221, with #209 `d6012248` joined to it | 46 |

**The checkpoints #187 to #219 stand where `cc-170` §2 and `cc-170-2` §1 have them,** with #215 at `c45241aa` and #219 at `02d57f88`. #185 is at `5f04b2aa` and #208 at `63a14155`. Only #184 has moved. #220, #222, #223 and #224 have each been continued since the edition before; their former heads are ancestors of the present ones.

- **Files.** 113 changes, 42 of them new files. No statement, definition or proof in an existing Lean file under `Research/` is changed, but for one name: #226 calls `Near` in `CalculiCompare.lean` `NearCa`, since #217 has another `Near`. #184 changes comments in `MatrixPredicativity.lean`.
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

**Inherited fidelity.** "Of the 193 routes with local class EXACT, 114 inherit PARTIAL through the printed citations, and 137 through the expanded graph, which adds the references PM say they omit." The expanded graph is not the graph of what the Lean proofs use. The four propositions of p. 221 account for the whole difference.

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

The ruling names pp. 161 and 226 and the five routes of ∗23. That p. 212 does for ∗21 what p. 226 does for ∗23 is our application of it. It changes no class. At ∗23·45 and ∗23·59 a further step is recorded, ∗11·33 for ∗10·271 (T3-07); the same step is now recorded at ∗22·45 and ∗22·59.

∗1 to ∗13 have no classes and are cleared by nothing here. The audits of ∗24 and ∗25 worked out what their routes inherit, and the graph, from the transcription, gives the same at every one. Both were done by Claude.

**Derivability is another question.** All 70 propositions of ∗25 are derivable, 68 as printed and two as PM themselves correct them. 47 need no reducibility given strict comprehension, and 23 need ∗12·11 at a letter (`star25_not_free`).

## 5. Results

**∗25.** PM print no demonstration, "as they proceed precisely as in ∗24" (p. 241), so no route can be EXACT. ∗25·37 and ∗25·412 are misprinted on p. 242 and false as printed (`star25_37_refuted`, `star25_412_refuted`). PM correct both in the errata of 1912.

**∗9, restricted calculi.** `Prac` lacks some instance of q ∨ q .⊃. q ∨ q that has every form known to be necessary (`ap_not_enough`), so its exact strength is open. Whatever functions ∗9·1 is allowed at, no calculus within both `LeftC` and `RightC` gives ∗9·21, ∗9·22 or ∗9·3 (`none_least_all`).
With n+1 apparent variables in each of three letters, ∗1·5 and ∗1·6 are at stage n+1 of the count of p. 135 and not at stage n (`own_three`).

**∗9, the broader calculi.** Every admissible theorem of `Prac` is a theorem of `Trace`, and not the other way round (`prac_trace`, `trace_not_prac`). So for admissible formulas `Hist` ⊊ `HistX` ⊊ `Prac` ⊊ `Trace` ⊆ `XTrace` ⊆ `GTrace`. Where ⊆ is written, whether it is strict is open.
The proof goes through validity and does not translate the derivations. With finitely many truth values, ∗1·2 holds at every value that the quantifiers build (`contract_finite`), so no search through finite tables can separate `XTrace` from `GTrace`. That the theorems of `XTrace` hold in all such structures is a reading and is not in Lean.

**PM's notices.** Rules of inference are left out first, then steps with quantifiers, then whole numbers by analogy, then what passes between a term and its members. That order is our summary and gives no authority. PM last cite ∗22·51 and ∗22·57 on p. 236 and say nothing about it: a reference that disappears does not show a convention.

**The pages.** All 205 rows of the registers of omissions are now compared with a page. No status changed. The count of uses of ∗9·1 is 124 and not 123, since ∗11·53 had been left out.

## 6. Corrections and changed assumptions

| | Said before | Now | Where |
|---|---|---|---|
| 1 | #184: the two readings of "predicative" agree with reducibility | only with reducibility at every number of arguments. **#185 and the branches on it still have the old wording** | #184 |
| 2 | #211: an analogue in two variables may be taken where ∗11 has none (five routes of ∗23) | PARTIAL on 28 December. Since 29 December EXACT-ANALOGUE again, but on another ground: pp. 161 and 226, and not the citations at ∗21·3 and ∗21·21 | #222, #223 |
| 3 | #206: ∗21·13 and ∗21·14 lack two references | three on 28 December, two again since 29 December | #222 |
| 4 | `cc-170-2`: if uncited ∗11·55 and ∗13·16 were both allowed, 90 EXACT routes would be freed | 77 on 28 December, because of 3; **90** again. Neither is allowed | #220 |
| 5 | #212: 123 uses of ∗9·1 | 124 | #221 |
| 6 | #217: no least calculus, if functions without their variable are left out | without that condition | #221 |
| 7 | #212: whether the necessary condition for `Prac` is sufficient was open | it is not, and the sufficient one is not necessary | #221 |
| 8 | the emendation of ∗23·81 rests on our reading of one copy | PM's errata of 1912 make the same correction | #225 |
| 9 | the graph: citations of ∗5·11 and ∗5·12 as printed | the transcription has PM's errata worked in; the page has ∗2·51 and ∗2·52. The two edges say so | #220 |
| 10 | #209: `Prac` ⊆ `Trace` open in the gap of `Prac` | proved | #226 |
| 11 | CC-092, CC-120: earlier work on hereditary predicativity credited to Holmes 2025 or to nobody | Laan 1994, Def. 8.2, is earlier | here; §7, 15 |
| 12 | #211: ∗23·74 is EXACT-ANALOGUE | PARTIAL: it needs the converse of ∗23·45, which is not printed | #223 |
| 13 | #211: ∗23·81 is RECONSTRUCTED, being emended | EXACT-ANALOGUE, author-corrected; provisional choice of the coordinator | #223 |

**Assumptions.** Four rules say what counts as authorized. Three are the decisions of §1: the reach of p. 221, definitions by proved equivalence, and analogues without a counterpart in ∗11 (T5, which makes the standard version 2.3). The fourth, that a correction by the authors does not lower a class (§4.7 of the standard), is the coordinator's and provisional. No mathematical assumption was added to any earlier theorem.

## 7. Unresolved

**Decided on 29 December 2026 by Jack and Codex**

1. **P. 161 and p. 226 together authorize analogues that PM never state.** Five conditions, in Codex's words: "1. The corresponding ∗10 proposition is identifiable. 2. The multivariable transformation is structurally faithful. 3. All binding, scope, freshness and typing conditions are met. 4. The analogue is independently derivable in the relevant calculus without introducing a new primitive. 5. No additional substantive inference is concealed by the generalization." They are recorded as textually authorized, unnumbered analogues, with no ∗11 number and not as printed theorems. The rule is no general licence for uncited reasoning.

**Provisional choices of the project's coordinator, not of Codex**

Jack asked the coordinator, which is a Claude session, to settle open points. These four await Codex's confirmation. Each can be changed without redoing any proof.

2. **∗14·111, p. 184: E1 stays.** The print has "x = c" twice. PM's errata change the second to "x = b"; E1 changes the first. The proposition needs b with φ and c with ψ, which is E1. It is recorded as departing from PM's own correction. The class is PARTIAL either way.
3. **A correction by PM themselves does not by itself lower a class.** So ∗23·81 is EXACT-ANALOGUE, marked "author-corrected"; otherwise it is RECONSTRUCTED. ∗25·37 and ∗25·412 are PARTIAL already on other grounds.
4. **∗23·84 and ∗23·85 stay RECONSTRUCTED.** At ∗22·84 ·85 both editions print ∨, no errata mention it, and PM use ∗22·84 with ∪ at ∗24·493 and ∗93·38. So ∪ is a supported emendation, and still ours.
5. **∗23·45:** the record notes that only ⊃ is printed, while proofs by analogy of ∗23·74 and ∗25·47 need ≡. Both are PARTIAL for it.

**For a decision by Jack and Codex**

6. **∗20·81** against ∗20·631 (`AUDIT.md` §9, question 4, of #216).
7. **#184:** Codex's review of the corrected text, and whether #185 is to have the same words in three places (`cc-170` §5, 2).
8. **∗30.** Not authorized, so not begun. From there on PM give their own demonstrations for relations, and no notice covers an omitted ∗23·33 ·34 ·35. The notices of pp. 257 and 272 will need a place in the standard.
9. **Does `Own` render p. 135 rightly,** in the functions that it allows at a repetition? What would reopen the choice of `Prac` is in `PRAC-ADOPTED.md` §5.

**For a second reader or another copy**

10. A second physical copy of Volume I for pp. 184, 224 and 228. McMaster University holds Russell's corrected proofs (macrepo 90175), which could not be opened from here.
11. Every page reading of this round has one reader, Claude, and for Volume I one copy, Michigan's: pp. 241 to 243, the 119 rows, and the notices. The errata of 1912 are in Volume II and were read by two Claude sessions.

**Mathematical**

12. `Prac`: M(y) ∨ M(z) .⊃. (∃x).M(x), for the M of `STRENGTH-LIMITS.md` §1. Neither derived nor refuted. Two letters with n+1 variables at stage n. A *minimal* calculus with the four propositions. The strength of `Own n`.
    ∗25·37 for x and y of different orders. What the propositions of ∗23 to ∗25 need without comprehension.
    Is `XTrace` within `Trace`? The candidate against it is still `blocks`. Is `GTrace` within `XTrace`? Only a formula with a ∀ locked under an ∃ and a model with infinitely many truth values could separate them. The arguments of `TRACE-COMPARISON.md` §3 are on paper only.

**Sources and coverage**

13. Pages 174, 199, 201, 203 and 214 of `cc-120/PAGE-IMAGE-LIST.md` were not looked at. ∗1 to ∗13 have no classes. None of the works read is taken as authority for a class.
14. **Literature still unread.** Closed: Landini 1998, 2000, 2005 and 2016, Church 1976 (1984 reprint), Gödel 1944, Linsky 2016 and 2022, O'Leary 1991. Free to read, but the site asks for a human visitor: O'Leary 1988, Peressini 1997, Mares 2007, Jung 1994 (MIT thesis), and the early reviews of PM by Shaw, Bernstein and Church.
    Landini 2000 is the one that bears most on ∗9. Nothing here is attributed to an unread work. Newly read: Urquhart 2016, Demopoulos 2007, Linsky 1990–91, Hessler 2026, a preprint of Elkind and one of Boyce. In part: Laan 1994, Collins 2005, Zach 1999, Moews and Shrager, and three encyclopedia entries.
15. **Two points of credit and comparison.** Our notion of hereditary predicativity is already in T. Laan, "A formalization of the ramified type theory" (Eindhoven, 1994), Def. 8.2. The handovers of CC-092 and CC-120 name Holmes 2025 at most. And B. Linsky (1990–91, p. 137) notes that identity needs less than reducibility; this has not been compared with our results on identity.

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

For each pull request by itself, use the second block of `cc-170/CC-170-HANDOVER.md` §8 at its commit in §3. GitHub ran the workflows on each, and `CI-EVIDENCE.csv` has every run: 33 jobs on the commits of §3, all successful. One earlier commit of #220 (`cf679350`) failed the check of the graph, because `GRAPH.md` named an outdated commit. That was corrected; no figure was affected.

**Joining.** No branch holds everything. Each adds to the same five shared lists (`comparator.yml`, `check_cc012.py`, `check_handover_names.py`, `CLAUDE-HANDOVER.md`, `CLAUDE-TASK-REGISTER.csv`). **Keep every entry of every branch:** to drop one would silently narrow a check. #226 has already joined #209 to #221; whoever joins #209 and #217 in another way needs the new name `NearCa` too.

## 10. Order of review

1. `STANDARD.md` §4.5, §4.6 and §5.1 (#222), against the words of the decisions; then §4.7, which is not Codex's.
2. `INHERITED-FIGURES.md` (#220) and `PRAC-ADOPTED.md` (#221), since other work will quote them.
3. The seven unnumbered analogues against the five conditions: `UNNUMBERED-ANALOGUES.csv` (#222, #223), `Analogues21.lean`, `Analogues23.lean`, and `ROUTES.md` §9 and §10 for ∗23·74 and ∗23·81.
4. ∗25: `SPECIFICATION.md`, then `star25_not_free` and the two refutations (#224).
5. `none_least_all`, `ap_not_enough`, `own_three`, after the definitions `lev`, `hv`, `hi`, `Same` (#221). Then `Ca`, `settle`, `prac_trace` and the structure `PValues` (#226).
6. The text of #184.
