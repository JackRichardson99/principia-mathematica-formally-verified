# Review package for CC-146 to CC-170

26 December 2026 · Claude (AI-assisted) · provisional, for review by Jack and Codex.
**Nothing here has been independently verified, except that §4 names the pages that a second reader has seen.** Every pull request below is a draft. Nothing was merged or published in this round,
and no permanent research branch was touched. The theorems are about calculi defined in Lean, not about PM itself.

This page can be read by itself. It says what is new since `handover/cc-145-4/UPDATE.md`, and collects what is still open from all parts.

| File here | Contents |
|---|---|
| `EVIDENCE.csv` | 36 claims: what kind of evidence each has, where it is, who read the page, and what would overturn it |
| `THEOREMS.csv` | the 475 new theorems with file and axioms |
| `HISTORICAL-CLASSES.csv` | the 201 classes of ∗14, ∗20, ∗21 (as #213 has them) and ∗23, with local and inherited class. Those of ∗22 are in `cc-145-3` |
| `CHANGED-FILES.csv` | every file that each pull request changes against the one below it |

## 1. State of each assignment

| | Result | State | Where |
|---|---|---|---|
| CC-146 | The matrix and the order reading of "predicative" agree only with reducibility at **every** number of arguments. Three texts and the comments of one Lean file say so now | done, for review | #208 |
| CC-147 | Jack's decisions on ∗13·16 and ∗11·55 recorded; no class and no rule changed | done | #210 |
| CC-148 | ∗13·16 and its analogues: 28 places cited, 71 uncited | done; a lower bound | #210 |
| CC-149 | ∗11·55 and its like: 69 steps with the reference, 36 without | done; a lower bound | #210 |
| CC-150 | Direct, transitive, overlapping and jointly necessary dependence | done, for review | #207 |
| CC-151 to 154 | `Prac`, a reconstruction of the demonstrated practice; its strength; what restriction is enough; the printed routes of ∗9 | done, for review; `Prac` **not proved least** | #212 |
| CC-155 | How the calculi of ∗9 compare | done, for review; **three inclusions open** | #209 |
| CC-156, 157 | The repeated process of ∗9; 130 propositions of ∗9 to ∗11 under four calculi | done, for review | #212 |
| CC-158 | Private memorandum | with Jack, not in the repository | – |
| CC-159 to 167 | ∗23: all 72 propositions, 71 as printed and ∗23·81 emended | done, for review | #211 |
| CC-168 | Dependency graph through ∗23 | done, for review | #214 |
| CC-169 | Literature | reported; **in part**, nine works unread (§6, 13) | held privately |
| CC-170 | This package | | the pull request that holds this file, on #214 |
| added | ∗14·111 and ∗20·6 audited | done, for review | #213 |

## 2. Exact commits

| PR | Branch | Head | Built on | New theorems |
|---|---|---|---|---|
| #207 | `claude/dependency-sensitivity-cc150` | `a652dd441290f25adbc9370b61f254c2d1c9f6e6` | #205 `2fe3d284` | none |
| #208 | `claude/project-thread-afdcmp` | `63a141554c67f495f862aa6883f674b733018dee` | #184 `a863a248` | none; comments only |
| #209 | `claude/calculi-strength-cc155` | `d6012248aa24ddb9a735143e2b234966c0a5c12a` | #212 `97022f7f` | 37 |
| #210 | `claude/omission-registers` | `21f1a1851a777c85102fc8dcb9fda6e3f5067a5a` | #206 `99a95347` | none |
| #211 | `claude/project-thread-vzofuc` | `a9a6f42d5e5de82d39f75ecd644665fe8976c4bc` | #201 `e1eb9dbf` | 149 |
| #212 | `claude/practice-calculus-cc151` | `97022f7fbcbc4082595095a3ac5c29df3bf1574c` | #203 `1b249399` | 289 |
| #213 | `claude/audit-14-111-20-6` | `bdb10a116bc2872bf55a4d68183bf46175e4051e` | #210 `21f1a185` | none |
| #214 | `claude/graph-star23-cc168` | `dcacd51119032404832bfcfa64ca83dfa698a144` | #207 `a652dd44` | none |

#214 has #210 and #213 as they were before their last correction (`12109cda` and `f3881b2f`). The correction changes the registers of omissions, two shared lists and no class or Lean file, and the graph does not read the registers.

**The checkpoints stand where they were:** #184 `a863a248`, #187 `4218bf56`, #188 `dac647e7`, #189 `63ee72f0`, #191 `0a7ae8af`, #192 `ad5fc30f`, #193 `af09d9c0`, #194 `cef4f106`, #195 `a74fe868`, #196 `da0372d9`,
#197 `0bbd9a59`, #198 `7678bde8`, #199 `495498ba`, #200 `86469d50`, #201 `e1eb9dbf`, #202 `798a3e95`, #203 `1b249399`, #204 `1f8a2b94`, #205 `2fe3d284`, #206 `99a95347`.

**One has moved.** Jack merged #186 (`803c2970`) into the branch of #185 on 26 December at 16:46 UTC, before this round. #185 is now at `5f04b2aa` and holds CC-066 to CC-120; its state before was `75500e35`.
`handover/cc-120/STATUS-2026-12-26.md` there says so. The parts of this handover up to `cc-145-4` were written as if #186 were still open.

## 3. Changed files, theorems and dependencies

- 105 changes in eight pull requests, 43 of them new files. **No statement, definition or proof in an existing Lean file under `Research/` is changed.** #208 changes three comments in `Research/M3/MatrixPredicativity.lean`.
  #212 changes the tool `scripts/star911_uses.lean`: its list of the uses of ∗9·11 has two new rows, and CI checks that no older row is lost.
- No change to `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `verify.sh`, `Challenge*`, `Solution.lean` or the ledger. No check was removed or relaxed.
- 475 new theorems. None uses more than `propext`, `Classical.choice` and `Quot.sound`; 60 use none. 177 of them are verdicts on single propositions (`PracticeTable.lean`), written by a script and checked by Lean.

| New Lean file | PR | Theorems |
|---|---|---|
| `Research/M2/Practice.lean`, `PracticeExact.lean`, `PracticeMinimum.lean` | #212 | 19, 37, 28 |
| `Research/M2/PracticeRoutes.lean`, `RepeatMeasures.lean`, `PracticeTable.lean` | #212 | 12, 16, 177 |
| `Research/M2/CalculiCompare.lean` | #209 | 37 |
| `Research/M3/Star23.lean`, `Star23Premisses.lean` | #211 | 98, 21 |
| `Research/M3/Star23Symbols.lean`, `Star23Negative.lean` | #211 | 17, 13 |

**The dependency graph** has 735 nodes and seven layers, which are not mixed: historical (printed citations 2,024, our reading 523, instances of ∗9·1 and ∗9·11 123), mathematical (uses in Lean 22,388, assumptions 17,182, strength 98)
and experimental (extensions 1,186).

**Necessity in ∗23.** Given strict comprehension, 58 of the 72 need no reducibility, and each of the other 14 is as strong as ∗12·11. ∗12·1 is then needed for none.

## 4. Results on the historical side

### Classes of routes

| Local class | ∗14, ∗20, ∗21 | ∗22 | ∗23 | All |
|---|---|---|---|---|
| EXACT | 79 | 58 | – | **137** |
| EXACT-ANALOGUE | 14 | 4 | 61 | **79** |
| RECONSTRUCTED | 14 | 2 | 3 | **19** |
| PARTIAL | 22 | 8 | 8 | **38** |
| All | 129 | 72 | 72 | **273** |

- **"EXACT" is about a route's own demonstration.** Of the 137, 66 inherit PARTIAL through the printed citations, and 88 if one adds the references that PM say they leave out. 84 of the 137 rest on references alone, with no printed line to compare.
- Of the 61 in ∗23, 34 inherit PARTIAL, or 55 with the added references. None is EXACT, since PM print no demonstration in ∗23.
- **21 numbers from ∗14 on have no class**, and ∗1 to ∗13 have none at all. They count neither as PARTIAL nor as cleared. None of the 21 stands behind an EXACT route.
- No class was changed to improve a total. The figures of `cc-145-4` changed because ∗23, ∗14·111 and ∗20·6 were added, and ∗21·633 was corrected.

**What the inherited figure turns on.** Of the 66, 13 cite a PARTIAL route themselves and 53 inherit only through others. ∗20·13 and ∗20·14 are jointly necessary for 36: to repair one alone frees none.
41 of the 66 have, for each PARTIAL number behind them taken singly, some Lean proof that does without it. That is about the proposition and not about the printed route.

### ∗9

- `Hist` is the **elementary-restriction reconstruction**. `Prac` is a separate **reconstruction of the demonstrated practice**. Neither is claimed to be the one historical calculus, and no theorem decides it.
- Of 130 propositions of ∗9 to ∗11: `Hist` proves 32, `HistX` 34, `Stage` 57, `Prac` 85. `Prac` has all 29 of ∗9 and all 49 of ∗10, and 7 of the 52 of ∗11.
- For admissible formulas: `Hist` ⊊ `HistX` ⊊ `Prac`; `HistX` ⊊ `Trace` ⊆ `XTrace` ⊆ `GTrace`; `Hist` ⊊ `Stage` ⊊ `Trace`; `HistX` ∩ `Stage` = `Hist`. Where ⊆ is written, whether it is strict is open.

### Who has read the pages

| Pages | Readers |
|---|---|
| 139, 186, 187, 201 | Claude, and Codex independently, as Jack reports |
| the places of CC-125 (∗14·131, ∗14·15, ∗14·32, ∗20·03, ∗21·111, ∗21·702, ∗20·703) | Claude and Codex, as Jack reports |
| 134, 135, 140, 184, 206, 226 to 228, and the pages of 72 rows of the omission registers | Claude only, one copy (Michigan) |
| all else | the transcription, Project Gutenberg 78050 |

## 5. Corrections to earlier statements

The checkpoints are not edited, so where no pull request is named the correction stands only here.

| | Said before | Correct | Where corrected |
|---|---|---|---|
| 1 | #184: with reducibility the matrix and the order reading agree | only with reducibility at every number of arguments; not with ∗12·1 and ∗12·11 alone | #208 |
| 2 | #185 has the same sentence without the qualification in question 16 of `cc-090/OPEN-MATHEMATICAL-QUESTIONS.md`, `cc-090/THEORY-HIERARCHY.md` §5, and A32 of `cc-120/ASSUMPTION-REGISTER.csv` | the same. The qualification is wanting there; the theorems are right | here |
| 3 | #203: PM do not say how a repetition is counted | they do, p. 135: from n apparent variables to n+1, in the propositions put for p, q, r | #212 |
| 4 | #196, #203: PM go beyond p. 134 in line (3) of ∗9·21 and ∗9·22 | in line (5) of ∗9·3, p. 140, too | #212 |
| 5 | #202: ∗21·633 inherits "none" | RECONSTRUCTED, through ∗20·633 | #213 |
| 6 | `cc-120`: ∗14·111 followed "in part" | PARTIAL: ∗11·23 is not cited. ∗14·112, ·113 and ·145 now inherit PARTIAL | #213 |
| 7 | #200: 44 routes hang on T3 | 47 | #202 |
| 8 | `cc-145-4`: 65 of 136 EXACT routes inherit PARTIAL, 23 numbers unaudited | 66 of 137, and 21 | #214 |
| 9 | #210, first version (`12109cda`): 66 uncited places, and none in ∗13 | 71, two of them in ∗13: ∗13·192 line (2), p. 179, and ∗13·3 line (5), p. 180. No class hangs on the five | #210, `omissions/REPORT.md` §6 |
| 10 | the first version did not name earlier work on the same point | the public Lean project of W. McGinnis (`willmcginnis/principia-mathematica-lean`) already recorded uncited uses of ∗13·16, and the two places in ∗13 were found through it. His ledgers cover 45 of the propositions of the first version and agree at 41. We did not build or check that project | #210, the same |

**Emendations of the print.** E1 to E6 are in `cc-126/EMENDATIONS.csv` and E7 to E9 in `audit-186/EMENDATIONS.csv`. New is ∗23·81, p. 228: the right side is printed ∸R ⋐ ∸S and has to be ∸S ⋐ ∸R. As printed it is refutable (`star23_81_refuted`).
E1, E5, E7, E8 and ∗23·81 rest on Claude's reading of one copy.

## 6. Unresolved

**For a decision by Jack and Codex**

1. **Which inherited figure is to be quoted**, 66 or 88 (for ∗23: 34 or 55)?
2. **Is `Prac` the best reading of the practice?** For it: it gives all of ∗9 and ∗10. Against: it is not proved least, and it does not count repetitions as p. 135 does.
3. **∗23·84 and ∗23·85:** RECONSTRUCTED, or EXACT-ANALOGUE? They are printed rightly, and only their models in ∗22 are emended. The lower class was taken.
4. **Five routes of ∗23** (·351 ·45 ·551 ·59 ·73) use a proposition of ∗10 with no printed counterpart in ∗11. If that is not allowed they become PARTIAL.
5. **∗20·6:** may a definition of PM (∗10·01) be a proved equivalence in Lean where the calculus takes (∃x) as primitive? If not, ∗20·6 is not EXACT. No other classed route cites it.
6. **T4 and p. 212.** PM say there that the carrying over of propositions about individuals to relations will not be referred to each time. Should this go under T4? It would not cover ∗13·16 or ∗21·21.
7. **#208:** Codex's review of its wording, and whether it is to go into the branch of #184. If it does, the three places in #185 (§5, 2) want the same words.

**For a second reader or another copy**

8. ∗14·111, p. 184, "x = c" in the last line: a first-edition copy other than Michigan's.
9. ∗23·81, p. 228. ∗22·84 and ·85, p. 224. ∗14·16, p. 188. ∗20·63, p. 207. Line (5) of ∗9·3, p. 140. The passage on p. 135. The class of each row of `cc-151/STAR-9-1-USES.csv` on pp. 141 to 167.

**Mathematical**

10. `GTrace` ⊆ `XTrace`? Only a formula with a ∀ locked under an ∃ can separate them. `XTrace` ⊆ `Trace`? A candidate is `blocks`. `Prac` ⊆ `Trace`, in the gap of `Prac`?
11. The strength of `Prac` between `prac_iff` and `prac_ap`; a weaker uniform extension; a calculus for PM's own measure of repetition.
12. Which of the 52 propositions of ∗23 that comprehension gives need a premiss without it. The premisses of ∗20 and ∗21 marked "not shown" in `cc-120/MINIMAL-DEPENDENCIES.csv`.

**Sources and coverage**

13. Unread: Landini 1998, 2000 and 2016, O'Leary 1988, Gödel 1944, Linsky 2016 and 2022, Peressini 1997, Mares 2007. Church 1976 was read only in extract. Nothing here is attributed to them.
14. The 21 unaudited numbers: ∗14·123 ·124 ·131 ·14 ·144 ·203 ·3 ·32; ∗20·19 ·191 ·25 ·53 ·54 ·71 ·81; ∗21·19 ·191 ·53 ·54 ·6 ·71. ∗14·14 and ∗14·144 have uncited steps in the registers.
15. 132 of the 204 rows of the omission registers were not compared with a page image.

## 7. Failed approaches and countermodels, kept

None of them is taken as a proof that something is not derivable, unless a theorem is named.

| Subject | Where |
|---|---|
| `Prac` and the measures of repetition | #212, `cc-151/PRACTICE-CALCULUS.md` §8 |
| `XTrace` against `Trace`, and the example `blocks` | #209, `cc-155/COMPARISON.md` §4 |
| ∗23 without ∗12·11, or as printed at ∗23·81; nine wrong forms refuted or not derivable | #211, `cc-167/ROUTES.md` §5, `SPECIFICATION.md` §5, `Star23Negative.lean` |
| ∗20·13 with one reference only, or with a wider scope | #206, `fidelity-standard/STAR20-13-14.md` |
| `XTrace` against `GTrace` | `cc-124`, `cc-137`, `cc-137-prefix`, each `OPEN-AND-FAILED.md` |

## 8. Verification

Lean 4.35.0, Python 3.10 or later, from the repository root.

**The graph and this package**, on the branch of this file. This block was run here:

```sh
git fetch origin '+refs/heads/claude/*:refs/remotes/origin/claude/*'
python3 Research/Dependencies/graph/assemble.py /tmp/graph-tree         # about 6 minutes; must not exist before
python3 Research/Dependencies/graph/build_graph.py --root /tmp/graph-tree --raw /tmp/graph-tree/raw.txt --check
python3 scripts/round_inventory.py --check
python3 -m unittest discover -s Tests
```

The first two steps lay the Lean files of all branches together: 198 modules compile, 4,194 recorded axiom reports are computed again from the proofs, and all agree. The fourth also checks that each commit, file and theorem named in
`EVIDENCE.csv` exists. It does not check that the evidence bears out the claim: that is for the reviewer.

**Each pull request by itself**, after `git switch --detach` to its commit in §2. GitHub's workflows run these; they were not run again for this package:

```sh
lake build Solution Calculus Challenge
python3 scripts/check_cc012.py                        # about 4 minutes
python3 scripts/reducibility_dependencies.py --check
python3 scripts/ramified_regression.py                # with two new controls on #211
python3 scripts/check_handover_names.py
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
python3 scripts/semantic_regression.py --self-test
bash verify.sh                                        # needs bubblewrap
for d in handover/*/; do [ -f "$d/SHA256SUMS" ] && (cd "$d" && sha256sum -c SHA256SUMS); done
python3 scripts/check_fidelity_tables.py              # #210, #213
python3 scripts/check_omission_tables.py              # #210, #213
python3 scripts/hist_table.py --check                 # #209, #212
python3 scripts/hist_table_2.py --check               # #209, #212
python3 scripts/practice_table.py --check             # #209, #212
```

**Joining the branches.** No branch holds everything. In a trial join of all the heads (nothing was kept) git reported conflicts in the same five files as before: `comparator.yml`, `check_cc012.py`, `check_handover_names.py`,
`CLAUDE-HANDOVER.md` and `CLAUDE-TASK-REGISTER.csv`. Each branch adds to the same lists there. **Keep every entry of every branch:** to drop one would silently narrow a check. #208 joins without a conflict.

## 9. Order of review

1. The definitions, since every claim that something is not derivable rests on them: `Apt`, `Fl`, `Ap`, `Count`, `Depth` in #212; then `inR`, `SubR` and the operations in #211.
2. `prac_iff`, `prac_ap`, `not_allU`, `not_line3_93` (#212); `trace_near`, `xtrace_free`, `compare` (#209); `star23_strict`, `star23_need`, `binary_not_enough` (#211).
3. The pages of §6, 8 and 9, with the claims of `EVIDENCE.csv` whose reader is Claude alone.
4. In #213, `AUDIT.md` §8. In #211, `ROUTES.md` §3. Then the classes most exposed: if ∗14·1 proved PARTIAL, 16 more EXACT routes would inherit it, and if ∗20·1 did, 12 (`SENSITIVITY.md`).
5. In #214, the layer `instance` and the edges of ∗23.
