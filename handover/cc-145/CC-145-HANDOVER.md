# Review handover for CC-125 to CC-145

25 December 2026 · Claude (AI-assisted) · provisional, for review by Jack and Codex.
**Nothing here has been independently verified, except where §4 names a second reader of a page.** Every
pull request is a draft. Nothing was merged or published, #184 to #189 stand at the commits they had, and
no existing Lean file was changed. The theorems are about calculi defined in Lean, not about PM itself.

## 1. State of each assignment

| | Result | State | Where |
|---|---|---|---|
| CC-125 | Seven readings reconciled. Codex confirmed ∗14·131, ·15, ·32, ∗20·03, ·703, ∗21·111, ·702, as Jack reports | **∗14·111 not closed** | #191 |
| CC-126 | Six classes defined | **definitions not yet approved** | #193 |
| CC-127 | Of #189's 16 "exact" routes 4 are EXACT, 5 EXACT-ANALOGUE, 7 RECONSTRUCTED; its other nine are PARTIAL | done, for review | #193 |
| CC-128 | Six emendations recorded, E1 to E6 | done, for review | #193 |
| CC-129 | Calculus `Hist`: ∗9·1 at elementary functions only. `Trace` unchanged | done, for review | #196 |
| CC-130 | The print uses ∗9·11 once, in ∗9·31, at an elementary function | done, for review | #196 |
| CC-131 to 133 | ∗9·21, ∗9·22, ∗9·31 are **not derivable** in `Hist` | done, for review | #196 |
| CC-134 | 130 propositions of ∗9 to ∗11: 32 in `Hist`, 98 need more (elementary letters) | done, for review | #196 |
| CC-135 | Generalized ∗9·1 is **not admissible** in `Hist`; conservative exactly for the prefixes ∀…∀ and ∀…∀∃ | done, for review | #196 |
| CC-136 | `XTrace` against `GTrace`: two more equivalent statements | **undecided** | #192 |
| CC-137 | p ∨ q .⊃. q ∨ p in `Trace` with one quantifier in each letter | **in part** | #192 |
| CC-138 | Literature | **in part**: five works unread (§6) | project files |
| CC-139 | Comparison with scholars and other formalizations | drafted | project files |
| CC-140, 141 | ∗22: inventory of 79 numbers, specification | done, for review | #195 |
| CC-142 | ∗22·1 to ·52: 30 propositions, 6 definitions | done, for review; ∗22·54 to ·95 not begun | #195 |
| CC-143 | Dependency graph, ∗1 to ∗22 | done, for review | #194 |
| CC-144 | Proposed project instructions | with Jack, not saved | not in the repository |
| CC-145 | This handover | | #194 |

"Project files" are Jack's private files. They are not in the repository, by instruction.

## 2. Exact commits

| PR | Branch | Head | Built on | New theorems recorded |
|---|---|---|---|---|
| #186 | `claude/historical-classes-cc091` | `803c29707b554fcd26032a94b035c5934353e9f8` | #185 `75500e35` | checkpoint |
| #187 | `claude/project-thread-0wg2v0` | `4218bf563fffff77fe53325ab64f128d1a0e62a7` | #186 | checkpoint, no Lean |
| #188 | `claude/project-thread-3xl266` | `dac647e77a34c0d3654b93479bd5585c8c80cf7e` | #186 | checkpoint, 131 |
| #189 | `claude/project-thread-n2i8q9` | `63ee72f0cd49027430f30b7a00a8d775b56fda2f` | #186 | checkpoint, 77 |
| #191 | `claude/readings-cc125` | `0a7ae8afaef1cad0b0c681e264337bbbff8962fd` | #187 | none, no Lean |
| #192 | `claude/m2-cases-cc136` | `ad5fc30f52b0f3c40cc0beac605fefbc499ed37e` | #188 | 18 |
| #193 | `claude/route-fidelity-cc126` | `af09d9c079e39c804a50840a14bc42c939bdb2fd` | #189 | 22 |
| #194 | `claude/project-thread-g8fakf` | graph `8e4cf743887f933276c394516aa63b1be15f7676`; this handover is the commit after it | #186 | none |
| #195 | `claude/project-thread-7wx1sf` | `a74fe8680866942cef2ad82b946590a359e08d3b` | #189 | 83 |
| #196 | `claude/project-thread-xq531t` | `da0372d9faa7e0805d0a9147eb4dad05983b2f09` | #188 | 490 |

Below #186 stand #185 (`75500e35`), #184 (`a863a248`) and #190 (`3295c444`, the branch `research/generalized-logic`).

## 3. Changed files and theorems

`scripts/round_inventory.py` copies these three tables from the commits above:

- `CHANGED-FILES.csv`: 74 changes, 53 of them new files. The 21 changes to existing files are the same five files in each of
  #192, #193, #195 and #196 (the workflow, two lists in `scripts/`, `CLAUDE-HANDOVER.md`, the task register) and one sentence in
  `Research/Dependencies/README.md`. **No existing Lean file is among them.**
- `THEOREMS.csv`: the 613 new theorems, with file and axioms. None uses more than `propext`, `Classical.choice` and `Quot.sound`;
  55 use none. 404 of the 490 of #196 are verdicts on single propositions, written by a script and checked by Lean.
- `HISTORICAL-CLASSES.csv`: the 55 routes that have a class.

| New Lean file | PR | Imports | Theorems |
|---|---|---|---|
| `Research/M2/TracePerm.lean` | #192 | `TraceQuantified` | 11 |
| `Research/M3/CaseRuleForms.lean` | #192 | `CaseRule` | 7 |
| `Research/M3/Star20Audited.lean` | #193 | `Star20PrintedE` | 22 |
| `Research/M3/Star22.lean` | #195 | `Star20PrintedE`, `Star20Strength` | 63 |
| `Research/M3/Star22Premisses.lean` | #195 | `Star22` | 20 |
| `Research/M2/HistTrace.lean` | #196 | `TraceQuantified` | 32 |
| `Research/M2/HistConservative.lean` | #196 | `HistTrace` | 28 |
| `Research/M2/HistStage.lean` | #196 | `HistConservative`, `TermSpec` | 26 |
| `Research/M2/HistTable.lean` | #196 | `HistStage`, `Star11Full` | 404 |

## 4. Historical classification

The class is a judgement by the author of the proofs. Lean checks the proof, not the class. An asterisk marks
a route with references only in PM, so with no printed line to compare: a weaker finding.

| Class | ∗20, ∗21 (#193) | ∗22 (#195) |
|---|---|---|
| EXACT, 28 | ∗20·41* ·51 ·52; ∗21·41* | ∗22·1* ·2* ·3* ·31* ·33* ·34* ·35* ·351 ·36* ·37* ·38* ·39 ·4 ·41* ·42* ·44* ·441* ·45 ·46* ·47* ·481 ·5 ·51* ·52* |
| EXACT-ANALOGUE, 7 | ∗20·56* ·701 ·702; ∗21·56* ·701 | ∗22·391 ·392 |
| RECONSTRUCTED, 7 | ∗20·633* ·703; ∗21·633 ·702 ·703 ·704 ·705 | |
| PARTIAL, 13 | ∗20·4* ·55 ·57 ·58 ·59; ∗21·4* ·55* ·57* ·58* | ∗22·32* ·43* ·48* ·49* |

**Not audited:** the 102 routes that #186 calls "exact" (38 in ∗14, 34 in ∗20, 30 in ∗21). The older word is looser and must not
be read as EXACT.

**Pages.** Seven places have two readers, Claude and Codex: those of CC-125 in §1. For ∗20·703 the report names no line. Which copy Codex used
is not known, so two readers may be one copy. All else in this round was read by Claude only, on the Commons scan or in the transcription (Project Gutenberg 78050).

### The page for the restriction of ∗9·1

CC-129 cites p. 136. The evidence is on two pages, and a third speaks against it:

| Page | What is printed |
|---|---|
| 134 | the convention: the single letters p and q "will represent *elementary* propositions, and so will" φx, ψx and so on. **The restriction itself** |
| 136 | ∗9·1 and ∗9·11 are introduced as the first two propositions that effect the passage from elementary to first-order propositions. **What ∗9·1 is for** |
| 139 | line (3) of ∗9·21 uses ∗9·1 at a function with an apparent variable, and so does line (3) of ∗9·22. **The print does not keep to it** |

`Hist` follows pp. 134 and 136, as CC-129 asks. Which of the two PM would have given up is not decided here.

## 5. Dependency changes

**Tools.** No change to `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `verify.sh`, `Challenge*`, `Solution.lean` or the
ledger. No check was removed or relaxed; #192, #193, #195 and #196 add their directories to the existing checks, and #194 adds a workflow.

**In the mathematics.**

| | Before | Now |
|---|---|---|
| ∗9·21, ·22, ·3, ·31 | derived in `Trace` or `GTrace` | not derivable with ∗9·1 at elementary functions only. ∗9·21, ·22, ·3 return with ∗9·1 at (∃y).elementary; ∗9·31 with wider scope definitions |
| ∗10, ∗11, as derived from ∗9 | the need for generalized ∗9·1 not known | 94 of 101 need it or, for ∗10·52, wider scope definitions. Not so for the alternative method of ∗10, where ∗10·1, ·11, ·12 are primitive |
| ∗20·703, line (3) | `∗10·281` as printed, `∗10·28` used without saying so | emendation E5 |
| ∗22·33, ·34, ·35 and what cites them | | PM's route needs ∗12·1 at the products, sums and negations, which PM do not say. Closure of predicative functions under ∼ and ∧ is enough |
| ∗22·5, α ∩ α = α | | needs ∗12·1 at α exactly (with ∗13·101 for classes) |

**The graph** (#194, `Research/Dependencies/graph/`) has six layers that are not mixed: printed citations, uses in Lean proofs, uses
that PM do not cite in our reading, reconstruction assumptions, experimental extensions, and what the restricted calculus cannot prove.
Of 1,721 citations in demonstrations 942 are used in Lean under their number. 278 are not, though a result for the number exists. These are places
to look at, not errors.

## 6. Unresolved

| | Question | What would settle it |
|---|---|---|
| 1 | **∗14·111, p. 184**, last line: "x = c" after φ rests on one reader and one copy | the same page in a first-edition copy other than Michigan's |
| 2 | **The definitions of CC-126** | a decision by Jack and Codex; the hard points are `cc-126/AUDIT.md` §5 and rule 8, on which ∗22·33 to ·35 turn |
| 3 | **Is `GTrace` stronger than `XTrace`?** | any one of `Cases`, `Known`, `CaseLaw`, `Join` in `XTrace`, or a model without it |
| 4 | `Trace`: ∗1·2, ·4, ·5, ·6 at longer prefixes | `cc-137/OPEN-AND-FAILED.md`, 2 to 4 |
| 5 | The exact strength of `HistX`; the "repeated process" of p. 136 as a calculus; ∗9·11 generalized alone | `cc-135/OPEN-AND-FAILED.md` |
| 6 | **Unread:** Peressini 1997 and Mares 2007 (abstracts only), Church 1976, Landini 1998, and Landini 2000 on ∗9 | copies of them. Nothing here is attributed to them |
| 7 | Which premisses of ∗20 and ∗21 marked "not shown" are necessary | `cc-120/MINIMAL-DEPENDENCIES.csv` |
| 8 | ∗22·32: do its references suffice? ∗22·84, ·85: ∨ printed for ∪ | review; a second reader of p. 224 |
| 9 | ∗22·54 to ·95; the audit of the 102 older routes | work not begun |
| 10 | ∗9·6 to ·63 and ∗10·221 have no Lean theorem of their own | they are about types; in Lean they are typing conditions |

**Statements to correct.** The checkpoints are left as they are, so these corrections stand only here.

1. `handover/cc-090` and `cc-120` say that no machine-checked work on ramified types, ∗20 or ∗21 was found. There is: the public Lean
   projects willmcginnis/principia-mathematica-lean and l-pommeret/Principia-Mathematica. Their sources were read in part.
   Neither was built or verified by us, and nothing here is taken from them. The first also reports all of ∗22 and a like derivation of ∗9·31.
2. The header of `Research/M3/RamifiedTypes.lean` calls a number a "level", after Church. It is what he calls the order.
3. `cc-116/ROUTES.md` §4 calls a reading of ∗20·703 a reconstruction that was not needed (`cc-126/AUDIT.md` §3).

## 7. Joining the branches

No branch holds everything. In a trial join (nothing was saved) the only conflicts were in the five shared files named in §3, where each branch adds to the same
lists. **Keep every entry of all of them**: `RECORDS` in `check_cc012.py`, `DIRS` in `check_handover_names.py`, the list of
directories for the hashes in `comparator.yml`, and the ends of the two registers. Dropping one would silently narrow a check.
#193 and #195 are both built on #189, #192 and #196 both on #188.

The Lean files of all branches were put together in a scratch directory and compile: 175 modules. 3,219 recorded axiom reports were
computed again from the proof terms there, and all agree.

## 8. Reproduction

Lean 4.35.0, Python 3.10 or later. On this branch, everything together:

```sh
git fetch origin claude/historical-classes-cc091 claude/readings-cc125 claude/m2-cases-cc136 \
  claude/route-fidelity-cc126 claude/project-thread-7wx1sf claude/project-thread-xq531t
python3 Research/Dependencies/graph/assemble.py /tmp/graph-tree         # about 4 minutes; must not exist before
python3 Research/Dependencies/graph/build_graph.py --root /tmp/graph-tree --raw /tmp/graph-tree/raw.txt --check
python3 scripts/round_inventory.py --check
python3 -m unittest discover -s Tests
python3 scripts/check_ledger.py
```

On each of #192, #193, #195 and #196, after `git switch --detach` to its commit in §2:

```sh
lake build Solution Calculus Challenge
python3 scripts/check_cc012.py                        # about 4 minutes
python3 scripts/reducibility_dependencies.py --check
python3 scripts/ramified_regression.py
python3 scripts/check_handover_names.py
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
python3 scripts/semantic_regression.py --self-test
bash verify.sh                                        # needs bubblewrap
for d in handover/cc-*/; do [ -f "$d/SHA256SUMS" ] && (cd "$d" && sha256sum -c SHA256SUMS); done
python3 scripts/hist_table.py --check                                    # #196 only
lake env lean --run scripts/star911_uses.lean | diff - handover/cc-135/STAR-911-USES.csv     # #196 only
```

For this handover the first block was run. The second was not repeated: it is run by the workflows of each pull request, and
the state of those is on the pull request.

## 9. Order of review

1. The definitions of CC-126 (#193, `CLASSIFICATION.md`), since every class rests on them. Then ∗22·32, ∗20·703 and ∗20·51.
2. `HISTORICAL-READING.md` in #196 against pp. 134, 136, 139 and 140; then the definition of `HTrace` and the proof of `hist_low`.
3. `hist_iff` and `stage_iff`, then a few rows of the table.
4. `cases_of_join` and `swap_quant` in #192.
5. In #194, the table `CALCULI` and the two kinds of theorem at which the graph stops (its README, §2).
