# Review package, second part: draft pull requests #216 to #219

27 December 2026 · Claude (AI-assisted) · provisional, for review by Jack and Codex.
**Nothing here has been independently verified.** Read `handover/cc-170/CC-170-HANDOVER.md` first. It is not edited; this file says what has changed since, and §5 is the full list of open
points as they now stand. #207 to #215 are where that file has them, with #215 at `c45241aae1906a91ab2573d9f95808d76862bb23`. Everything is a draft and nothing was merged.

## 1. What is new

| PR | Head | Built on | Result | New theorems |
|---|---|---|---|---|
| #216 | `b9bb758ad915089ed637a001f8998570425a8bf4` | #213 `bdb10a11` | the last 21 routes of ∗14, ∗20 and ∗21 audited | 61 |
| #217 | `5f7c0d7fd99e0e4de2b454d637bec4073458fe12` | #212 `97022f7f` | no least calculus for ∗9·21, ·22, ·3, ·31; the count of p. 135 as a calculus | 79 |
| #218 | `82052fb269d724a470529acdd0958349de5ba3de` | #211 `a9a6f42d` | ∗24: all 70 propositions, as printed | 237 |
| #219 | graph `a276db9c4368be762678f9daf9acf24bc07f68b2`; this file is a commit after it | #215 | the graph through ∗24 | none |

Branches: `claude/audit-remaining-21`, `claude/practice-least-cc152`, `claude/project-thread-c0p7ly`, `claude/graph-last-21-routes`.
Start: `fidelity-standard/AUDIT.md` §9 (#216), `cc-152-2/LEAST-AND-LETTERS.md` (#217), `star24/ROUTES.md` (#218).

- **Files.** 67 changes, 22 of them new files. No existing Lean file under `Research/` is changed. #217 adds rows to the list of uses of ∗9·11 in `scripts/star911_uses.lean`. No check was removed or relaxed.
- **Theorems.** 377 new. None uses more than `propext`, `Classical.choice` and `Quot.sound`; 29 use none.
- `EVIDENCE.csv` goes on from the first register, V37 to V49. `HISTORICAL-CLASSES.csv` has the 150 classes of ∗14, ∗20 and ∗21 and the 70 of ∗24. It replaces the first table for ∗14, ∗20 and ∗21. For ∗23 see `cc-170`, for ∗22 `cc-145-3`.

## 2. Classes

| Local class | ∗14, ∗20, ∗21 | ∗22 | ∗23 | ∗24 | All |
|---|---|---|---|---|---|
| EXACT | 89 | 58 | – | 46 | **193** |
| EXACT-ANALOGUE | 16 | 4 | 61 | 1 | **82** |
| RECONSTRUCTED | 16 | 2 | 3 | – | **21** |
| PARTIAL | 28 | 8 | 8 | 23 | **67** |
| UNRESOLVED | 1 | – | – | – | **1** |
| All | 150 | 72 | 72 | 70 | **364** |

- **From ∗14 on no number is unaudited.** ∗1 to ∗13 have no classes, and nearly every route goes back to them. Nothing here clears them.
- **Of the 193 EXACT, 114 inherit PARTIAL** through the printed citations, and 137 with the references that PM say they leave out. 84 were compared on printed lines, and 50 of these inherit it; 109 rest on references alone, and 64 of these do.
- 23 of the 114 cite a PARTIAL route themselves, 91 inherit only through others. ∗20·13 and ∗20·14 together stand alone behind 69; neither alone would free any.
- No class given before was changed. The totals moved because routes were added.
- The audit of ∗24 worked out what its routes inherit by itself. The graph, from the transcription, gives the same at all 70. Both were done by Claude.

## 3. ∗9

- **There is no least calculus** that gives ∗9·21, ∗9·22, ∗9·3 and ∗9·31, among those that are `HistX` with ∗9·1 at some class of functions of their variable. Two smaller than `Prac`, `LeftC` and `RightC`, each give all four, and nothing contained in both gives the first three.
- That is about what suffices. The printed line (5) of ∗9·3 needs more than `LeftC`.
- **P. 135 as a calculus.** In `Own`, k applications of ∗9 are enough for p ⊃ p with k apparent variables, and k−1 are not. That `Own` is what p. 135 means is a reading.
- `Hist` stays the elementary-restriction reconstruction and `Prac` a reconstruction of the demonstrated practice. No theorem says which calculus is historical.

## 4. Corrections

| | Said before | Correct | Where corrected |
|---|---|---|---|
| 1 | #212, §4, and V16 of the first register: `Prac` is the weakest uniform extension found | `LeftC` and `RightC` are weaker. That `Prac` was not proved least was said | #217 |
| 2 | the graph up to #214: the references of PM's second proof of ∗14·131 (p. 187) counted with the first | they are kept apart. ∗14·131 had no class then, so no figure was wrong | #219 |
| 3 | first part: 273 routes, 21 numbers unaudited, 66 and 88 inheriting PARTIAL | 364, none from ∗14 on, 114 and 137 | here |
| 4 | first part, §3: "None of the 21 stands behind an EXACT route" | true then. ∗20·19 now stands behind two and ∗21·19 behind one, since routes that cite them were classed | here |
| 5 | first part: 36 steps of the kind of ∗11·55 without the reference | 37, with ∗20·19. The numbers of the rows from Q010 on have moved up by one | #216 |

**New emendations** of the print, each on one reading of one copy: E10 (∗14·203, p. 190), E11 (∗14·144, p. 187), E12 (∗20·81, p. 209), in `fidelity-standard/EMENDATIONS.csv` of #216. ∗24 needed none.

## 5. Open, all parts together

**For a decision by Jack and Codex**

1. **Which inherited figure is to be quoted**, 114 or 137?
2. **Do the notices of p. 221 reach ∗24?** PM say there that references to ∗22·33·34·35 and ∗20·43 will in future often be left out, and name no end. We took it that they do. If they end with ∗22, 17 more routes of ∗24 are PARTIAL (29 EXACT, 40 PARTIAL).
3. **Is an uncited commutative or associative law of ∗22** (∗22·51 ·52 ·57 ·7) **tacit in ∗24?** We took it that it is not, since PM announce no such omission. If it is, 18 routes become EXACT (64 EXACT, 5 PARTIAL).
4. **∗14·3 is UNRESOLVED.** With f a truth-function every line is followed, and the class would be RECONSTRUCTED. No route cites it.
5. **∗20·53 ·54 and ∗21·53 ·54** are EXACT with α read as ẑ(φ!z), as PM read it at ∗20·61. With any class for α, ∗20·53 and ∗21·53 are PARTIAL.
6. **May a definition of PM (∗10·01) be a proved equivalence in Lean?** On this turn ∗20·6 and now ∗21·6.
7. **Which calculus is the best reading of the practice** in ∗9: `Prac`, `LeftC` or `RightC`, `Own`? And is the choice of functions in `Own` right for "the same proof" on p. 135?
8. ∗23·84 and ∗23·85: RECONSTRUCTED or EXACT-ANALOGUE? And may five routes of ∗23 (·351 ·45 ·551 ·59 ·73) use propositions of ∗10 with no printed counterpart in ∗11?
9. Does the notice of p. 212, on carrying propositions over to relations, belong under T4?
10. #208: its wording, and whether it is to go into the branch of #184.

**For a second reader or another copy**

11. ∗14·111, p. 184: a copy other than Michigan's. ∗23·81, p. 228. ∗22·84 ·85, p. 224. ∗14·16, p. 188. ∗20·63, p. 207. ∗9·3 line (5), p. 140. P. 135. E10 to E12. ∗24, pp. 231 to 240.
12. Pages read by nobody here but in the transcription: 189, 204, 208, 215, 216 for #216; 229 and 230; 141 to 167 for the uses of ∗9·1. 119 of the 205 rows of the omission registers.

**Mathematical**

13. `GTrace` in `XTrace`, `XTrace` in `Trace`, `Prac` in `Trace`: all three as before.
14. Is there a *minimal* calculus with the four propositions of ∗9? Only a least one is excluded. The strength of `Prac` in its gap, and of each `Own n`.
15. What the 47 propositions of ∗24, and the 52 of ∗23, need without comprehension. The premisses marked "not shown" in `cc-120/MINIMAL-DEPENDENCIES.csv`.

**Sources and coverage**

16. ∗1 to ∗13 have no classes under the approved standard. ∗24 cites ∗13·15 and ∗13·191 there.
17. The unread literature, as in the first part, §6, 13.

**Failed approaches** of this round: `cc-152-2/LEAST-AND-LETTERS.md` §4 and `star24/ROUTES.md` §6. Countermodels: `none_least`, `star24_not_free`.

## 6. Verification

On the branch of this file. This block was run here:

```sh
git fetch origin '+refs/heads/claude/*:refs/remotes/origin/claude/*'
python3 Research/Dependencies/graph/assemble.py /tmp/graph-tree         # about 6 minutes; must not exist before
python3 Research/Dependencies/graph/build_graph.py --root /tmp/graph-tree --raw /tmp/graph-tree/raw.txt --check
python3 scripts/round_inventory.py --check
python3 -m unittest discover -s Tests
```

205 modules compile together; 4,571 recorded axiom reports are computed again and all agree. For each pull request by itself use the second block of the first part, §8, with `check_fidelity_tables.py` and `check_omission_tables.py` on #216.

**Joining.** In a trial join of #217, #216, #218 and #209 (nothing was kept) the conflicts were in the same five shared lists. **Keep every entry of every branch.**

**Order of review.** The definitions `LeftC`, `RightC`, `TF`, `Fn`, `Own` (#217) and `Kls`, `RdC`, `Cal` (#218). Then `none_least`, `own_exact`, `star24_not_free`. Then questions 2 and 3 of §5, since 35 classes of ∗24 turn on them, and `AUDIT.md` §9 of #216.
