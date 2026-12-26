# Review handover, third part: draft pull requests #201 to #204

26 December 2026 · Claude (AI-assisted) · provisional, for review by Jack and Codex.
**Nothing here has been independently verified.** Read `handover/cc-145/CC-145-HANDOVER.md` first, then `handover/cc-145-2/UPDATE.md`; neither is edited.
This file says what has changed since. #184 to #200 stand at the commits given there. Everything is a draft, nothing was merged,
and no existing Lean file was changed.

## 1. What is new

| PR | Head | Built on | Result | New theorems |
|---|---|---|---|---|
| #201 | `e1eb9dbf213c855eb74cf9f994c8a47ba8ea55a7` | #198 | the 72 routes of ∗22 audited under the approved standard | 7 |
| #202 | `798a3e95b4d92c30f830ce37fe2e4b626686b7eb` | #200 | the standard of CC-126, version 2.1, and the 127 routes of ∗14, ∗20 and ∗21 audited under it | 36 |
| #203 | `1b249399c0e97e869f4813cf8c73e15bf3acd91c` | #197 | ∗9·1 for elementary functions only, second round: exact strength of `HistX`; ∗9·11 generalized alone; ∗9 repeated | 232 |
| #204 | graph `4e64a11ad6218386e4b126b6491fcfa0e23c8148`; this file is a commit after it | #199 | the graph with #201, #202 and #203 | none |

Branches: `claude/star22-audit-cc142`, `claude/route-standard-v2`, `claude/histx-strength-cc135`, `claude/graph-round3-cc126`. The three tables beside this file give
every changed file, the 275 new theorems with their axioms, and all 199 classes. No theorem uses more than `propext`, `Classical.choice` and `Quot.sound`.

Start: `handover/fidelity-standard/STANDARD.md` and `AUDIT.md` (#202), `handover/cc-142-audit/AUDIT.md` (#201), `handover/cc-135-2/SECOND-ROUND.md` (#203).

## 2. Decided on 26 December, by Jack, relaying Codex

**CC-126 is APPROVED-WITH-AMENDMENTS.** The six classes, T1, T2, T4 and the precedence stand. T3, an uncited quantifier step, keeps a route EXACT only on five
conditions and from a versioned list (T3-1.0, ten rules). An exchange of quantifiers is substantive unless a directed analogy forces it; the six that are so excused are
recorded one by one. Local and inherited class are separate. A citation that a definition makes empty is discharged, not used.

**T4.1.** After ∗22·52 an omitted ∗20·43, with the ∗10 steps that PM allow, may turn, join or carry an equation between classes, where the derivation is given. It is no
general waiver. ∗22·632, ·633, ·64, ·65, ·811, ·87 and ·92 keep EXACT, provisionally; ∗22·85 keeps RECONSTRUCTED.

What is approved is the standard. **Each class is still provisional.** Codex reviewed #193; #200 to #204 have not been reviewed, and neither has the wording of version 2.1.

## 3. What this replaces in the second part

| There | Now |
|---|---|
| §3: 199 classes under the proposed definitions | the same 199, audited again one by one under the approved ones. **No local class changed**; the list by number in that §3 still holds. The word says more now. Earlier tables keep their meaning |
| §4: may a small step of ∗10 or ∗11 be left uncited in an EXACT route? | decided (§2). One point of it is open: §5, 1 |
| §4: does the notice after ∗22·52 cover putting one class for an equal one? | decided: T4.1 |
| §4: "44 of the 102 become PARTIAL; 35 would be EXACT" without T3 | the figures should be 47 and 34 (`fidelity-standard/AUDIT.md` §2) |
| §5, 1: the class of ∗20·13 and ∗20·14 does not lower what cites them | so for the local class. The inherited class now shows it (§4) |
| 1,012 of 1,721 citations used under their number, 244 not | 1,001 used, 211 not, and 69 discharged by definition, which are no longer counted as uses |
| 180 modules, 3,433 axiom reports | 186 modules, 3,708 reports, all agree |

And in the first part, §6, 5: the strength of `HistX`, the repeated process of p. 136, and ∗9·11 generalized alone are settled in #203, as far as §5, 3 below says.

## 4. Local and inherited classes

| Local class | Routes | inherit EXACT | EXACT-ANALOGUE | RECONSTRUCTED | PARTIAL | nothing with a class |
|---|---|---|---|---|---|---|
| EXACT | 136, of them 84 on references alone | 38 | | 2 | **65** | 31 |
| EXACT-ANALOGUE | 18 | 5 | 2 | | 11 | |
| RECONSTRUCTED | 16 | 4 | 1 | 6 | | 5 |
| PARTIAL | 29 | 9 | | | 16 | 4 |

This follows the printed citations. With the references that PM say they leave out, 87 of the 136 inherit PARTIAL and not 65. Only ∗22 differs.

- **"EXACT" alone should not be quoted** for these 65 (or 87) routes without "inherits PARTIAL".
- Most of it comes from two places: ∗20·13 and ∗20·14 use ∗11·55 and do not cite it, and ∗20·15 cites them. In ∗21 their analogues do the same, in ∗14 it is ∗14·202, which needs
  ∗13·16. These are omissions in the print, in our reading. No work in Lean can remove them.
- "Nothing with a class" is not a good mark: ∗1 to ∗13 have no classes. 23 routes of ∗14, ∗20 and ∗21 are not audited either; where one of them stands behind a route, it is
  named in `inherits` and counts for nothing.
- The graph computed these classes again from its own index of the print. It differs at four numbers, explained in the README of the graph, §1. One is a
  point for the audit: ∗21·633 refers to ∗20·633, which is RECONSTRUCTED, and its table says "none".

## 5. Open, for Jack and Codex

1. **Does a bare reference count as an "adjacent printed expression"** (T3, condition 1), where PM print no lines? We have read it so. If not, 27 routes of ∗14, ∗20 and ∗21
   become PARTIAL, 20 of them EXACT now (`fidelity-standard/AUDIT.md` §5). For ∗22 this has not been counted.
2. **Which inherited figure is to be quoted**, 65 or 87 (§4)?
3. **Does the restricted calculus of #196 count as the historical one?** Pages 134 and 136 speak for it, line (3) of ∗9·21, p. 139, against. #203 adds that 96 of the 130 propositions of ∗9 to ∗11 are
   not in `HistX`, and that generalizing ∗9·11 alone brings back none. With ∗9 repeated they come back by stages, and no stage is the last. How the stages are counted is
   our reading, not the text's statement.
4. ∗14·111, p. 184: "x = c" in the last line needs a first-edition copy other than Michigan's.
5. A second reader for p. 224 (∗22·84, ·85, ∨ printed for ∪), ∗14·16 and ∗20·63.
6. `XTrace` against `GTrace`: undecided. `Trace` beyond the prefixes ∀…∀∃…∃. The exact strength of `Hist911` and of each stage of `Rep`.
7. The 23 older "partial" routes: ∗14·111 ·123 ·124 ·131 ·14 ·144 ·203 ·3 ·32, ∗20·19 ·191 ·25 ·53 ·54 ·6 ·71 ·81, ∗21·19 ·191 ·53 ·54 ·6 ·71. They have no class of CC-126.
8. Literature still unread: first part, §6, 6. Premisses marked "not shown": the same, 7.

## 6. Joining and reproducing

The rule of the first part, §7, holds for the new branches too: **keep every entry of every branch** in the shared lists. A join of the new branches was not tried.
The graph and the handover, on this branch, with the branches of the first two parts fetched:

```sh
git fetch origin claude/star22-audit-cc142 claude/route-standard-v2 claude/histx-strength-cc135
python3 Research/Dependencies/graph/assemble.py /tmp/graph-tree         # about 5 minutes; must not exist before
python3 Research/Dependencies/graph/build_graph.py --root /tmp/graph-tree --raw /tmp/graph-tree/raw.txt --check
python3 scripts/round_inventory.py --check
python3 -m unittest discover -s Tests
```

On #202 `python3 scripts/check_fidelity_tables.py` checks the classes, and on #203 `python3 scripts/hist_table_2.py --check` the table of calculi. For this file the block above was run;
these two were left to their own pull requests.
