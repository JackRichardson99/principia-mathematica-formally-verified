# Review handover, second part: draft pull requests #197 to #200

26 December 2026 · Claude (AI-assisted) · provisional, for review by Jack and Codex.
**Nothing here has been independently verified.** Read `handover/cc-145/CC-145-HANDOVER.md` first; it is not edited. This
file says what has changed since. #184 to #196 stand at the commits given there. Everything is a draft, nothing was merged, and
no existing Lean file was changed.

## 1. What is new

| PR | Head | Built on | Result | New theorems |
|---|---|---|---|---|
| #197 | `0bbd9a595cff8cbcc830683e25d4d1621246bbe6` | #196 | `Trace` proves every valid formula with the prefix ∀…∀∃…∃. A formula that separates `XTrace` from `GTrace` must have a ∀ after an ∃ in every order | 10 |
| #198 | `7678bde8c97e9cd4073fac6930cef4fd688227b9` | #195 | ∗22·54 to ·95 and ∗22·71. **All of ∗22 is now proved**, 72 propositions | 102 |
| #199 | graph `19e32d3e3b9d2b46dfac028ae3ada6e13b6c15b5`; this file is the commit after it | #194 | the graph with #197, #198 and #200 | none |
| #200 | `86469d50fbc70d8a8f6d922d61746a3a6a29baf8` | #193 | the 102 routes that #186 calls "exact", audited | 102 |

Branches: `claude/m2-prefix-complete`, `claude/star22-rest-cc142`, `claude/graph-round2-cc143` and `claude/route-fidelity-pr186`. The three tables beside this
file, in the form of `cc-145`, give every changed file, the 214 new theorems with their axioms, and the 144 new classes. No theorem uses more than
`propext`, `Classical.choice` and `Quot.sound`.

## 2. What this replaces in the first part

| There | Now |
|---|---|
| §1, CC-142: ∗22·54 to ·95 not begun | done, for review (#198) |
| §4: the 102 older routes not audited | audited: 74 EXACT, 9 EXACT-ANALOGUE, 7 RECONSTRUCTED, 12 PARTIAL (#200). **So 28 of the 102 are not exact in the sense of CC-126** |
| §6, 3: `XTrace` against `GTrace` | still undecided, and narrower (#197) |
| §6, 4: `Trace` at longer prefixes | settled for ∀…∀∃…∃; open beyond |
| §6, 8: ∗22·84, ·85 | proved with ∪ for the printed ∨; a second reader of p. 224 is still wanted |
| §5: 942 of 1,721 citations used under their number, 278 not | 1,012 used, 244 not. Much of the change is routes proved again as printed |
| §7: 175 modules, 3,219 axiom reports | 180 modules, 3,433 reports, all agree |

## 3. All classes together

199 routes. An asterisk: references only in PM, no printed line to compare. The list of the EXACT routes is in the two tables `HISTORICAL-CLASSES.csv`.

| Class | ∗14 | ∗20 | ∗21 | ∗22 | All |
|---|---|---|---|---|---|
| EXACT | 29 | 31 | 18 | 58 | 136, of them 84 on references alone |
| EXACT-ANALOGUE | ·33 ·331 ·332 | ·56* ·701 ·702 | ·21* ·22* ·3* ·56* ·61 ·64 ·7 ·701 | ·391 ·392 ·621 ·69 | 18 |
| RECONSTRUCTED | ·112 ·16 | ·62 ·63 ·633* ·703 | ·111* ·62 ·63 ·633 ·702 ·703 ·704 ·705 | ·84* ·85* | 16 |
| PARTIAL | ·142 ·145 ·202 ·241 | ·13 ·14 ·4* ·55 ·57 ·58 ·59 ·631 ·632 | ·13* ·14 ·4* ·55* ·57* ·58* ·631 ·632 | ·32* ·43* ·48* ·49* ·54* ·55* ·6 ·94 | 29 |

Not audited: 23 routes that the older tables call "partial" or "in part" (nine in ∗14, eight in ∗20, six in ∗21).

## 4. The decision that matters most

**May PM leave a small step of ∗10 or ∗11 under a quantifier uncited, in a route that is called EXACT?** (T3 in
`handover/cc-126/CLASSIFICATION.md`.) The proposed definitions say yes.

- If not, 44 of the 102 routes of #200 become PARTIAL; 35 would be EXACT. `class_without_T3` in the table of #200 has both answers.
- In ∗22 it touches ∗22·39, ·391, ·392 (#195) and ·58, ·62, ·621 (#198); in #193 ∗20·51 and the ∗20·701 group. These were not counted line by line.
- A related question: does the notice after ∗22·52, which names ∗20·43, cover putting one class for an equal one? Seven EXACT routes
  of #198 turn on it: ∗22·632, ·633, ·64, ·65, ·811, ·87, ·92.

## 5. Other points for review

1. ∗20·13 and ∗20·14 use ∗11·55 and do not cite it. ∗20·15 cites them, and most of ∗20 rests on ∗20·15. Their class does not lower that of what cites them.
2. ∗22·54 and ·55 need ∗12·1 for a change of scope that PM do not mention; so do ∗22·6 and ·94.
3. New misprints: ∗14·16 (last citation), ∗20·63 (≡ on the strength of an implication). With E1 to E6 the list is E1 to E9.
4. The page readings of #198 and #200 are by Claude alone, on one copy.
5. The statements of ∗23 have not been compared with its pages, though the same theorems serve it.

## 6. Joining and reproducing

The rule of the first part, §7, holds for the new branches too. In a trial join (nothing was saved) the conflicts were again only in the five shared files.
**Keep every entry of every branch.** The graph and the handover, on this branch:

```sh
git fetch origin claude/m2-prefix-complete claude/star22-rest-cc142 86469d50fbc70d8a8f6d922d61746a3a6a29baf8
python3 Research/Dependencies/graph/assemble.py /tmp/graph-tree         # about 4 minutes; must not exist before
python3 Research/Dependencies/graph/build_graph.py --root /tmp/graph-tree --raw /tmp/graph-tree/raw.txt --check
python3 scripts/round_inventory.py --check
python3 -m unittest discover -s Tests
```

together with the branches fetched in the first part, §8. For #197, #198 and #200 the commands are the second block there. For this file the block above was
run, and the second was left to the workflows of each pull request.
