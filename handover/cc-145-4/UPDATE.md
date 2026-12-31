# Review handover, fourth part: draft pull requests #205 and #206

26 December 2026 · Claude (AI-assisted) · provisional, for review by Jack and Codex.
**Nothing here has been independently verified.** Read the parts in order: `handover/cc-145/CC-145-HANDOVER.md`, `cc-145-2/UPDATE.md`, `cc-145-3/UPDATE.md`. None is
edited. This file says what has changed since. #184 to #204 stand at the commits given there. #204 has as its last commit `1f8a2b94ac724220d567d35c687ef6ac74466aff`.
Everything is a draft, nothing was merged, and no existing Lean file was changed.

## 1. What is new

| PR | Head | Built on | Result | New theorems |
|---|---|---|---|---|
| #205 | graph `61191f01ba4ec88942cdf3877099a3a9d3261cdb`; this file is a commit after it | #204 | ranked impact of the 29 PARTIAL routes; the graph with #206 | none |
| #206 | `99a9534704ccb6ef4423f97b80d3e35f2b6326e6` | #202 | standard 2.2 with T3.1; ∗20·13 and ∗20·14 reconstructed line by line | 11 |

Branches: `claude/partial-impact-cc143`, `claude/star20-13-14-v22`. Start: `Research/Dependencies/graph/IMPACT.md` (#205) and `handover/fidelity-standard/STAR20-13-14.md` (#206).
The tables beside this file give the changed files, the new theorems with their axioms, and the 127 classes of ∗14, ∗20 and ∗21 as #206 has them. Those of ∗22 are in `cc-145-3`.

## 2. Decided on 26 December, by Jack, relaying Codex

The wording and structure of version 2.1 are approved, with its treatment of T4.1, forced exchanges, discharged citations, local and inherited class and basis. **T3.1**, now in
version 2.2: where PM print references and no lines, the propositions cited and the target are the printed endpoints; an analogy that PM direct to or establish may supply them, where the
substitution is justified and recorded. This settles §5, 1 of the third part: the 20 EXACT and 7 EXACT-ANALOGUE routes keep their classes, provisionally. **Individual classes
remain provisional pending independent review.** The wording of 2.2, beyond Jack's own words quoted in it, has not been reviewed.

## 3. Results

1. **∗20·13 and ∗20·14 stay PARTIAL.** Every printed line is a theorem. Two references are wanting between the lines and not one: ∗11·55 and ∗13·16. The same holds of ∗21·13 and ∗21·14.
   Before, only ∗11·55 was named, and at ∗21·13 also ∗10·321, which T3.1 now covers. No local or inherited class changes.
2. **Impact, by the printed citations.** 65 of the 136 EXACT routes inherit PARTIAL. ∗20·14 is behind 56 and ∗20·13 behind 44. To repair one of the two frees no EXACT route; both free 36; with
   ∗14·202, 44; with ∗21·13 and ∗21·14 too, 55. With the references that PM say they leave out, 87 inherit it, and these figures are 58, 66 and 77.
3. **By omission.** ∗13·16 is wanting behind 64 of the 65, ∗11·55 behind 56. If the uncited ∗13·16 alone were allowed, 8 routes would be free; if ∗11·55 alone, none; if both, 55. That is
   a calculation. #206 recommends no such rule, and nothing here assumes one.
4. **On lines and on references.** Of the 52 EXACT routes that were compared on printed lines 24 inherit PARTIAL, of the 84 on references alone 41.
5. **Unaudited is not cleared.** 23 numbers from ∗14 on have no class. Two of them, ∗14·111 and ∗20·6, stand behind an EXACT route, one each. 70 EXACT routes have nothing PARTIAL and nothing
   unaudited from ∗14 on behind them (48 with the omitted references). ∗1 to ∗13 have no classes, so that is no verdict on what lies behind.
6. 187 modules compile together; 3,719 axiom reports recomputed, all agree.

## 4. Open

1. Is an uncited turning of an equation (∗13·16) before ∗13·195 or ∗13·191 to be tacit? The case on both sides is in `STAR20-13-14.md` §4 and §6. As the standard stands, it is not.
2. An audit of ∗14·111 and ∗20·6, the two unaudited numbers behind EXACT routes. ∗14·111 also needs the second facsimile.
3. ∗21·633 refers to ∗20·633, which is RECONSTRUCTED; its table says that it inherits "none".
4. Points 2 to 8 of `cc-145-3/UPDATE.md` §5 stand as they are.

## 5. Reproducing

With the branches of the earlier parts fetched:

```sh
git fetch origin claude/star20-13-14-v22 claude/graph-round3-cc126
python3 Research/Dependencies/graph/assemble.py /tmp/graph-tree         # about 5 minutes; must not exist before
python3 Research/Dependencies/graph/build_graph.py --root /tmp/graph-tree --raw /tmp/graph-tree/raw.txt --check
python3 scripts/round_inventory.py --check
python3 -m unittest discover -s Tests
```

This block was run. `python3 scripts/check_fidelity_tables.py` on #206 was left to that pull request. **Keep every entry of every branch** when joining, as in the first part, §7.
