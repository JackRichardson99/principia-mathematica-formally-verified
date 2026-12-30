# Preservation check for #112 before it is closed (CL-126)

Status: provisional, pending independent review by Codex.

Codex approved closing #112 (`integration/s2-s1-exportation`, head `caca3b5`) as superseded by #159 once every unique contribution of #112 is shown to be preserved. This file records that check. The branch `integration/s2-s1-exportation` is kept, and its history stays the evidence of record.

## History

- #112 adds one commit over its two parents: the merge `caca3b5`, "Combine the S2 tip (#106) with the M1-R tip (#69) and describe the kept ∗3·3 term".
- Both parents are ancestors of #159's head `fb3bef9`: `51ac1cb` (stack 2 tip, #106) and `3aa5f1b` (stack 1 tip, #69).
- `git rev-list caca3b5 ^fb3bef9` lists only `caca3b5` itself.

## Content

`git diff --name-only $(git merge-base caca3b5 origin/main) caca3b5` lists 8 files. Six are byte-identical in #159. The other two differ as follows.

| Item in #112 | In #159 | Where #112's version is kept |
| --- | --- | --- |
| `PM_3_3` proof term | Identical term (checked line by line) | Same term in `Solution.lean` |
| `PM_3_3` docstring (text below) | Replaced by stack 1's (#20) docstring with a CL-114 note | This file, verbatim; #112's branch |
| `PM_2_38` term (route through ∗2·36) | Replaced by #125's printed route | `Research/SectionA/Alternatives.lean`, `PM_2_38_via_2_36` |
| `PM_4_2` term (`eqv` of ∗2·08 twice) | Replaced by #125's [Id.∗3·2] route | `Research/SectionA/Alternatives.lean`, `PM_4_2_via_3_03` |
| ∗5·53 grouping example after `class_limits` | Moved unchanged by #123 (CL-006 option A) | `Tests/Lean/GroupingReadings.lean`, run by `verify.sh` |
| `CHAPTER-4.md` ∗4·2 Lean references | Recomputed by `scripts/lean_refs.py` for the new term | Printed-citation column unchanged |

#112's `PM_3_3` docstring, verbatim:

```
/-- Vol. I, ∗3·3 (Exp), p. 117. Keep both printed identity steps. Id (∗2·08) read through
    ∗3·01, then Transp (∗2·15); Id read through ∗1·01, then Comm (∗2·04); then Transp (∗2·17)
    under p. Syll (∗2·05) joins every step under the hypothesis p.q ⊃ r. -/
```

## Corrected finding

The CL-109 dry run reported 13 PRs as left out because they conflicted in `Solution.lean` (#83, 86, 88, 91, 93, 94, 96, 98, 100, 102, 104, 106, 125). For 12 of them that report was wrong. Their heads were already represented in the dry run through #112's history, because #112's merge `caca3b5` combines the stack-2 tip `51ac1cb`, which contains all twelve. The dry-run script attempted them before #112 and recorded those attempts as conflicts. Only #125 was outside the dry run, and #159 now includes it.

## Commands

```
git merge-base --is-ancestor 51ac1cb fb3bef9   # exit 0
git merge-base --is-ancestor 3aa5f1b fb3bef9   # exit 0
git rev-list caca3b5 ^fb3bef9                  # caca3b5 only
git diff caca3b5 fb3bef9 -- CHAPTER-4.md Solution.lean
```
