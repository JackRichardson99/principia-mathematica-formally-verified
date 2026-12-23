# Dry-run CI evidence (CL-109)

Branch `integration/cl-109-dry-run` (disposable; must not be merged).

| Head | Workflow run | Result |
|---|---|---|
| `0063412` | 51215906264 | failure: the workflow file was refused and no job ran (textual merges corrupted it) |
| `17821c4` | 51216460044 | failure at "Check the permanent semantic regression guards (CL-088)": soundness theorems without non-vacuity entries (`ASeq.sound`, `M6.N1`–`N4.sound`) |
| `b0a8716` | — | superseded before its run, by the `#145` registry entry |
| `8fd211c` | 51217658974 | **success**: all 57 steps |

The successful combination is:
- main `18a14c9`;
- the research chain through #156 (`49fb37b`);
- 55 off-chain pull requests (39 merged clean, 16 with the workflow rebuilt);
- #132 reverted;
- a dry-run-only registry entry for `Recover137.soundS`.

It leaves out:
- the 13 Section A review pull requests that conflict in `Solution.lean`
  (#83, #86, #88, #91, #93, #94, #96, #98, #100, #102, #104, #106, #125);
- #119;
- #43.

The registry fix for #154–#156 is `40e9635` on #154. It is merged into #155
(`0432a44`) and #156 (`49fb37b`). CI passes on all three heads.
