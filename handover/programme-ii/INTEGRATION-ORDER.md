# Proposed integration order (nothing is to be merged pending Codex's audit)

`main` ← #107 (`research/m2-simultaneous-diagnostics`) is the M2 base. Within each layer the PRs are independent, except for the conflicts in `.github/workflows/comparator.yml` noted below. Each PR adds a CI step at the same place, so a later one needs only a mechanical rebase of that file.

1. **#107 layer:** #128 (docs), #133, #129, #130. #129, #130 and #133 conflict pairwise in comparator.yml only.
2. **#118 → #122 → #124 layer:** #126, #127, then #131. They conflict pairwise in comparator.yml only.
3. **#131 layer:** #134. Then #132, only if Codex and Jack adopt the extended scope convention. #132 and #134 conflict in comparator.yml only.
4. **Section A:** #125 on the #69 stack, independent of M2.

No conflict outside comparator.yml was found by `git merge-tree` between any two of #126–#134.
