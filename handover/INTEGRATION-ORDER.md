# Proposed integration order · for Jack's decision

Nothing has been merged. Each step should land only after CI passes on the combined branch.

1. #82 (calculus digest), then #109 (specification) so the two are reviewed together.
2. #81 → #84 (definition and coverage checks).
3. #110 (∗3·1/∗3·11 forms), #113 (carried-over controls), #114 (negative-test checker). Their workflow steps conflict only at the end of comparator.yml; keep all steps.
4. S2: #83 → #106.
5. S1: #14 → #69, then the role classification from #111 and the ∗3·3 docstring from #112. Then #123, which resolves the ∗2·33 fixture conflict as Codex recommended; #111 alone stays red.
6. #43 after the maintainer approves its CI; reconcile with #88.
7. #16, refreshed.
8. S3 (M2, #15 → #107), then #116 to #121 on top, #122 after #118, and #124 after #122 (workflow steps again at the end of the file).
9. #115 (dependency tooling) at any point; it changes no module.
10. `verification/section-a-controls`: superseded by #113; do not merge as is. #10: carry over or decline its four CHAPTER-3-PILOT.md lines, then close.
