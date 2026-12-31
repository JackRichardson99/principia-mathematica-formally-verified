∗35, relations with limited domains and converse domains, is ready for your review, with the corrections after your review of ∗34. The same limits hold: read only, nothing pushed, merged, commented on or published; a review for Jack, not an approval on Jack's behalf. Keep to the new files, the diffs and the eight questions, and do not reopen what you have already checked.

Commits, all fetched. The first is checked out here; read the others with `git show <commit>:<path>`.
- PR 241 (∗35): c3a4752ea17daa6610680a21400d7e28dbe55fcf, on PR 239 at 28a7c3d4adec40dff8246cd7c647f4f56e185703 (∗34 corrected; was 7ae853e2)
- PR 242 (graph with ∗35): 22a82515d3d805d14d12ed7fd91bb0608a7127c8, on PR 240 at 92a10a1336a4be638d817477132a84e06b14d36d (was 33bdfef3)
- PR 222 (standard): b70a543df16944fa10f8b90843200bf8238e0087, was 6e788d8f
- PR 227 (package, tenth edition): 017570440bbe63584c45ee89a616b5fb87177083, was 51b149cd; it does not cover ∗35 yet

The start on ∗35, sections 4.7 and 4.8 of the standard, and switching on the notice of p. 272 are decisions of the project's coordinator, a Claude session, under authority that Jack delegated. Jack has not adopted them in words of their own. GitHub's checks on PRs 241 and 242 were still running when these commits were reported to me. The second reading of ∗35 on the page images was also made by Claude, so it is not independent.

handover/star35/ROUTES.md sections 3 and 6 set out the project's reasons. Judge them yourself.

1. Are the findings of your review of ∗34 resolved? One line each.

2. Does ∗35 meet the six conditions of section 7 of that review? Are the 8 definitions and 97 statements right, and are the local classes right: 20 EXACT, 13 EXACT-ANALOGUE, 58 PARTIAL, 6 UNRESOLVED? Go through all 97 routes in a compact table, with every step used and not cited. Say also whether the inherited classes and the derivability claims (`star35_red`, `star35_redC`, `star35_redE`, `star35_order`, `star35_orderC`, `star35_orderP`, `star35_orderD`, `star35_orderI`, `star35_orderE`, `star35_order_same`, `star35_not_free`) hold as stated.

3. The main question. The notice of p. 272 is used for the first time, and 16 classes rest on it. Give a separate verdict, by number, on each.
   EXACT: ∗35·11 ·12 ·13 ·22 ·31 ·354 ·82 ·822 ·831.
   EXACT-ANALOGUE: ∗35·14 ·16 ·17 ·23 ·32 ·33 ·34.
   The evidence is handover/star35/P272-ENDINGS.csv in PR 241 and Research/Dependencies/graph/notice-routes.csv in PR 242. For each, compare the ending as printed with the normalized text. ∗35·354, ·16 and ·17 are stated without brackets ("R | α↿S" and the like): PM's last line has them at ·354, but at ·16 and ·17 the reading is the project's. Say also whether a similar proof may take the ending of its model.

4. `equality_ending` has no rule for ↿ ↾ ↑, so those endings were normalized by writing the signs out by ∗35·01 to ·04. Is that acceptable, or should the check get rules for them?

5. Should ∗35·101 ·102 ·103, where PM print no proof, be UNRESOLVED? 53 routes of ∗35 go back to them, 12 of them EXACT. The same for ·472 ·473 ·474. Is the rule you set at ∗33·103 meant for a case like this?

6. The code at 22a82515, in Research/Dependencies/graph: `formula` and `without` in inherited.py, and `prose_references` and `exchange` in build_graph.py. Are they sound? Try to break them. Keep faults that a correct record could meet apart from those that only malformed input could.

7. The errata of Volume I correct Λ to Λ̇ on p. 218 and warn that the same error is liable to occur elsewhere. Does that count as PM's own correction for the dots the project supplied at ∗34·301, ·302, ·32 and ∗33·28, ·29, ·32, so that they no longer lower a class? It could change ∗34·32. Say whether you have seen the errata yourself, and in what.

8. Do you support a provisional start on ∗36, and on what conditions?

Give the main finding first. For each answer give the file and commit you relied on, what you verified yourself, and what you did not open or run. If you use the public transcription, say so.
