∗33, domains, converse domains and fields, is ready for your review, with the corrections after your review of ∗32. The same limits hold: read only, nothing pushed, merged, commented on or published; a review for Jack, not an approval on Jack's behalf. Keep to the new files, the diffs and the eight questions, and do not reopen what you have already checked.

Commits, all fetched. The first is checked out here; read the others with `git show <commit>:<path>`.
- PR 237 (∗33): 7ddb14a6bc2d1dba58c02c887acc11f2b05e5620, on PR 234 at 47b0ca865eb7586f922ede667795ff2ae9e0a3c6 (∗32 corrected; was e52dc595)
- PR 238 (graph with ∗33): 3c25831ce5ef5c8dc6118cfc8093fcfd1d72636c, on PR 235 at 2292b9b8ca6874136467110c27cd0fac03018c28 (was 14095126)
- PR 222 (standard): 6e547d703ccc0dae403cab0ae9fcf297b3e8711b, was bbf9fff9
- PR 227 (package, eighth edition): e3b031d28a061497fc332c0b07fbc6ea04480681, was 8296644f; see section 6, rows 39 to 41

The start on ∗33 and sections 4.7 and 4.8 of the standard are decisions of the project's coordinator, a Claude session, under authority that Jack delegated. Jack has not adopted them in words of their own.

handover/star33/ROUTES.md sections 3 and 6 set out the project's reasons. Judge them yourself.

1. Are the findings of your review of ∗32 resolved? One line each.

2. Does ∗33 meet the six conditions of section 9 of that review? Are the 4 definitions and 69 statements right, and are the local classes right: 7 EXACT, 7 EXACT-ANALOGUE, 6 RECONSTRUCTED, 49 PARTIAL? Go through all 69 routes in a compact table, with every step used and not cited. Say also whether the inherited classes and the derivability claims (`star33_red`, `star33_redC`, `star33_order`, `star33_orderC`, `star33_not_free`, `star33_1_not_free`, `DoD_needs`) hold as stated.

3. The main question. How far does the notice of p. 257 reach in ∗33? The standard reads it narrowly, and it is applied only at ∗33·28 and ·42. By the project's count ∗20·57 is wanting at 27 PARTIAL routes and ∗20·59 at five, and the widest reading would lift 20 routes. Check those counts. Is the narrow reading still the right one, given that ∗33·13 cites ∗20·57 by number after the notice, and that ∗33·11 is never cited where a class property is asserted of DʻR? Is it applied evenly, across ∗33 and against ∗32? Give the best case for each of the two extensions separately, then your view of each.

4. Are the emendations right: the dot supplied over V or Λ in the statements of ·28, ·29 and ·32, and the corrected references at ·125, ·25 and ·263? ∗33·125 cites ∗32·123, which does not exist. Should ·25 be RECONSTRUCTED with the emendations, or PARTIAL without them?

5. The other open questions of ROUTES.md section 6: ∗22·33 and ∗22·34 at descriptions without ∗20·57, and the class of ∗33·103. Say also whether the note of p. 262, that proofs for ᗡ and C are often omitted, carries the weight put on it at 12 routes.

6. A graph check was changed in PR 238: in `audited_citations` of build_graph.py, a name given after "uncited:" in an audit's list by lines no longer counts as printed. Is that sound, or can it hide a citation that is printed?

7. Is the corrected check for the notice of p. 272 in Research/Dependencies/graph/inherited.py now sound enough to be switched on at ∗34·3? Try to break it, by the whole path from the evidence table to the verdict. Keep faults that a correctly transcribed line could meet apart from those that only malformed input could. If it is not ready, give the shortest list of what must still be done.

8. Do you support a provisional start on ∗34, and on what conditions?

Give the main finding first. For each answer give the file and commit you relied on, what you verified yourself, and what you did not open or run. If you use the public transcription, say so.
