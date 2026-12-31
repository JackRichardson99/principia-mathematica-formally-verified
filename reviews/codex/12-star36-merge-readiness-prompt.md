The corrections after your review of ∗36 are in. Please check them, and then say whether the reviewed work is ready to be merged. The same limits hold: read only, nothing pushed, merged, commented on or published; a review for Jack, not an approval on Jack's behalf. Keep to the diffs and the four questions, and do not reopen what you have already checked.

[Quotation left out.] Merging on GitHub, once the work is reviewed, is now asked for by Jack. You merge nothing. Another Claude session works out the order and the conflicts and will do the merging, after a separate review by you of ∗37, which is still being proved. Publication on the Principia platform is not asked for.

Commits, all fetched. The first is checked out here; read the others with `git show <commit>:<path>`.
- PR 243 (∗36): 09f0b5c2, was 18ed741c
- PR 244 (graph with ∗36): 37bf453e, was cd23930f
- PR 222 (standard): 3e6080b6, was ff0a033a. Section 4.9, on the remark of p. 308, belongs to ∗37 and comes in that later review; leave it aside here.
- PR 227 (package, twelfth edition): f5d346f5, was bf186b61; see rows 51 to 54

1. Are the findings of your review of ∗36 resolved? One line each. Has anything become wrong in the correcting?

2. The code that is new or changed at 37bf453e in Research/Dependencies/graph: `canonical`, `operand`, `written_out` and `witness_291` in inherited.py; `whole_proofs`, `exchange` and `notice_routes` in build_graph.py; and the change in sensitivity.py. Is it sound? Try to break it, by the whole path from the evidence table to the verdict. Keep faults that a correct record could meet apart from those that only malformed input could.

3. Merge readiness. Of the work that you have reviewed in this conversation (CC-190 and ∗30 to ∗36, their graphs, the standard and the package, at the heads fetched here as refs/remotes/pr/<number>), is there anything that must be corrected before it is merged into main, as provisional work labelled as such? Keep blocking faults apart from those that can follow later. Say also which statements in the merged files would become false or misleading by the merge itself, for example that nothing is to be merged, or that a pull request is a draft.

4. There are 200 open pull requests, from number 38 to 244, many of them from before this conversation. What can you say about those from what you have reviewed, and what can you not? Do not review them now. Say what should be checked before they are merged too, and name any that you know should stay out.

Give the main finding first. For each answer give the file and commit you relied on, what you verified yourself, and what you did not open or run.
