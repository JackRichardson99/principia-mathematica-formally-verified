# CPA essay and case audit (draft)

This snapshot exports all six tabs of the Google Doc on 2026-12-26: the outline, long essay, CPA working paper, anonymous-review draft, abstract, and case audit. The DOCX preserves formatting; the TXT is a plain-text rendering and may lose layout. The prose and collation were AI-assisted and remain subject to independent review.

ComparativeTest.lean is a standalone syntax and Boolean check for the fixed *2.52 comparison, not a project proof. Its route constructors stipulate premises rather than deriving them in the historical calculus. The four displayed axiom checks passed in the Lean 4.38.0-rc2 web playground.

The essay cites main commit 18a14c93ed0c2667229beca59f119d443aba0fb3. This branch is based on the separate candidate 8f683d4 from PR #14, which revises the *3.24 route. Do not conflate the two snapshots. The first-edition *2.52 mark remains ambiguous; the fixed-route comparison does not establish authorship of the mark or rule out other derivations.

On 2026-12-26, both snapshots built locally with Lean 4.35.0 on macOS; the metadata checker and 16 tests passed. The local paranoid comparator accepted both, but used --inadvisably-no-sandbox and warned that the run was not trustworthy. It is not the isolated Linux verification. The repository Comparator workflow runs verify.sh on GitHub; consult the run attached to this commit for its outcome.

Direct checks of selected printed routes are spot-checks, not an independent audit of all 84 collation rows. Historical fidelity remains an interpretive judgment. Publishing the attributed and anonymous drafts together makes the latter linkable; this snapshot is not an anonymous submission.
