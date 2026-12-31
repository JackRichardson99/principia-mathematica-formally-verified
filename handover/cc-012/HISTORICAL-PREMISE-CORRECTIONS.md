# Correction of a historical premise: ∗10·5 (CC-001)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.

## The original claim

Since CL-042 the project's planning documents said that ∗10·5 and what follows
quantify over functions, so that a representation of ramified orders was needed
before ∗10·5 could be formalized. The clearest form was in
`STAR-10-PROGRESS.md` (CL-172): "Orders (∗10·5 onwards …) … Going on needs a
decision on how ramified orders are represented".

The claim was never checked against the page. It entered through the private
note for CL-042 and later documents repeated it. Several of them do say that
their ∗10 readings had not been checked against the printed text.

## The printed statement

1910 edition, p. 155 (also stated in the summary, p. 145):

> ∗10·5. ⊢ :. (∃x).φx.ψx.⊃:(∃x).φx:(∃x).ψx

*Dem.* (p. 155): ∗3·26 with ∗10·11, then ∗10·28, gives (1); ∗3·27 with ∗10·11,
then ∗10·28, gives (2); (1), (2) and Comp give the proposition. PM adds that
the converse is false.

| Evidence | Who | What was seen |
| --- | --- | --- |
| HathiTrust facsimile of the 1910 edition, printed pp. 146, 155 (PDF p. 176) and 174 | Codex, as reported in Jack's instruction of 23 December | page images |
| Project Gutenberg eBook 78050, pp. 143–174 | Claude, 23 December | **transcription only**, not page images |

## The corrected reading

- The only apparent variable of ∗10·5 is x. φ and ψ are real variables.
- With x an individual, ∗10·5 needs nothing beyond the individual quantifiers
  the project already has.
- No numbered proposition of ∗10 or ∗11 has an apparent function variable
  (transcription evidence). The first is ∗12·1, p. 174:
  ⊢ : (∃f) : φx .≡ₓ. f!x (Pp).

## What this does not show

- It does not show that ∗10 is free of every question about types. ∗10·121,
  ∗10·13, ∗10·14 and ∗10·221 state conditions of significance, and ∗10·13's
  demonstration cites ∗9·61 to ∗9·63 and ∗9·131. See `ACTUAL-TYPE-BOUNDARIES.md`.
- It does not settle the order content of ∗9·6 to ∗9·63, which stays open.
- Earlier uses of orders elsewhere in the project were not all re-examined.
  Only the statements listed below were.

## Consequences for sequencing

- The full ramified-order implementation is deferred. #121 and
  `Research/M3/RamifiedTypes.lean` are kept as they are.
- The immediate obstacle in ∗10 was replacement of equivalents under a
  quantifier (CC-003), not orders.
- Orders come back at ∗12.

## No formal guarantee rested on the claim

No Lean statement assumed that ∗10·5 quantifies over a function.
`Star10.good_excludes_function_binders` proves only that `Good` excludes a
formula with a function binder. That theorem is unchanged and still true; the
mistake was in the comment beside it, which named ∗10·5 as an example.

## Where corrections were made

The earlier wording was kept in every case, and a dated correction added:

- `Research/M2/STAR-10-PROGRESS.md` and its copy in `handover/cl-175/`
- `Research/M2/STAR-10-READINESS.md` (two places)
- `Research/M2/GENERALIZED-PROPOSITIONAL-CALCULUS.md`
- `Research/M2/Star10Readiness.lean` (comment only)
- `handover/cl-145/STAR-10-READINESS.md`, `handover/cl-160/STAR-10-READINESS.md`
- `handover/cl-175/CL-175-HANDOVER.md`,
  `handover/cl-175/OPEN-MATHEMATICAL-QUESTIONS.md`
- `handover/complete/OPEN-RESEARCH-PROBLEMS.md`
- `handover/programme-ii/OPEN-FOUNDATIONAL-QUESTIONS.md`
- `handover/programme-v/SECTION-B-READINESS.md`
- the CL-042 and CL-172 rows of `CLAUDE-TASK-REGISTER.csv` and of its copies in
  `handover/cl-160/`, `handover/cl-175/` and `handover/complete/`

The private CL-042 note is outside the repository and was not changed.

`SHA256SUMS` entries were refreshed only for the files edited here. Three
entries were already out of date before this work and were left alone, so the
mismatch stays visible: `programme-ii/MATHEMATICAL-RESULTS.md`,
`programme-iii/DUAL-CALCULUS-COMPARISON.md` and `PROPOSED-PROJECT-UPDATES.md`.
