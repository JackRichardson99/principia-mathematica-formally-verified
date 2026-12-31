# The three M2 questions after CC-120 (CC-121 to CC-124)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only. Continues CC-117, questions
M2 1 to 3 of `handover/cc-120/OPEN-MATHEMATICAL-QUESTIONS.md`. Started from `803c297`, the
head of PR #186. No existing Lean file was changed, so the calculi are as they were.
The theorems are about calculi defined in Lean, not about PM itself.

## 1. Results

| Question | Outcome | Lean |
|---|---|---|
| ∗9·31 in `Trace` | **Yes**, at every elementary matrix | `trace_931` |
| ∗9·21 to ∗9·521 in `Trace` at quantified matrices | **Yes**, when φ, ψ are arbitrary admissible formulas over individuals and p, q, r are elementary. ∗9·3 and ∗9·31 are not covered | `trace_921` to `trace_9521` |
| Is `GTrace` stronger than `XTrace`? | **Not decided.** Equivalent to proof by cases on an elementary proposition in `XTrace` | `case_forms` |

"Admissible" is `Fine`: well typed, every quantifier over individuals and none of them idle. Every
result needs a supply of names (`Supply`): a name of an individual that is not in a given
formula. All of ∗9·2 to ∗9·25 and ∗9·32 to ∗9·521 is covered, and so is ∗2·1 at every admissible
formula (`trace_id`).

## 2. How the first two were done

1. **∗9·31** (`Trace931.lean`). The scope definitions of `Trace` always put ∀ before ∃, so they do not
   give (∃z):(y). φy ⊃ φz. But ∗9·1 is a primitive proposition of `Trace` at *every* matrix. At the
   matrix (y).∼φy, with an idle x, its own (∃x) comes out in front. That gives `reorder`. Then
   φx ∨ φy ⊃ φz follows from two instances of an elementary matrix by ∗9·11.
2. **∗9·21, ∗9·22** (`TraceQuantified.lean`). The formula is (b):(∃x) . ∼(φx ⊃ ψx) ∨ (∃a) . φa ⊃ ψb. At
   x = b this is ∗9·1 at the matrix φâ ⊃ ψb. No quantifier of φ or ψ is moved, so the obstruction
   of `Obstruction921.lean` does not arise. `mono_traced` derives the very instance studied there.
3. **∗9·23 to ·25, ∗9·32 to ·521.** One quantified letter occurs once on each side of one ⊃. Its
   quantifiers come out in pairs, ∀ first (`pair`), or alone (`single`).

**What this depends on.** `Trace` allows ∗9·1 at matrices with quantifiers (`Trace.pm91`, which asks for
`BodyAt` only). 1 and 2 use that. If ∗9·1 is to be read for elementary functions only, as the text
of PM ∗9 introduces φx, both questions are open again for that narrower calculus. This is the first
thing to review.

## 3. The question that is left

For `XTrace`, over any context with a supply of names, these are equivalent (`case_forms`,
`xtrace_forms`):

1. `XTrace` proves every theorem of `GTrace`.
2. ⊢ p ∨ p .⊃. p at every admissible p.
3. `Cases`: from ⊢ χ ⊃ p and ⊢ ∼χ ⊃ p follows ⊢ p, for χ **elementary** and p admissible.
4. `Known`: ⊢ (χ . φa) ∨ (∼χ . φb) .⊃. (∃x).φx, for χ **elementary** and φ any admissible matrix.

The smallest open case is 4 at φ(x) = (y).ψ(x, y) with ψ elementary. In ∗1·2 one does not know
which disjunct holds. In 4 one does: χ says which. So the disjunction of unknown φa and φb is no
longer part of the difficulty. It is only that one bound x must stand for a or for b as χ decides.
`OPEN-AND-FAILED.md` gives the exact obligation and what was tried.

## 4. Files

| File | |
|---|---|
| `Research/M2/TraceRules.lean` | CC-121. Tautologies of elementary formulas in `Trace`; rules for prefixes |
| `Research/M2/Trace931.lean` | CC-122. ∗9·31 |
| `Research/M2/TraceQuantified.lean` | CC-123. ∗9·2 to ∗9·521 |
| `Research/M3/CaseRule.lean` | CC-124. `XTrace` against `GTrace` |
| `OPEN-AND-FAILED.md` | remaining obligations, failed approaches, earlier statements now out of date |
| `VERIFIED-DECLARATIONS.csv` | 131 theorems with their axioms |

## 5. Suggested order of review

1. `Trace.pm91` in `SectionB.lean`: is ∗9·1 at quantified matrices the intended reading? See §2.
2. `reorder`, the one new idea in `Trace931.lean`, on paper.
3. The statement of `case_forms`, with `Cases`, `Known` and `El`.
4. `sep` and `sep_two` in `CaseRule.lean`.
5. `core`, then `Hole` and `pair`, in `TraceQuantified.lean`.

## 6. Reproduction

As in `handover/cc-120/REPRODUCTION-INSTRUCTIONS.md`. `check_cc012.py` and
`check_handover_names.py` now read this directory too. No check was removed or relaxed.
