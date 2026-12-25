# Open questions and failed approaches after CC-137

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Read with `handover/cc-124/OPEN-AND-FAILED.md`. No entry infers non-derivability from a failed
attempt. "Paper" means not in Lean.

## Open

1. **`XTrace` against `GTrace`.** Any one of `Cases`, `Known`, `CaseLaw`, `Join` in `XTrace`, or a
   model of `XTrace` without it. Smallest open case as before: `Known` at φ(x) = (y).ψ(x, y).
2. **`Trace` with p, q, r quantified.**
   - ∗1·4 when p or q has two or more quantifiers.
   - ∗1·5 and ∗1·6 with two or three quantified letters, at any number of quantifiers.
   - The rule `swap_quant` at quantified φ or ψ.
3. **∗1·2 in `Trace`** beyond (∃x).φx and (x).φx with φ elementary. The next case is (∃x)(∃y).φ(x, y),
   which `XTrace` has (`xtrace_taut`).
4. **Is `Trace` as strong as `XTrace` for admissible formulas?** Paper, not worked out: it seems enough to have ∗1·4, ∗1·5
   and ∗1·6 in `Trace` at all admissible formulas, since the wider scope definitions follow from these with
   `swap_quant` at all matrices.
5. **`TraceS`.** Not checked that the proofs of CC-122, CC-123 and CC-137 stay inside it. They are sound
   in any case: every admissible theorem of `GTrace`, and so of `Trace`, is valid (`admissible_valid`).

## Approaches that failed

**On 1, normalization (paper).** One would like a normal form in which each (∃x) has one witness, and then
read off that "a if χ, b if ∼χ" is none. Detachment cannot be removed that simply: (∃x) . φx ⊃ (y).φy is a
theorem, and has no such witness. Its second witness is the variable of the first attempt. A normal form must
allow a chain of witnesses, each using the variable of the one before, and exclude two independent
ones. We did not find rules for this that detachment preserves.

**On 1, algebras (paper).** Take one ordered algebra for each finite set of names, with (∃x) as the least
upper bound over a *new* name. The scope definitions ask that ∨ distribute over such bounds. In MV-algebras
it does, but then ∗1·2 holds (§1 of the handover). In the six-element algebra of CC-124 it does not. We know
no algebra between these two that serves.

**On 1, building the witness (paper).** For any finite number of values of y there is a z that agrees on them
with a if χ and with b if ∼χ, by `mix_exists`. Going from finitely many y to all y by
(∃x) . φx ⊃ (y).φy gives a new y each time and does not end.

**On 2 and 4.** The proof of `reorder` uses that φ is elementary in its scope steps and in the last step. For
quantified φ the last step is itself a statement with φ on both sides and a quantifier between them, in the wrong
order. An induction on the number of quantifiers would need the same statement for the same φ.
