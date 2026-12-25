# `XTrace` against `GTrace`, and what is left of `Trace` (CC-136, CC-137)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only. Continues `handover/cc-124` from
`dac647e`, the head of PR #188. No earlier file of Lean or of a handover was changed. All of it is
about the *experimental* calculi `Trace`, `XTrace` and `GTrace`, in which ∗9·1 holds at quantified
matrices. Nothing here is a claim about the calculus with ∗9·1 for elementary functions only
(CC-129 to CC-135), which is separate work.

## 1. CC-136: `XTrace` against `GTrace`. Still open

Two more statements are equivalent to "`XTrace` proves every theorem of `GTrace`", over a context with
a supply of names (`case_law_forms`). χ is elementary, p any admissible formula.

| | |
|---|---|
| `CaseLaw` | ⊢ (χ ⊃ p) . (∼χ ⊃ p) .⊃. p. This is ∗2·61, as a formula and not a rule |
| `Join` | ⊢ (p ⊃ χ .⊃. χ) ⊃ (χ ⊃ p .⊃. p) |

`Join` is the axiom that Łukasiewicz's logic has beyond logic without ∗1·2. In `cases_of_join` the only
thing repeated is an elementary formula.

**What this says about countermodels**

1. *No MV-algebra will do*, whatever the reading of the quantifiers: `Join` holds there, so ∗1·2 would
   follow at every admissible p. This is wider than `contract_all`, which is about full quantifiers.
2. *a and b must not be mixable by an elementary formula.* If an elementary Mx has an x, provably, and Mx
   makes x do for a when χ and for b when ∼χ, then the instance of `Known` is a theorem (`known_of_mix`).
   Mx may be θx ≡ χ for any elementary θ with ⊢ θa and ⊢ ∼θb (`mix_exists`).
3. *Paper, a sketch only:* a countermodel at φ(x) = (y).ψ(x, y) should then need an infinite domain. In a
   finite one, finitely many elementary conditions tell the individuals apart, and 2 applies.

## 2. CC-137: `Trace` with p and q both quantified. One case of several

⊢ p ∨ q .⊃. q ∨ p in `Trace` for p and q each of the form (x).φx or (∃x).φx, φ elementary
(`trace_perm`, all four pairs). In `handover/cc-124` only one letter could be quantified.

The new step is `swap_quant`: from ⊢ (y):(∃x). φx ∨ ψy to ⊢ (∃x) : φx ∨ (y).ψy, φ and ψ elementary. `XTrace`
has it as a definition. `Trace` puts ∀ first and has it only through ∗9·1 at a quantified matrix.

## 3. Files

| File | |
|---|---|
| `Research/M3/CaseRuleForms.lean` | CC-136 |
| `Research/M2/TracePerm.lean` | CC-137 |
| `OPEN-AND-FAILED.md` | obligations and failed approaches |
| `VERIFIED-DECLARATIONS.csv` | 18 theorems with their axioms |

Review first: `cases_of_join`, which is short, then `swap_quant`. To reproduce, see
`handover/cc-120/REPRODUCTION-INSTRUCTIONS.md`; the same checks now read this directory too.

## 4. Other work on ∗9·31

`swap_quant` rests on `reorder` from PR #188, as `trace_931` does. No novelty is claimed for either. The
public Lean project willmcginnis/principia-mathematica-lean (commit 2cb3fd4, `docs/STAR9_FOUNDATION.md`)
reports a derivation of ∗9·31 by ∗9·1 at a function that already contains an apparent variable. That
looks like the same idea. It is the author's report, passed on by our literature review. We have not
built it or compared it line by line. Where `handover/cc-124/CC-124-HANDOVER.md` §5 calls `reorder` "the
one new idea", read: new in this repository.
