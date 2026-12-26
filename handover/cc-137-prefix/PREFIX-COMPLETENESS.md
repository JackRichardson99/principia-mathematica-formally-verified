# Which formulas could separate `XTrace` from `GTrace` (CC-136, CC-137, third round)

26 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only, started from `da0372d`, the head of
PR #196, whose prefix (`pre`) and truth over names (`Valid`) it uses. No earlier file of Lean or of a
handover was changed. This is about the experimental calculi `Trace`, `XTrace` and `GTrace`. For the
restricted calculus `Hist` nothing new is claimed. The second round is `handover/cc-137` in PR #192.

## 1. Results (`Research/M2/PrefixComplete.lean`)

p is an admissible formula over a context with a supply of names. "Valid" is true under every
valuation of the atoms, for all ranges (`Valid`).

1. **`Trace` is complete for the prefix ∀…∀∃…∃** (`trace_complete`): if p has such a prefix in the order that
   `Trace` forces, and is valid, `Trace` proves it. For such p `Trace`, `XTrace` and `GTrace` agree
   (`trace_ae_iff`). `Stage` of PR #196 reaches two ∃ only (`three_example`).
2. **`XTrace` proves every valid p that *some* order of its scope definitions brings to ∀…∀∃…∃** (`xtrace_ae`).
   So for such p it proves whatever `GTrace` proves. This is wider than `xtrace_taut` (CC-117), which is
   about ∗1·2 only.
3. **So a formula that separates the two has a ∀ after an ∃ in every order** (`separating`).

The question itself **stays open**. Its smallest case, (∃x):(y).ψ(x, y) with ψ elementary on the right of `Known`,
is just outside: there ∃ comes before ∀ in every order.

## 2. What is left

1. `XTrace` against `GTrace` for formulas with a ∀ after an ∃ in every order.
2. In `Trace`, valid formulas that some order brings to ∀…∀∃…∃ but the forced order does not. ∗1·2 at (∃x)(∃y).φ(x, y)
   is one: ∗9·07 alternates, and gives ∀∃∀∃∀∀. ∗9·31 is another, and `Trace` has it (`trace_931`).
3. ∗1·4 to ∗1·6 in `Trace` for longer prefixes, as in `handover/cc-137`.

## 3. What was tried and did not work

No entry infers non-derivability.

- *The prefix of PR #196 as an invariant for `XTrace`.* The definitions of `XTrace` change the order, so the prefix is
  not kept. The number of ∃ is kept, but ∗9·1 at quantified matrices leaves it without a bound. Neither
  separates `XTrace` from `GTrace`.
- *The proof of §1 at ∃…∃∀.* It replaces (∃y).φ by finitely many instances, an elementary formula that implies it.
  For (y).φ the instances do not imply it. The other direction would need the ∀ to be opened before x is
  chosen, which is the difficulty itself.
- *∗1·2 in `Trace` at ∃…∃ as a case of §1.* It fails by the prefix in §2, 2.

## 4. Reproduction

As in `handover/cc-120/REPRODUCTION-INSTRUCTIONS.md`. The checks read this directory too; none was removed or
relaxed. `VERIFIED-DECLARATIONS.csv` lists 10 theorems. Review `expand_ex` first, then `ex_complete`.
