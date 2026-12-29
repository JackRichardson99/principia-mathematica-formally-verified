# The open comparisons with `Trace`, `XTrace` and `GTrace` (CC-189, conservativity part)

29 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only. It continues `handover/cc-155/COMPARISON.md` (PR #209) and uses the limits on `Prac` of
`handover/cc-177/STRENGTH-LIMITS.md` (PR #221), so the branch holds both. No calculus and no earlier handover text is changed.

This is about derivability only. `Prac` is the provisional working reconstruction of ∗9, by Codex's direction. Nothing here shows that it, or any
other calculus, is the historical one. The terms are those of COMPARISON.md.

**The hypotheses of every inclusion below.** The formula is admissible (`Fine G p`), and the context G has, for each formula, a name of an individual that does not occur in
it (`GenX.Supply G`). "Enough names" is short for the second. That an inclusion is proper is shown in the context of the examples, `Obs.ctxO`, which has enough names. Nothing is claimed
about formulas that are not admissible, or about contexts without enough names.

COMPARISON.md left three comparisons open. One is settled. The other two stay open; for `GTrace` in `XTrace` there is a result about one kind of structure.

| Question | Before | Now |
|---|---|---|
| `Prac` in `Trace` | open in the gap of `Prac` | **yes**, for all admissible theorems of `Prac` in a context with enough names; the inclusion is proper (§1) |
| `GTrace` in `XTrace` | open for formulas with a locked ∀ | open; in the structures `PValues` with finitely many values, ∗1·2 passes from the elementary values to all values built by the quantifiers (§2) |
| `XTrace` in `Trace` | open, candidate `blocks` | open, the same candidate; where the method stops is known more exactly (§3) |

So, for admissible formulas and enough names: `Hist` ⊊ `HistX` ⊊ `Prac` ⊊ `Trace` ⊆ `XTrace` ⊆ `GTrace`.

## 1. `Prac` lies in `Trace` (`Research/M2/PracticeInTrace.lean`)

`Ca` of the pushed-in form: the variable of an ∃ is in the scope of no other quantifier, and what stands under an ∃ has at most one level of quantifiers. The number of such ∃ is not limited.

- **`trace_ca`**: with enough names, `Trace` proves every valid admissible formula of this kind. So there `Trace`, `XTrace` and `GTrace` prove the same.
- **`prac_trace`**: if `GenX.Supply G` and `Fine G p`, and p is a theorem of `Prac`, then p is a theorem of `Trace`. By `prac_ap` (PR #212) and `prac_two` (PR #221) it is of this kind (`prac_ca`).
- **`trace_not_prac`**: q ∨ q .⊃. q ∨ q, for the q of `ap_not_enough`, is a theorem of `Trace` and not of `Prac`. It is of the same kind.
- **`candidate_trace`**: M(y) ∨ M(z) .⊃. (∃x).M(x), the formula PR #221 leaves open for `Prac`, is a theorem of `Trace`. Whether `Prac` has it is still open.

The proof goes through validity. It gives a derivation in `Trace` for each theorem of `Prac` and does not translate the given derivation. How it works: under an ∃ there may
be parts (∃t).σt or (t).σt without the variable of the ∃. `Trace` has a y with (∃t).σt ⊃ σy (from `reorder`, the lemma behind ∗9·31), and this y does not depend on the
variable of the ∃. With such hypotheses each part has the value of an elementary σy (`settle`). They are brought in one after the other, and their ∃ are kept in one (`absorb`).

## 2. `XTrace` against `GTrace`: one more kind of structure that does not help (`Research/M3/FiniteValues.lean`)

The question is whether `XTrace` has ∗1·2 at quantified p. A separating model needs truth values where the scope laws hold and ∗1·2 fails for some quantified p. `contract_all`
(CC-087) excluded models whose quantifiers are defined for every function from individuals to values. `PValues` describes structures whose quantifiers are defined for some functions only.

These are theorems about the structures `PValues` and the values `Built` in them, and about nothing else:

- **`contract_ex`**: if ∗1·2 holds at each p(d), and p takes finitely many values, ∗1·2 holds at (∃x).p(x).
- **`contract_finite`**: if there are finitely many values in all, and ∗1·2 holds at each value of a class P, it holds at every value built from P by the quantifiers (`Built`).

The class of functions need only be closed under negation and under disjunction with a fixed value. The laws asked for include ∗1·3, which `XTrace` has at quantified formulas
(`pm13_general`). The laws are stated in `PValues`; that the theorems of `XTrace` hold in every such structure was not put into Lean, and is a reading, as with CC-087.

**What this does and does not say.** It is not a statement about all models with finitely many truth values. It covers structures that satisfy the laws of `PValues`: the scope
definitions as equations, ∗1·2 at the elementary values, and quantifiers for a class of functions closed as above. To conclude that such a structure cannot separate `XTrace` from `GTrace`, one
needs in addition that formulas can be interpreted in it, elementary formulas by values in P and quantified ones by `Built` values, so that every theorem of `XTrace` holds. That step has not been
formalized. Structures in which the scope definitions are not equations, or another law fails, are not covered, whether finite or not. Nothing here shows that the calculi are equal, or that they differ.

## 3. `XTrace` against `Trace`: still open

`blocks` is (∃x, y, z, t) : A(x, y) ∨ (u, v).∼A(u, v) .∧. B(z, t) ∨ (u, v).∼B(u, v). `XTrace` proves it. We have found no derivation in `Trace` and no proof that there is none.

The following is worked out on paper only and is **not in Lean**. Treat it as a guide for the next attempt.

- *Where the method of §1 stops.* The hypothesis for A has two names. In the order that ∗9·01 to ∗9·08 force, the second ∃ of the hypothesis is consumed before the ∀ that it should wait for.
- *With an idle ∃ it seems to go through.* ∗9·1 at (y₁, y₂).∼σ with an idle variable gives a hypothesis for two names at once. Put enough idle ∃ in front and there is room for it. If that is
  right, `Trace` proves, for each valid formula without a locked ∀, the formula with idle ∃ before it. We could not remove the idle ∃.
- *A simpler candidate.* `blocks` with the four ∃ interleaved: x, z, y, t in place of x, y, z, t.
- *An equivalent form.* It would be enough that `Trace` proves ∼p ∨ p with its quantifiers in every order that respects the order inside each half. The formulas for which it does so are closed under inference.

## 4. Tried, and what did not work

No entry infers non-derivability.

- *All hypotheses of a block at once in §1.* The ∃ come out in the wrong order (§3). So `trace_ca` is limited to one variable for each hypothesis.
- *Taking blocks out one implication at a time.* `Trace` gives no syllogism for quantified formulas that we know of, so the steps do not join.
- *Models of `Trace` as games in the forced order.* On paper: ∗9·1 at every function forces each formula to be true or false in them, so all valid formulas hold, and they separate nothing.
- *Finite structures of the kind `PValues` for `XTrace` against `GTrace`.* `contract_finite` leaves no hope there, within the limits stated in §2.
- *The argument of §2 inside `XTrace`.* It repeats one step more often than p has values. With no bound on the values it need not end. This is no proof that ∗1·2 is underivable.
- *∗1·2 for (∃x) from the case (∃x).(y).ψ, ψ elementary.* On paper, `XTrace` allows the inference from (x).I(x) ∨ (∃t).I(t) to (∃x).I(x), for I(x) = (y).ψ(x, y). The implication itself did not follow from it.

## 5. Still open

1. `XTrace` in `Trace`: `blocks`, and the interleaved form of it.
2. `GTrace` in `XTrace`: only formulas with a locked ∀ (`xtrace_free`). §2 excludes no model outright, because the link from `PValues` to the calculus is not formalized.
3. The exact strength of `Trace`, `XTrace` and `GTrace`. Whether `GTrace` proves every valid admissible formula has not been examined.
4. The exact strength of `Prac`, with the candidate above. That belongs to the other part of CC-189.

## 6. One change in an earlier file

`CalculiCompare.lean` (PR #209) and `LetterMeasure.lean` (PR #217) both define `Near` in the same namespace, so no file could import both. On this branch the first is called `NearCa`. Nothing else in
that file is changed. Six names in `handover/cc-155/VERIFIED-DECLARATIONS.csv`, and its checksum, follow. PR #209 keeps the old name. Whoever joins the two lines of work needs the same change.

## 7. Corrections after review

Codex's review of the CC-190 package found that the first version (commit 6c63e1f) stated two results too widely. Both findings were checked against the Lean statements and hold.
- `prac_trace` was summed up without its two hypotheses, `GenX.Supply G` and `Fine G p`. The first is now named wherever the result is stated.
- `contract_finite` was summed up as "models with finitely many truth values cannot separate them". It is about `PValues` and `Built` only (§2).

No Lean statement or proof was changed, only comments.

## 8. Reproduction and review order

As in `handover/cc-120/REPRODUCTION-INSTRUCTIONS.md`. The checks read this directory too; none was removed or relaxed.
Review `Ca`, `Hy`, `settle`, `absorb`, `trace_calm`, `prac_trace`; then the structure `PValues`, `rounds`, `contract_ex`.
`VERIFIED-DECLARATIONS.csv` lists the declarations with their axioms.
