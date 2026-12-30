# Remaining obligations and failed approaches

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
No entry infers non-derivability from a failed attempt. Whatever is marked "paper" is not in Lean.

## 1. `XTrace` against `GTrace`

**Exact obligation.** One of:

- derive in `XTrace`, for χ and ψ elementary,
  (χ . (y).ψ(a, y)) ∨ (∼χ . (y).ψ(b, y)) .⊃. (∃x):(y).ψ(x, y),
  and then the same at every admissible matrix (`Known`), or
- find a property that every rule of `XTrace` preserves and that one instance of `Known` lacks.

By `case_forms` the first gives `GTrace` = `XTrace` and the second separates them. The case
φ(x) = (∃y₁)…(∃yₙ) . elementary is already a theorem, by `xtrace_911`.

**What does hold** (`CaseRule.lean`). The first line needs neither ∗1·2 nor `Cases`.

| | Lean |
|---|---|
| (∃x) . φx ⊃ (y).φy, and (∃x) . (∃y).φy ⊃ φx | `drink_all`, `drink_ex` |
| to prove p one may assume φa ⊃ φb, if p follows from θa . ∼θb for every elementary θ; given `Cases` | `sep` |
| given θa . ∼θb: φa ∨ φb .⊃. (∃x).φx; given `Cases`, and ∗1·2 at φa and φb | `sep_two` |

**Proof transformations tried**

1. *Keep both inner values in one elementary matrix until x is found* (CC-117). It stops at (∃x)(y),
   since the inner values are chosen after x.
2. *Let an individual record the truth value.* Given θa . ∼θb, some d has (θd ⊃ φa) . (∼θd ⊃ φb).
   This finds d without knowing which of φa, φb is true. It does not remove χ: to pass from d to
   (∃x).φx one needs cases on θd, which is `Cases` again.
3. *Remove the quantifiers of p one at a time under χ.* A universal quantifier is harmless. At an
   existential one two values are found, one for χ and one for ∼χ. That is `Known` (`cases_of_known`).

**Models tried, all on paper**

4. *Algebras with full quantifiers.* Excluded by `contract_all` (CC-087).
5. *A six-element algebra* 0 < n < e, ∼e < m < 1, in which ∗1·2 fails at m only. With quantifiers
   read as bounds, (∃x) . φx ∨ r and (∃x).φx ∨ r come apart, so the scope definitions fail.
6. *Games* in which an existential player may wait before choosing. The scope definitions come out
   right, but the rules together do not: from ⊢ (x) . A(x).G(x) one derives
   ⊢ (x).A(x) : (∃x).G(x), and that game can be lost. Not a model as it stands.
7. *Counting witnesses* (phase semantics with a bound on the number of witnesses). (∃x) . φx ⊃ (y).φy
   fails, although `XTrace` proves it.
8. *Truth in several worlds with one witness for all of them.* The same formula fails.

**A lead for a separation, not a result.** In all theorems we derived, a witness is either one individual
for all truth values, or it is a generic value picked by the quantifier rules. A model would have to
allow the second kind (else 7 and 8 recur) and still refuse "a if χ, else b". We have no such model.

## 2. ∗9·21 to ∗9·521 in `Trace`

Settled as stated in `CC-124-HANDOVER.md`. Not covered:

1. **p, q or r quantified as well**, as in `Star9Quantified.lean` for `XTrace`. Then two quantified
   letters stand on one side of ⊃, and the forced order may put ∀ before an ∃ that is needed first.
   *Obligation:* p ∨ q .⊃. q ∨ p in `Trace` for p and q both quantified, and the like.
2. **∗9·3 and ∗9·31 at quantified matrices.** This is ∗1·2 there. `Trace` is contained in `XTrace`, so
   wherever ∗1·2 is open for `XTrace` it is open here.
3. **Is `Trace` as strong as `XTrace` for admissible formulas?** Open. *Tried:* passing between the two
   orders of a prefix by an intermediate formula. It needs (∃v)(∃w)N ⊃ (∃w)(∃v)N in `Trace` at quantified N.
   On paper this is available for elementary N only.
4. **∗9·1 for elementary matrices only.** The proofs of ∗9·21, ∗9·22 and ∗9·31 use ∗9·1 at quantified matrices,
   as `Trace` permits. For the narrower rule all three are open.
5. **`TraceS`**, the sub-calculus that is sound in every model (CL-084). All quantifiers in our proofs are over
   individuals, so the same proofs should do. Not checked in Lean.

*Tried for ∗9·31 before the proof was found:* bringing all quantifiers to the front and instantiating once.
In the only order that `Trace` allows, z is chosen before y, and one instance does not suffice.

## 3. Earlier statements that this changes

The earlier files are left as they are. Where they differ from this page, this one is later.

| Earlier | Now | Lean |
|---|---|---|
| CC-120, question M2 2: ∗9·31 in `Trace`, no progress | derived | `trace_931` |
| CC-120, question M2 3: ∗9·21 to ∗9·521, no progress | derived, with the limits of §2 | `trace_921` and others |
| `Obstruction921.lean`: whether `mono` is derivable in `Trace` is open | it is derivable | `mono_traced` |
| `RESTRICTED-STAR-9-21.md`: three pairs of bodies "blocked" | the *method* was blocked. ∗9·21 is derivable at all of them | `trace_921` |
| `STAR-9-AUDIT.md`: ∗9·31 not derived in `Trace` by the printed route | that stands. The proof here is another one | `reorder` |
| CC-120: the smallest open case of question M2 1 is ∗1·2 at (∃x):(y).φ(x, y) | it is enough to treat a disjunction whose true side is known | `case_forms` |
