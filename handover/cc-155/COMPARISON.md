# How the calculi of ∗9 compare in strength (CC-155)

26 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only, stacked on PR #212, which defines the historical
practice calculus (CC-151) and stands on PR #203. No calculus, no earlier Lean file and no earlier handover was changed.

This is about derivability only. No result below decides which calculus is historical. `Hist` is the reconstruction with the
elementary restriction. It is not claimed to be the uniquely established historical calculus. `Prac` is one
reconstruction of how the printed demonstrations use ∗9·1, as `Research/M2/Practice.lean` says.

"Admissible": well typed, without idle quantifiers, individual variables only. "∃" counts the quantifiers that are ∃ once all negations
before them are counted. "Pushed in": every quantifier moved in as far as ∗9·01 to ∗9·06 let it go (`inner`). "Locked": a ∀ that still
stands under an ∃ then. "Valid": true for all ranges and valuations (`Valid`).

## 1. The result (`Research/M2/CalculiCompare.lean`)

For admissible formulas and enough names:

    Hist ⊊ HistX ⊊ Prac
           HistX ⊊ Trace ⊆ XTrace ⊆ GTrace
    Hist ⊊ Stage ⊊ Trace
    HistX ∩ Stage = Hist

`Stage` is not in the assignment. It is `Hist` with ∗9·1 also at functions (∃y).elementary, the form in which line (3) of ∗9·21 is printed.

| Is this | contained in this? | Answer | Why, or what separates |
|---|---|---|---|
| `Hist` | every other | yes | `hist_histX`, `hist_stage`, `hist_trace` |
| `HistX` | `Hist`, `Stage` | no | ∗9·31 (`histX_931`, `not_931_stage`) |
| `HistX` | `Prac` | yes | `histX_prac` |
| `HistX` | `Trace`, and so `XTrace`, `GTrace` | **yes, new** | `histX_trace` |
| `Prac` | `Hist`, `HistX` | no | ∗9·21 (`compare`, `not_921`) |
| `Prac` | `Stage` | no | ∗9·31 |
| `Prac` | `Trace` | **yes where the strength of `Prac` is known; otherwise open** | `trace_fl`; §3, 1 |
| `Prac` | `XTrace`, `GTrace` | the same; also rule by rule under a condition | `prac_iff`, `thru`; §3, 1 |
| `Stage` | `Hist`, `HistX` | no | ∗9·21 |
| `Stage` | `Prac` | no | (∃x, y) : A(x, y) ∨ ∼A(x, y) (`under2_stage`); also ∗9·1 at (∃y).A(x, y) (`prac_stage`, CC-152) |
| `Stage` | `Trace` | yes | `stage_trace` |
| `Trace` | `Stage`, `Prac`, `HistX` | no | `three`, with three ∃ (`compare`); for `HistX` also `locked`, with one |
| `Trace` | `XTrace` | yes | `A_sub_C` |
| `XTrace` | `Trace` | **open** | §3, 2 |
| `XTrace` | `GTrace` | yes | `C_sub_E` |
| `GTrace` | `XTrace` | **open** | §3, 3 |
| `XTrace`, `GTrace` | `Hist`, `HistX`, `Stage`, `Prac` | no | the formulas that separate `Trace` |

So `Prac` and `Stage` are incomparable: each has a theorem that the other lacks. `compare` states the inclusions and the separating formulas in one theorem, for the context
of the examples. The inclusion of `HistX` in `Trace` needs "admissible". The other inclusions marked "yes" do not.

## 2. What each calculus proves

| Calculus | Admissible formulas it proves | |
|---|---|---|
| `Hist` | valid, prefix ∀…∀ or ∀…∀∃ | exact, `hist_iff` |
| `Stage` | valid, the same with up to two ∃ at the end | exact, `stage_iff` |
| `HistX` | valid, one ∃ at most, no ∀ locked under it | exact, `histX_iff` |
| `Prac` | all valid ones where, pushed in, every ∃ stands before an elementary matrix (`prac_iff`); none where the variable of an ∃ is in the scope of another quantifier (`prac_ap`) | a gap between the two |
| `Trace` | all valid ones where, pushed in, every ∃ stands before an elementary matrix (`trace_fl`); all valid ones of prefix ∀…∀∃…∃ (`trace_complete`) | lower bound |
| `XTrace` | all valid ones with no ∀ locked under an ∃, however many ∃ (`xtrace_free`) | lower bound |
| `GTrace` | what `XTrace` proves, and ∗9·11 at every admissible function; valid ones only (`gtrace_valid`) | bounds |

"Prefix" is in the order that ∗9·01 to ∗9·08 force. The first condition for `Prac` and the first for `Trace` are the same. There all of
`Prac`, `Trace`, `XTrace` and `GTrace` agree with validity (`trace_fl`).

**Why this is not obvious.** `HistX` and `Prac` have ∗9·03 to ∗9·06 with a quantified side formula, and `Trace` has not. `Trace` has ∗9·1 at
functions that they exclude. By rules, neither side contains the other. For these formulas, ∗9·1 makes up for the scope definitions. The lemma
is `reorder`, from the derivation of ∗9·31 in `Trace`: there is a z with σy ⊃ σz for every y. It is used once for each ∃, and once more
whenever a ∀ has to be opened first. An example that was out of reach before is `twice` (`twice_trace`): (∃x, y) : φx ∨ (z).∼φz .∧. ψy ∨ (z).∼ψz.

**Embeddings of derivations.** `Hist` into each of the others, `HistX` into `Prac`, `Stage` into `Trace`, `Trace` into `XTrace` and `XTrace` into `GTrace` are
embeddings rule by rule. `Prac` into `XTrace` is one if the definitions are read from left to right in admissible formulas
only (`thru`). `HistX` into `Trace`, and `trace_fl`, are not. They go through validity: they give a derivation in `Trace` for each
theorem, but do not translate the given one.

## 3. Open, with what would settle it

1. **`Prac` ⊆ `Trace`, and `Prac` ⊆ `XTrace`, for all admissible theorems of `Prac`?** Only a formula in the gap of `Prac` can be an exception: some ∃ stands over a part with a
   quantifier of its own, in which its variable does not occur. For `XTrace` only the reading of a definition from left to right in a formula that is not
   admissible stands in the way.
2. **`XTrace` ⊆ `Trace`?** Only a formula outside the two conditions for `Trace` in §2 can separate them. A candidate is `blocks`: `twice` with two variables in each
   letter. `XTrace` proves it (`blocks_xtrace`). Whether `Trace` does is not known. The method of `trace_near` may extend to it. This was not worked out.
3. **`GTrace` ⊆ `XTrace`?** Only a formula with a locked ∀ can separate them, by `xtrace_free`. The equivalent forms are in `handover/cc-124`: proof by cases on an
   elementary proposition (`case_forms`).
4. The exact strength of `Prac` in its gap, and of `Trace`, `XTrace` and `GTrace`. Whether `GTrace` proves every valid admissible formula has not been examined here.

## 4. Tried, and what did not work

No entry infers non-derivability.

- *One hypothesis for all ∃ at once.* It is `twice` itself. The hypotheses have to come one after the other, with the ∃ that they bring kept in one.
- *`twice` from ∗9·1 at one universal function with an idle variable.* No elementary function that was tried covers the case where φ is true of something and ψ of nothing.
- *The hypotheses in another order.* If the ∃ of a hypothesis comes before the next new name, it is chosen too early. This is what stands in the way of `blocks`, where
  a hypothesis has two names of its own.
- *An invariant for `Trace` that `XTrace` does not keep.* None was found: ∗9·1 at every function sets no bound to the number of ∃ or to the prefix.

## 5. Reproduction and review order

As in `handover/cc-120/REPRODUCTION-INSTRUCTIONS.md`. The checks read this directory too; none was removed or relaxed.
`VERIFIED-DECLARATIONS.csv` lists the theorems. Review the definition of `Prac` first, then `grow`, `weaken`, `trace_near`, `xtrace_free`, `compare`.
