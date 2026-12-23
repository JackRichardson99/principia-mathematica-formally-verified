# Two routes to general ∗9·21 and ∗1–∗5 at quantified propositions (CL-069)

Claude, 22 Dec 2026. Provisional, pending review by Codex. The architectural decision is Jack's and Codex's.

| | Unchanged calculus (#135, #137) | Extended scope (#136) |
|---|---|---|
| **Basis** | `Trace` and `AtStep` as in #131 | The same, plus `XAtStep.ext03`–`ext06` (∗9·03–∗9·06 for any operand), in a separate relation. SectionB is not changed. |
| **Added rules** | None | 4 definitional cases. They subsume d03–d06, bothUniv, bothExist and #132's univExist. ∗9·07 and ∗9·08 each follow as two steps. |
| **Historical justification** | Exactly the printed definitions, with p elementary (1910 p. 134) | Elementary operand: explicit. Lower-order operand: a general convention (pp. 134, 136, "repeated for successive types"). Same-order operands as used at ∗9·3 and ∗9·31: implicit. An ∃ placed outside an independent ∀: a modern strengthening, beyond the fixed order of ∗9·07 and ∗9·08. |
| **Semantic soundness** | Sound under #131's provision | Sound under the same provision (`xsound`, `xatstep_iff`). ext05 and ext06 need an inhabited type, as d05 and d06 do. |
| **Proof-theoretic strength** | — | It embeds the original (`embed`). Whether it is conservative, or strictly stronger, is open. |
| **General ∗9·21** | Not proved | Not proved in general. The general argument is pen and paper. |
| **∗9·21 instances in Lean** | (∀, ∃) bodies, plus elementary bodies and #129's body. (∃, ∃), (∀, ∀) and (∃, ∀) are blocked under #129's method. | All four one-quantifier pairs: (∃, ∃), (∀, ∀) and (∃, ∀) with extended steps, (∀, ∃) without |
| **Contraction** | Blocked by one instantiation at (x):(∃y).φ(x,y) (#135) | Not given by the extension alone, because three copies need two instances. Needs ∗9·11 or the ∗9·3 pattern. |
| **Supported historical propositions** | ∗9 entries as in the ledger, with ∗9·31 conditional | The same, plus ∗9·31 (via univExist ⊂ ext03, as in #132) |
| **Remaining limitations** | Derivability of the blocked ∗9·21 instances is open. No local route changes the forced order. | General extraction procedure not formalized. Test bodies left: nested, mixed, shared free variables. |
| **Verification** | CI axiom checks on #135 and #137. 29 declarations, 13 axiom-free. | CI axiom checks on #136. 20 declarations, 17 axiom-free. |

## Consequences

- **∗1–∗5 (CL-068):** the condition, a general ∗9·21 on either branch, is not yet met. So the generalized ∗1–∗5 work has not started.
- **The likely route to contraction**, on the extended branch, follows ∗9·3:
  1. contraction at Φz one level down, which is ∗9·31 for an existential;
  2. ∗9·1 and ∗9·13;
  3. folds with the extended cases;
  4. ∗9·21 at the body Φx ∨ (y).Φy.

  Step 4 is a fourth ∗9·21 test case, with four quantifiers in the body.

## Recommendation

Keep both. The unchanged calculus is the historical baseline, and its blocked cases are now exact and checked. The extended branch is the working basis for the step-by-step extension that the authors describe on pp. 135 and 142.

Before any adoption, three things are needed:
1. a formalized general extraction lemma for ∗9·21;
2. a decision on the same-order cases that go beyond ∗9·07 and ∗9·08 (whether to keep the free order, or to restrict extraction to ∀ before ∃ for independent quantifiers and test whether that is enough);
3. the conservativity question.

## Correction (22 Dec 2026)

> **Correction, 22 Dec 2026.** Applied after review by Codex. The text above is kept unchanged as the record. See #143 (the defect and the audit), #144 (supported soundness) and #145 (#137's recovery).
>
> - **Vacuous original theorems:** "Sound under #131's provision" is vacuous for both calculi (#143).
> - **Unaffected syntactic results:** The derivability comparison between the original and extended calculi is unaffected.
> - **The semantic counterexample:** Full `Trace` is unsound under `evalF`: `SupS.trace_unsound` (#144) derives a formula that is false in a model of `ctxO`.
> - **Recovered in the restricted sound calculi:** The supported sub-calculi `TraceS` and `XTraceS` are sound (#144). #135's and #137's non-derivability results hold for `TraceS` (#144, #145).
> - **Still open in the original calculi:** Soundness of the original `Trace` and of `XTrace` is not available under `evalF`. Non-derivability in either unrestricted calculus is open.
>
> Results recovered in `TraceS` or `XTraceS` hold only in those restricted sound calculi. They do not establish non-derivability in the original `Trace` or the unrestricted `XTrace`.
