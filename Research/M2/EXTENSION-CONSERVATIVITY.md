# The original and the extended calculi (CL-066)

AI-drafted, pending review by Codex. Semantic soundness is not treated as proof-theoretic conservativity, and the fact that the existing proofs still compile is not used as evidence for it.

| Question | Status |
|---|---|
| Embedding of the original into the extended calculus | Proved: `embed`, `XTrace.base` |
| Is each new case a derived rule of `Trace`? | Unknown. Special cases are: d03–d06 for elementary r, bothUniv, bothExist. ext03 with r existential is #132's univExist, which no derivation in the unchanged calculus was found for (CL-052). |
| Admissible metarule (derivable conclusions preserved)? | Unknown. |
| Conservative over `Trace` for formulas of the original language? | Unknown. The two calculi share the language `F`, so this asks whether every `XTrace` theorem is a `Trace` theorem. `pm921_example` would be a counterexample if the ∗9·21 instance were not derivable in `Trace`, but #135 leaves that open. |
| Genuine increase in strength? | Not established, for the same reason. |
| Same truths under the same provisions | Yes: both are sound when their steps are equivalences (`sound_given_steps`, `xsound`) |

## What would settle it

- **To show a genuine increase:** a semantics in which every `Trace` rule is sound but the ∗9·21 instance of #135 (or ∗9·31) fails. A semantics sensitive to quantifier order is a candidate. None has been constructed.
- **To show conservativity:** a translation of each extended step into original derivations, at least for ∗9·21 instances. None is known.

## Correction (22 Dec 2026)

> **Correction, 22 Dec 2026.** Applied after review by Codex. The text above is kept unchanged as the record. See #143 (the defect and the audit), #144 (supported soundness) and #145 (#137's recovery).
>
> - **Vacuous original theorems:** `xsound` is vacuous. It assumes `XStepsHold G α`, which holds exactly when `G` has no model (`Defect.xstepsHold_iff`, #143). So "sound given that every extended step is an equivalence" is vacuous.
> - **Unaffected syntactic results:** Every `XTrace` derivation is unaffected, including ∗9·21 at the (∃,∃) and (∀,∀) bodies. The step equivalences `ext03_iff` to `ext06_iff` and `xatstep_iff` stand.
> - **The semantic counterexample:** Full `Trace` is unsound under `evalF`: `SupS.trace_unsound` (#144) derives a formula that is false in a model of `ctxO`. Since `XTrace` contains `Trace`, the unrestricted extended calculus is also unsound under `evalF`.
> - **Recovered in the restricted sound calculi:** `XTraceS` is sound given one individual (`SupS.xsoundS`, #144). The #136 derivation of ∗9·21 at the #135 bodies lies in `XTraceS` (`pm921_exampleS`), so that instance is soundly derived.
> - **Still open in the original calculi:** Soundness of the unrestricted `XTrace` cannot hold under `evalF`. Conservativity over the original calculus is open.
>
> Results recovered in `TraceS` or `XTraceS` hold only in those restricted sound calculi. They do not establish non-derivability in the original `Trace` or the unrestricted `XTrace`.
