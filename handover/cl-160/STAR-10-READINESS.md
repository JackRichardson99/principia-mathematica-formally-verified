# Readiness for ∗10 (CL-157)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Updates `handover/cl-145/STAR-10-READINESS.md`. No ∗10 entry is formalized
here, and no new primitive is introduced.

| Prerequisite | State now |
| --- | --- |
| Calculus decision (`Trace`, `XTrace`, `GTrace`) | open; for Codex and Jack |
| Sound interpretation | `TraceS` for `evalF`; typed semantics on `research/generalized-logic` |
| ∗9·21, ∗9·22 at compound bodies | ∗9·21 general only in `XTrace`; at names, ∗9·21 and ∗9·22 now hold for any type-correct names (CL-139, CL-153) |
| Substitution for `Trace` | elementary terms for names: proved for recorded derivations (`PredSubst.TraceW.subst`), with its semantic counterpart (`SemSubst.valid_subst`); quantified formulas: not admissible as the calculus stands |
| Context management | weakening for all six calculi; strengthening in `Trace` given a supply (CL-149) |
| Orders (∗10·5 onwards) | open (CL-042) |

**Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
quantification over functions, or orders, is wrong. The printed ∗10·5 (1910,
p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent variable is
x. No numbered proposition of ∗10 or ∗11 binds a function; the first to do so
is ∗12·1 (p. 174). The earlier wording is kept as the record. See
`handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`.

What ∗10 needs, by kind of requirement. The classification is by the
requirement, not by entry number, because the ∗10 entries were not re-read
against the page in this session.

| Requirement | Available? |
| --- | --- |
| Generalization and ∗10·1-style instantiation at names | yes (`Trace.generalize`, `Trace.pm101` in the alternative method) |
| Instantiation at elementary terms | no: ∗9·1 and ∗10·1 take names as witnesses (`SubstLevels.witness_obstruction`) |
| ∗1 to ∗5 at quantified propositions | not in `Trace` (`plain_obstruction`); in `GTrace` by `transportG` (experimental) |
| Predicate substitution in ∗9 results used by ∗10 | only once the ∗9 traces are recorded in `TraceW` |
| Higher-order semantics, ramified types | not started |

Dependencies on unresolved ∗9 results: ∗9·31 (conditional in `Trace`), the
recording of the ∗9 traces, and the `GTrace` / `XTrace` question.

Supporting lemmas added in this period that ∗10 can use without any decision:
context weakening and strengthening (`ContextMeta`, `ContextMetaX`), localized
renaming (`TraceR.rename_local`), term substitution and its semantics
(`PredSubst`, `SemSubst`), and ∗9·21 at any names (`Star9Remaining`).
