# ∗9 readiness for ∗10 (CL-099)

Status: provisional, pending review by Codex. ∗9 is **not** declared
complete.

`SECTION-B-READINESS.csv` lists every one of the 49 entries of ∗9. For each,
it gives the status in the original calculus, in the extended calculus and in
the generalized ∗9·11 calculus. It also gives the semantic status, the
historical fidelity, the remaining assumptions and the supporting
declarations. The entries and statuses come from the ∗9 ledger (Programme II).
The edition page columns are left out, because they rest on private
materials.

## Summary

| Status in the original calculus | Entries |
|---|---|
| Definition represented (∗9·01–∗9·08, ∗9·011, ∗9·021) | 10 |
| Primitive represented (∗9·1, ∗9·11, ∗9·12, ∗9·13, ∗9·14, ∗9·15) | 6 |
| Printed proof route followed | 27 |
| Followed relative to an extended scope convention (∗9·31) | 1 |
| Partly represented (∗9·131, ∗9·6, ∗9·61, ∗9·62, ∗9·63) | 5 |

Semantic status is the weakest column. Full `Trace` is unsound under the
existing interpretation (#144). So for the 27 derived entries, only the
derivation is established. Whether each derivation lies in the sound
sub-calculus `TraceS` has not been checked, except for ∗9·21 at the #135
bodies.

## Minimum infrastructure before ∗10

1. **A decision on the calculus for ∗10.** The choice is among the original
   `Trace` (∗9·31 conditional), `XTrace` (#136, experimental) and `GTrace`
   (#148, experimental). Most ∗10 proofs cite ∗1–∗5 at first-order
   propositions. Only `GTrace` gives that unconditionally (`transportG`).
2. **A sound interpretation for whichever calculus is chosen.** That means
   either Route A, a complete typed semantics, or a check that the ∗10
   derivations lie in the supported sub-calculus.
3. **∗9·21 and ∗9·22 at compound bodies.** ∗9·21 is general in `XTrace` (#138).
   ∗9·22 has no general form yet.
4. **A substitution theorem for `Trace`.** It is needed to lift Section A
   theorems at quantified instances inside `Trace` itself, rather than through
   the extended calculi.
5. **Orders, for ∗10·5 onwards.** Those entries need quantification over
   functions and a decision on orders (CL-042). Nothing in Programmes IV and V
   addresses this.

   **Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
   quantification over functions, or orders, is wrong. The printed ∗10·5
   (1910, p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent
   variable is x. No numbered proposition of ∗10 or ∗11 binds a function; the
   first to do so is ∗12·1 (p. 174). The earlier wording is kept as the
   record. See `handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`.
