# TraceW: what the record adds, and lifting the ∗9 derivations (CL-162, CL-163)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `TraceI.lean`, `TraceIStar9.lean` (generated), `TraceIStar9Subst.lean`,
`TraceISemantics.lean`. Nothing here changes `Trace`, adds a rule to it, or
adds a historical primitive.

## What `TraceW R W` records beyond `Trace`

`TraceW R W G` (`PredSubst.lean`, CL-150) has exactly the rules of `Trace`.
Two predicates are checked at four rules and nowhere else:

| Rule | Recorded | Side condition of `TraceW.subst` it serves |
| --- | --- | --- |
| ∗9·1 (`pm91`) at name y | `W y` (witness) | σ y = free y |
| ∗9·11 (`pm911`) at names i, j | `W i`, `W j` (witnesses) | σ i = free i, σ j = free j |
| ∗10·1 (`pm101`) at name y | `W y` (witness) | σ y = free y |
| generalization over y of u | `R y u` (generalized name and premise) | σ y = free y, and no image σ z of a name z free in u, z ≠ y, mentions y |

Freshness: `Trace` itself imposes none beyond `Occurs y u` at generalization;
the record is what lets a later substitution be checked against the names the
derivation actually used.

## The relation between `TraceW` and `Trace` (strongest proved)

- `TraceW.erase`: every `TraceW R W` derivation is a `Trace` derivation.
- `TraceW.ofTrace`, `trace_iff_traceW`: with the trivial record they coincide.
- `wmono`: a larger record is always allowed.
- **`Trace.lift_finite`**: every `Trace` derivation is a `TraceW` derivation
  whose record is a finite list of names, all declared in the context. So
  `Trace` = ⋃ over finite records of `TraceW`, and the lifting is universal.
- **`record_not_determined`**: one formula, ∃x(φx ∨ ∼φx), has derivations with
  disjoint witness records {0} and {3}. The record is a property of the
  derivation, not of its conclusion.

What lifting cannot give: *which* finite record. `Trace` is a `Prop`, so no
function extracts the names a derivation used (the same limit
`TraceSoundness.lean` meets). A substitution theorem needs to know the
recorded names, so a bare existence of a record does not by itself license a
substitution.

## Automated reconstruction (CL-163): the individual-witness calculus

Instead of rebuilding the 26 proofs by hand, `TraceI` is `Trace` with every
recorded step at the individual type:

- `TraceI` ⊆ `Trace` (`TraceI.toTrace`), and `TraceI` = `TraceW` with the record
  "the name is an individual" (`traceI_iff`). It is a sub-calculus, not an
  extension.
- `scripts/tracei_star9.py` copies the ∗9 derivations of `SectionB.lean`
  (∗9·2 to ∗9·5), `Star93Pilot.lean` (∗9·3) and `Star951.lean` (∗9·51 to
  ∗9·521) into `TraceIStar9.lean`, renaming `Trace` to `TraceI`, with two
  other mechanical changes listed in the script (∗9·2 and its control fixed to
  the individual type; `open` lines made unambiguous). The original proof
  terms are untouched; the copy is a separate file.
- That the copy elaborates is the check: **every witness and generalization
  step of the ∗9 derivations is at the individual type.** This is the largest
  supported fragment needed: all 26 derived entries from ∗9·21 to ∗9·521 and
  ∗9·2 (at the individual type) are in it.
- `TraceIStar9Subst.lean` states each entry's `TraceI` derivation with the
  original `SectionB` goal (`<entry>_I`), so the copy and the original prove
  the same formula, and erases it (`<entry>_trace`). `TRACEW-CORRESPONDENCE.csv`
  lists the pairs.

A second experiment, not committed, copied the same derivations into a calculus
that is both `TraceI` and the supported `TraceS` of `Recover137.lean`. It failed
at 50 context steps whose formulas are schematic in a part (p, r, …), where the
supported-type condition cannot be computed without hypotheses on that part.
So membership of the ∗9 derivations in `TraceS`, and with it a non-vacuous
soundness theorem for them, is still open on this branch.

## Commands

```
python3 scripts/tracei_star9.py --check
lake env lean Research/M2/TraceI.lean
lake env lean Research/M2/TraceIStar9.lean
lake env lean Research/M2/TraceIStar9Subst.lean
python3 -m unittest Tests.test_tracei_matrices
```
