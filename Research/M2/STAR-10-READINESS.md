# ∗10 readiness on the generalized calculus (CL-107)

Status: experimental, AI-drafted, provisional pending independent review by
Codex. Isolated from the baseline: `Trace` and `Solution.lean` are not
changed, and nothing here relies on the soundness of an unrestricted
calculus. No ∗10 proposition is declared formalized.

## Source

∗10, "Theory of propositions containing one apparent variable", is 1910
pp. 143–157. The readings of ∗10·1, ∗10·11, ∗10·12 and the two methods below
come from the private CL-044 roadmap. That roadmap rests on a supplied
transcription and two page images, and has **not** been re-checked against
the page images for this task. The reading of ∗10·27 used here is the
standard one and must be checked against the text before any claim of
fidelity.

According to that roadmap the authors give two methods:
- **∗9 method.** ∗10·1, ∗10·11, ∗10·12, ∗10·121 and ∗10·122 restate ∗9·2,
  ∗9·13, ∗9·25, ∗9·14 and ∗9·15.
- **Alternative method.** ∗10·01 becomes a definition and ∗10·1 and ∗10·11
  become primitive. `Trace.pm101` represents ∗10·1 in this method.

## The supporting lemmas ∗10 needs

| Need | Status | Declaration |
|---|---|---|
| Section A at quantified instances (∗10 proofs cite ∗1–∗5 at first-order propositions) | **done in `GTrace`** | `liftA` |
| The same, without generalized ∗9·11, for the 119 schemata free of ∗1·2 (CL-104) | **done in `XTrace`** | `liftC` |
| ∗10·1 at every admissible body | **done in `XTrace`** (the printed-route `pm92_derived` needed an elementary instance) | `pm101_general` |
| ∗10·11 | rule | `Trace.generalize` |
| ∗10·12 at every admissible operands | **done in `XTrace`** | `pm1012_general` |
| ∗10·121, ∗10·122 | typing metatheory | `pm914_*`, `pm915_*` |
| ∗9·21 at compound bodies (the analogue of ∗10·27) | done in `XTrace` | `pm921_general`, re-exported as `pm1027_general` |
| ∗10·01 as an equivalence | **not done**: needs replacement of equivalents under a binder | — |
| Formula-for-predicate substitution (to use ∗9 results proved at fixed variables, CL-106) | **not available** | — |
| Quantification over functions (∗10·5 onwards) | **outside the current treatment** | `good_excludes_function_binders` |

**Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
quantification over functions, or orders, is wrong. The printed ∗10·5 (1910,
p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent variable is
x. No numbered proposition of ∗10 or ∗11 binds a function; the first to do so
is ∗12·1 (p. 174). The earlier wording is kept as the record. See
`handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`.

All declarations are in `Star10Readiness.lean`, namespace
`M2.SectionB.Star10`, and all are axiom-free.

## Does ∗10 exceed the current treatment?

1. **Types.** The language has binders at every simple type, and the typed
   interpretation (CL-102) gives them values. But `Good`, which every
   generalized primitive and so `liftA` requires, admits only individual
   binders. A formula that quantifies over a function is outside
   (`good_excludes_function_binders`). ∗10's propositions with apparent
   function variables need that restriction lifted, and with it a decision
   about orders, which are not modelled (CL-105).

   **Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
   quantification over functions, or orders, is wrong. The printed ∗10·5
   (1910, p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent
   variable is x. No numbered proposition of ∗10 or ∗11 binds a function; the
   first to do so is ∗12·1 (p. 174). The earlier wording is kept as the
   record. See `handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`. ∗10 has no
   apparent function variables, so that restriction does not block it.

2. **Functions and substitution.** Many ∗9 results are proved only at named
   predicate variables (26 entries, CL-106). ∗10 applies ∗9 results to
   compound φ. Without a theorem that substitutes a formula for a predicate
   variable, each use must be re-proved at its body. The general lemmas
   above (`pm101_general`, `pm1012_general`, `pm921_general`, `liftA`) avoid
   this for the earliest propositions.
3. **Scope.** The general lemmas live in `XTrace` and `GTrace`, so they depend
   on the extended scope cases and, for `liftA`, on generalized ∗9·11. `liftC`
   isolates the part that needs no generalized ∗9·11.
4. **Replacement of equivalents.** ∗10·01 in the ∗9 method, and many later
   propositions, need `p ≡ q` to give `(x).…p… ≡ (x).…q…`. No such lemma
   exists yet.

## Next steps

1. Prove replacement of equivalents under binders in `XTrace`, then ∗10·01.
2. Prove a formula-for-predicate substitution theorem, so that the fixed-variable
   ∗9 results transfer.
3. Check the ∗10 statements against the 1910 page images before formalizing
   ∗10·2–∗10·29.
