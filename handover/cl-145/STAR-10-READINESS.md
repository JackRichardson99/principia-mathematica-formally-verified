# Readiness for ∗10 (CL-143)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
This updates the CL-099 list (`handover/programme-v/SECTION-B-READINESS.md`).
Nothing in ∗10 has been started.

| Prerequisite (CL-099) | State now | Change in CL-135 to CL-142 |
| --- | --- | --- |
| 1. A decision on the calculus for ∗10 (`Trace`, `XTrace` or `GTrace`) | open; a decision for Codex and Jack | the two research branches now separate the unchanged calculus (`research/quantified-logic`) from the experimental ones (`research/generalized-logic`) |
| 2. A sound interpretation of the chosen calculus | `TraceS` sound for `evalF`; `Trace`, `XTrace`, `GTrace` sound only in the typed semantics, on `research/generalized-logic` | none |
| 3. ∗9·21 and ∗9·22 at compound bodies | ∗9·21 general only in `XTrace`; ∗9·22 at names only | ∗9·22 now holds for any type-correct names, the two predicates identified included (CL-139) |
| 4. A substitution theorem for `Trace` | name for name: established (`Trace.rename_any`, given a supply of fresh names); terms or formulas for names: not established | CL-138, CL-140; the first obstacles are checked in Lean (`SubstLevels`) |
| 5. Orders, for ∗10·5 onwards | open (CL-042) | none |

**Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
quantification over functions, or orders, is wrong. The printed ∗10·5 (1910,
p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent variable is
x. No numbered proposition of ∗10 or ∗11 binds a function; the first to do so
is ∗12·1 (p. 174). The earlier wording is kept as the record. See
`handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`.

What ∗10 needs from M2 that already exists:

- ∗10·1, `(x).φx . ⊃ . φy`: the rule `Trace.pm101`, in the alternative method only.
- ∗10·11, generalization: the rule `Trace.generalize`, and now `TraceR` when the
  generalized names must be recorded.
- ∗10·24 and ∗10·25 exist on `research/generalized-logic` (experimental).

What ∗10 needs that does not exist:

- Prerequisite 4 beyond names. Most ∗10 proofs apply ∗1 to ∗5 at quantified
  propositions; in `Trace` the propositional rules take only quantifier-free
  instances (`SubstLevels.plain_obstruction`), so these proofs cannot be
  replayed in the unchanged calculus.
- ∗10·01, the definition of the existential as the negation of a universal
  of a negation, as a definition of its own; ∗9's definitions ∗9·01 and ∗9·02
  (`Expands.d01`, `d02`) are not the same definition. Not checked further.
- Replacement of equivalents under binders.
- A decision on orders before ∗10·5.

Proposed first step, if continued: the derived term-witness form of ∗9·1, or a
witness record in the style of `TraceR`, so that level 2 of
`PREDICATE-SUBSTITUTION.md` can be attempted.
