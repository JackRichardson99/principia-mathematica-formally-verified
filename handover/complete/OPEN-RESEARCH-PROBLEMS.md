# Open research problems (as of CL-110)

Updated 23 Dec for CL-101 to CL-110. Items 1, 2 (in part) and 5 are resolved;
the original CL-100 list follows, annotated.

- **Resolved by CL-102:** item 1 (typed semantics built; `Trace` sound for it),
  and the #135 part of item 2 (unconditional non-derivability).
- **Resolved by CL-104:** item 5 (34 free, 4 need ∗1·2, all Lean-checked).
- **New, CL-103:** whether `XTrace` derives contraction at (∃x)(y)A(x,y) (`CR`);
  a separating interpretation must depend on quantifier structure.
- **New, CL-105:** whether each level `GTraceL n` is strictly weaker than the
  next (at level 0 this is item 3).
- **New, CL-106, CL-107:** a formula-for-predicate substitution theorem (26
  fixed-variable ∗9 entries); replacement of equivalents under binders (∗10·01);
  `TraceS` membership of 27 ∗9 entries.
- **New, CL-109:** disposition of #132 and #145; reconciliation of the two
  Section A review stacks in `Solution.lean`.

## The CL-100 list

1. **Route A.** Build a complete typed semantics, prove full `Trace` sound for
   it, and so settle non-derivability in `Trace` (#149 gives the feasibility
   core).
2. **Non-derivability in the unrestricted calculi.** The #135 and #137
   instances, and contraction at non-elementary existentials in `XTrace`.
3. **Strength of `GTrace` over `XTrace`.** Equivalently, is contraction at
   admissible existentials derivable in `XTrace` (#149)?
4. **The sound sub-calculi.** Whether the derivations of contraction and
   transport in `GTrace` lie in `GTraceS`.
5. **The 38 undetermined Section A schemata (#150).**
6. **The four side conditions of #138.**
   - Removing the term-level quantifier restriction and the non-vacuity
     restriction.
   - Extending `id_generalT` to ∗9·21 at every type.
7. **∗9·22 at compound bodies.**
8. **A substitution theorem for `Trace`.**
9. **Orders and quantification over functions, for ∗10·5 onwards.**

   **Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
   quantification over functions, or orders, is wrong. The printed ∗10·5
   (1910, p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent
   variable is x. No numbered proposition of ∗10 or ∗11 binds a function; the
   first to do so is ∗12·1 (p. 174). The earlier wording is kept as the
   record. See `handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`.

10. **Historical questions.**
    - The edition of image Series 2.
    - Whether ∗9·11 at non-elementary bodies is an authorized extension or an
      implicit assumption (CL-097, private).
11. **Conservativity of `XTrace` over `Trace` (CL-076).**
