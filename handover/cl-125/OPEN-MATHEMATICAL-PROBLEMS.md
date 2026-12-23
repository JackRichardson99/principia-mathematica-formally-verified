# Open mathematical problems (CL-125)

Provisional. Each problem is stated with what is known and what would settle it.

1. **Does `XTrace` derive CR?** CR is (∃x)(y)A(x,y) ∨ (∃x)(y)A(x,y) . ⊃ . (∃x)(y)A(x,y). Equivalently: is `GTrace` conservative over `XTrace` at depth 1?
   - Known: the drinker is not a separator. A cut through excluded middle cannot work by ∗1·2-free reasoning (`em_cut_needs_taut`). Constant and instance-based liftings of M3 fail.
   - Would settle it: an `XTrace` derivation, or an interpretation that depends on prenex structure, or a linear witness semantics (CL-119).
2. **Formula substitution for proposition names in `Trace`.** Closed, quantifier-free, well-typed formulas for proposition names. This looks feasible and would make the proposition variables of the 25 name-general ∗9 entries fully schematic (CL-118).
3. **Formula abstracts for predicate names.** The syntax has no term for φx̂. This needs a change of syntax or an encoding, and blocks fully schematic ∗9 entries.
4. **Do the 25 name-general ∗9 traces lie in `TraceS`?** A yes would give evalF validity. Otherwise evalF semantics for these entries stays not established.
5. **Typed soundness without an individual.** Does `TModels G σ` alone suffice for `tsound` (CL-120)?
6. **Term-level quantifiers above individuals.** In the typed semantics, `typed_term_uninterpreted` shows these get no value.
7. **Completeness** of any of the calculi with respect to typed models.
8. **Classification without Assoc as well.** Which Section A propositions need ∗1·2 when ∗1·5 is also removed? Bernays showed ∗1·5 derivable from the others, so this changes the basis.
9. **Is `XTrace` conservative over `Trace`?**
10. **Replacement of equivalents under binders** in `XTrace`, needed for ∗10·01 and much of ∗10.
