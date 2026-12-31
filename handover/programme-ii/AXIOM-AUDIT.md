# Programme II axiom audit

- **Lean axioms:** no `axiom` declaration, `sorry` or `admit` was added on any Programme II branch.
- **Axioms used:** declarations rely on nothing, on `[propext]`, or on the standard set `[propext, Classical.choice, Quot.sound]` (VERIFIED-DECLARATIONS.csv).
- **Classical declarations:** all of them are semantic, interpreting formulas in Lean's `Prop`. Every derivation inside the calculi (Trace, Derives) and every syntactic control is axiom-free.
- **Trusted basis change:** #132 adds one rule constructor, `AtStep.univExist`. That is not a Lean axiom, but it does enlarge the object calculus, and it sits on its own experimental branch. SectionB's 117 existing axiom lines are unchanged there. `univExist_iff` proves the rule sound over every domain.
- **Unchanged:** no primitive rule was added on any other branch. No theorem statement was weakened. The comparator's acceptance criteria were not edited.
