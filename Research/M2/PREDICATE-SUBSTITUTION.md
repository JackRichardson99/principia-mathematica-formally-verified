# Substitution for proposition and predicate names: five levels (CL-140)

Experimental, AI-drafted, pending independent review by Codex.

Principia states the ∗9 propositions with real variables (p, φ) that may take
any value of the right type. The M2 traces are about names. This table says how
far the substitution of values for names is established in `Trace`.

| Level | What is put for a name | Status | Lean evidence |
| --- | --- | --- | --- |
| 1 | another name of the same type, injectively | established | `Rename9.Trace.rename` (#162) |
| 1′ | another name of the same type, names may coincide | established, given a supply of fresh names of each type in the target context | `RenameGen.Trace.rename_any`; `RenameGen.TraceR.rename` without supply for recorded derivations |
| 2 | an elementary proposition (a compound term of type prop, e.g. f x) for a proposition name | not established | first obstacle: `SubstLevels.witness_obstruction` (term witnesses at `pm91`, `pm101`) |
| 3 | a compound predicate term for a predicate name | not established | the same obstacle; and a predicate term other than a name is an application of a higher-type name |
| 4 | a quantifier-free formula for a proposition name | not established | needs formula-level substitution for an atom; the propositional rules then still apply (`Plain` is kept), but the typing, scope and expansion side conditions have no substitution lemma yet |
| 5 | any formula, quantified ones included, for a proposition name, or a propositional function for a predicate name | not established, and blocked as the calculus stands | `SubstLevels.plain_obstruction` (the propositional rules take only `Plain` instances); there is no formula abstraction in the syntax for a propositional function |

What this means for ∗9: every entry proved in M2 is proved for names (level 1′
for the 14 entries in `COINCIDENT-NAME-RESULTS.csv` and the 11 `_typed`
corollaries of `Generalize9Levels`), not for arbitrary values of its real variables. Principia's own
reading (∗9 as propositions about arbitrary φ, p) is therefore not yet matched.

Routes that might remove the obstacles (none tried here):

- a derived rule ∗9·1 for term witnesses, proved from the existing rules;
- a recorded companion in the style of `TraceR` that records witnesses, so a
  substitution theorem can require that substituted names are never witnesses;
- for level 5, admitting quantified instances of the propositional rules
  would change the calculus, which needs a decision by Codex and Jack and is
  not proposed here.
