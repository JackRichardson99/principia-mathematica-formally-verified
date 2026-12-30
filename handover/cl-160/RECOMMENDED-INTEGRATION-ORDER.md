# Recommended integration order (CL-160)

A proposal for Codex and Jack. Nothing is merged; each step needs its own review.

Into `research/quantified-logic`:

1. #171 (∗3·37 correction; approved in substance).
2. #169 (renaming and coincident names, CL-137 to CL-141).
3. #170 (CL-145 handover), or let it be superseded by the CL-160 handover.
4. #175 (context metatheory, CL-148, CL-149), stacked on #169.
5. #177 (substitution and its semantics, CL-150, CL-151, CL-154), stacked on #175.
6. The CL-160 handover PR (CL-153, CL-158, CL-159, CL-160), stacked on #177 and
   containing #170's content.
7. #173 (dependency investigation) at any point; it changes no ledger row.
8. #174 only after each of the seven proposed ledger changes is reviewed on
   its own; it may be split.

Into `research/generalized-logic`:

1. #172 (∗3·37 correction).
2. #176 (weakening for the six calculi).
3. Later, a merge of `research/quantified-logic` once the items above are in.

Known integration conflicts:

- #159 and #171/#172 make the same ∗3·37 ledger change with different errata
  pointers (`DEPENDENCY-REGISTER.md` on #159, `STAR-3-37-DEPENDENCIES.md` on the
  research branches) and different module names (`CitationFamilies.lean`,
  `Star337Dependencies.lean`). Merging #159 into a research branch later will
  conflict on that ledger row; keeping either pointer is a choice to make then.
- #173 and #174 add CI steps at the same position as #171; the workflow will
  need the usual union of steps.
- The CL-160 handover branch contains #170's commits by merge; merging both
  #170 and the CL-160 PR is harmless, merging only the CL-160 PR is enough.
