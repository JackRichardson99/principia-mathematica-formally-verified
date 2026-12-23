# Witness freshening and predicate substitution (CL-166, CL-167)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `TraceI.lean`, `TraceIStar9Subst.lean`.

## Freshening theorems

- **`TraceI.freshen`**: if the context has unboundedly many individuals
  (`Supply G .ind`), every `TraceI` derivation has a recorded derivation of the
  same formula whose generalized names are all at least a given N.
- **`wfreshen`** (any recorded derivation): with a supply of every declared
  type, every `TraceW R W` derivation has one of the same formula whose
  generalized names are all at least N and whose witnesses are the old
  witnesses or names at least N.

Both are proved by the `Trace.rename_any` construction (CL-138): at each
generalization the generalized name is sent to a fresh name of its type beyond
every name free in the renamed premise, and the conclusion is unchanged because
the bound name is abstracted (de Bruijn indices make the two abstractions
equal).

## What freshening discharges

`TraceW.subst` has two side conditions. Freshening discharges the
generalization one completely:

- **`TraceI.subst_fresh`**: with a supply of individuals, every admissible
  elementary substitution that keeps the individual names, and moves names
  whose images mention only names below some bound, carries a `TraceI`
  derivation to a `Trace` derivation. No capture condition remains.
- **`wsubst_fresh`**: for any recorded derivation, with a supply of every type,
  only "keep the recorded witnesses, and every name at or beyond the bound"
  remains.

What freshening does not discharge: the witness condition. A witness free in
the conclusion cannot be renamed without changing the conclusion, and an
elementary term in place of a witness is not an instance of ∗9·1 or ∗10·1,
which take names (`SubstLevels.witness_obstruction`). For the ∗9 derivations
the witnesses are all individuals (CL-163), so the condition is "keep the
individual names".

Without a supply, `TraceI.subst` needs no record and no supply but keeps the
capture condition: no image of a moved name mentions an individual of the
source context. In the four-name source contexts of the ∗9 entries the only
individual is x (and b for ∗9·3), so the condition reads "no image mentions
x". `PredSubst.Examples.capture_breaks` shows that it cannot be dropped.

## Admissible predicate expressions, per entry

`PREDICATE-SUBSTITUTION-MATRIX.csv` has one row for each of the 26 derived
entries ∗9·21 to ∗9·521: the theorem, the moved names (p, f, g, r), the kept
names (x; for ∗9·3 x and b), the admissible images, and the checks.

- **Elementary replacements**: any elementary closed term of the name's type
  in the target context: a predicate name, or a relation applied to names
  (R(c, ·) for f), or an elementary proposition (S(c), q) for p and r. Names may
  be identified (f and g both R(c, ·): `pilot921_coincident`).
- **Compound and quantified replacements**: not covered. Putting a compound
  formula for a predicate name is a substitution of formulas for atoms, not of
  terms for names, and `sb` does not express it. ∗9·2 is the exception: its
  statement is already schematic in the body, for every body whose instance is
  elementary (compound, unquantified).
- **Checks**: capture (the condition above); lifting (`sb_lift`, `sb_shift`,
  `sb_insertOuter`, `sb_instantiate`); type changes (`Admissible.typed`: each
  image has the name's type); repeated substitution (`sb σ` is simultaneous,
  images are not substituted again; doing two substitutions in turn is their
  composition, `sb_comp_act`).

## Pilots (CL-164)

In a target context with x, b, c individuals, R a relation, S a predicate, q a
proposition (`Subst9.Pilot`):

| Kind | Entry | Instance |
| --- | --- | --- |
| Elementary statement | ∗9·23 | (x).R(c, x) ⊃ (x).R(c, x) |
| Existential witness | ∗9·24 | (∃x).R(c, x) ⊃ (∃x).R(c, x) |
| Universal generalization | ∗9·21 | (x)(R(c, x) ⊃ S x) ⊃ ((x)R(c, x) ⊃ (x)S x) |
| Coincident names | ∗9·21 | f and g both R(c, ·) |
| Mixed quantified expression | ∗9·5, ∗9·501 | p ↦ S(c), f ↦ R(c, ·), r ↦ q |
| Nested quantifiers in the proof | ∗9·3 | (x)R(c, x) ∨ (x)R(c, x) ⊃ (x)R(c, x), through (x)(y)(φx ∨ φy) |

Restriction recorded for every pilot: x (and b) kept, and no image mentions
them.
