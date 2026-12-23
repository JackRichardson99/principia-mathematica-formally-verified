# ∗9: four levels of generality for the 26 fixed-name entries (CL-133)

23 December 2026 · Claude (AI-assisted) · experimental, pending independent review by Codex.

Codex asked that four levels be kept apart and that renaming not be read as formula substitution. This note does that for the 26 entries that the CL-106 audit found proved only for fixed names. The per-entry record is `STAR-9-GENERALITY-LEVELS.csv`; the Lean file is `Generalize9Levels.lean`.

## The four levels

| Level | Meaning | Lean tool |
| --- | --- | --- |
| 1. Fixed names | proved for the names 0, 1, 2, 3 in any context that gives them their types | the existing traces |
| 2. Injective, type-preserving renaming | for any pairwise distinct names of the right types | `Rename9.Trace.rename` (#162) |
| 3. Admissible name substitution | for any names of the right types, distinct or not: a type-preserving map of names, which may identify two names of the same type | `Generalize9Levels.ne_of_ty`, where it suffices |
| 4. Full schema generality | any elementary proposition for a proposition name, any elementary function φx̂ for a predicate name, as PM asserts | none yet |

Levels 2 and 3 replace names by names. Neither substitutes a formula for anything. Renaming alone does not establish arbitrary formula substitution, and nothing here claims it.

## Where each entry stands

| Entries | Names | Level reached | Restricted at |
| --- | --- | --- | --- |
| ∗9·23, ∗9·24 | x : ind, f : ind → prop | 3 | 4 |
| ∗9·25, ∗9·32, ∗9·33, ∗9·34, ∗9·35, ∗9·36, ∗9·361, ∗9·37, ∗9·371 | x : ind, p : prop, f : ind → prop | 3 | 4 |
| ∗9·22 | x : ind, f, g : ind → prop | 2 | 3 (f = g) |
| ∗9·3 | x, b : ind, f : ind → prop | 2 | 3 (x = b) |
| ∗9·4, ∗9·401, ∗9·41, ∗9·411, ∗9·42, ∗9·421, ∗9·5, ∗9·501, ∗9·51, ∗9·511, ∗9·52, ∗9·521 | x : ind, p, r : prop, f : ind → prop | 2 | 3 (p = r) |
| ∗9·31 | — | none unconditionally | 1 |

So after #162 and this note: 11 entries reach level 3, 14 reach level 2, and ∗9·31 has no unconditional proof even at level 1, because its only one used #132's extended ∗9·03 and #132 is closed. None of the 26 reaches level 4.

## Why level 3 is free for 11 entries and not for 14

When every name of an entry has a different declared type, two of them can never be equal (`ne_of_ty`), so a type-preserving assignment of names is automatically injective on them. For those 11 entries the corollaries `pm923_typed` … `pm9371_typed` restate #162's results with every distinctness hypothesis dropped.

The other 14 have two names of the same type, and PM's schema includes the instance where they coincide (for ∗9·4, p ∨ (p ∨ (x).φx) ⊃ p ∨ (p ∨ (x).φx)). `Trace.rename` cannot give that instance, because it uses injectivity at exactly one rule, generalization: abstraction does not commute with a map that identifies two names. `abstract_identification_differs` shows this on p ∨ r. Whether those instances are derivable is not settled here. Each one probably has a short trace of its own, but none has been written.

## Reusable metatheorems, and what is still missing

- **Available:** `Trace.rename` (any injective, type-preserving renaming), `ne_of_ty`, and `transfer4`/`transfer4'`, which move a trace from the four-name context to any context.
- **Next, for level 3:** a renaming theorem that needs injectivity only at the names a derivation generalizes. Stating it needs a calculus that records which names are generalized, because a predicate on proofs of the `Prop`-valued `Trace` cannot tell two derivations apart.
- **For level 4, propositions:** a substitution lemma for `Trace` replacing a proposition name by a closed, quantifier-free formula that is `Ready` in the context. The side conditions ask for `Plain` operands, which such formulas meet. Generalization again needs freshness, so the lemma must rename the generalized name first, which needs a weakening and a strengthening lemma for contexts. Not proved.
- **For level 4, predicates:** the term language has no abstraction over formulas, so φx̂ can only be a name. This needs a change of syntax or an encoding, and is open.

## Axioms

`ne_of_ty` and the three abstraction lemmas use no axiom. The eleven `_typed` corollaries use `propext` and `Quot.sound`, inherited from #162. No `sorry`, no new axiom.
