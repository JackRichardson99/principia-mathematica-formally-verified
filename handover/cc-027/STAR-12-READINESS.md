# Readiness for ∗12 (CC-024)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Text read in the Project Gutenberg transcription, pp. 168–175. Codex has
confirmed ∗12·1 and ∗12·11 as primitive propositions on the page image, p. 174.

**Neither axiom has been added to any calculus.** Both can now be stated. They
should be adopted only by a decision of Codex and Jack.

## What PM states

> ∗12·1.  ⊢ : (∃f) : φx .≡ₓ. f!x  Pp
>
> ∗12·11. ⊢ : (∃f) : φ(x, y) .≡ₓ,ᵧ. f!(x, y)  Pp

- PM calls the first the *axiom of classes* or *axiom of reducibility*, and the
  second the *axiom of relations* or again of reducibility (p. 174).
- φ is "a function, of any order, of an argument x, which may itself be either
  an individual or a function of any order". The mark ! says that f is a matrix,
  that is, predicative.
- Forms for three or more variables "are not indispensable" and are not made.
- ∗12·1 is needed for classes (∗20) and for identity, in the proof of ∗13·101;
  ∗12·11 for relations (∗21) (p. 175).
- PM never quantifies over a function whose order is unassigned (p. 173).

## Designation and interpretation

**Historical.** Both are "Pp": PM asserts them without proof. The reason it
gives is that mathematics needs some way to lower the order of a function
without changing which values are true (p. 173).

**Modern.** Read semantically, ∗12·1 is a closure condition: the predicative
functions already include, up to coextension, everything of higher order. It is
true in full function spaces for the trivial reason that they ignore order. It
is false in the model K of `COMPREHENSION-SPECIFICATION.md`. So it is a
substantive assumption once orders are respected, and the full semantics must
not be cited as a justification of it.

Calling it a comprehension principle is a modern description, not PM's.

## What a faithful statement needs

| Need | Status |
|---|---|
| Function variables of a declared order | `RCtx`, `RTy` |
| φ of any order | one statement for each level n; `pm121`, `pm1211` |
| f predicative | the level is one above the highest argument; `pred_one`, `pred_two` |
| Quantifier over predicative functions | `bind` at that type |
| Two arguments | `two a b n`; `pm1211_typed` |
| Arguments that are functions | any well-formed argument type |
| One assertion for all orders and types | **missing**: typical ambiguity |

`pm121_typed` and `pm1211_typed` show that the statements are well formed at
every level.

## Where the content lies

- φ predicative: ∗12·1 follows from instantiation alone, φ being its own witness
  (`pm121_level_one_base`).
- φ of level 2: not derivable from restricted comprehension (`pm121_level_two`).

## No circular route

- `ImpredComp` (principle D) implies the reducibility of every expression. It is
  not used to derive ∗12·1; that would assume the conclusion.
- Restricted comprehension does not derive it, by proof and not for want of a
  derivation.

## Decisions needed before ∗12

1. Whether the prototype's language becomes the language of ∗12 onwards.
2. Exact or cumulative levels (`RAMIFIED-ORDER-PROTOTYPE.md`).
3. ∗12·1 at function variables only, or at expressions as well. At variables,
   expressions of higher order also need principle B.
4. How to record a "Pp" that holds for all orders: a schema over levels, or a
   form of typical ambiguity.
