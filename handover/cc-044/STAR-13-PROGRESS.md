# ∗13, identity: pilot (CC-039)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Star13.lean`, `Star13Models.lean`. Text: Project Gutenberg 78050,
pp. 176–180; page images not inspected.

## Definition

∗13·01 defines x = y as (φ) : φ!x .⊃. φ!y. Here `identT` is that formula, with φ
of the predicative type for the type of x and y. No equality of Lean is used in
the language, and no law of identity is assumed.

**Three notions, kept apart.** *Identity* is this formula. *Indiscernibility* in
functions of order n is the same formula one or more orders up. *Being the same
individual* is a fact about a model. In the two-individual model the two
individuals are identical in PM's sense and are not the same
(`indiscernible_not_equal`).

## Results

25 numbered propositions follow the three definitions ∗13·01–·03 in the text
read; 22 are formalized. ψ is a function variable of any order.

| Needs | Entries |
|---|---|
| no axiom | ∗13·1, ·15, ·17, ·18, ·19, ·3; ∗13·101 for predicative ψ |
| theory A, no reducibility | ∗13·11, ·16, ·171, ·172, ·181, ·182, ·183 |
| ∗12·1 as proved; not derivable in A | ∗13·101, ·12, ·13, ·14, ·191, ·193, ·194, ·195, ·196 |
| not formalized | ∗13·192, ·21, ·22 |

The last column of nine is exact for individuals and ψ of order ≥ 2: a proof with
∗12·1 and a countermodel to A. At ψ of order 1 all are theorems of A.

**∗13·101** was proved along the printed route: ∗12·1 gives a predicative φ with
ψz ≡ φ!z, and the definition is applied to φ. PM remarks (p. 177) that the proof
uses the axiom. The remark is right, and more can be said:

- some axiom beyond comprehension is needed
  (`star13_101_needs_reducibility`);
- ∗12·1 is enough, and so is ∗12·11 (`star13_101`, `star13_101_binary`);
- **∗12·1 is more than is needed**: A with ∗13·101 as an axiom does not give
  ∗12·1 (`star13_101_not_reducibility`). B. Linsky (1990, p. 137) already said that
  reducibility is "possibly a stronger principle than is needed" there.

**∗13·16**, symmetry, is free of reducibility but not of comprehension: it needs
the function ∼φ, and in the baseline alone it fails
(`star13_16_needs_comprehension`).

**∗13·3** becomes a tautology once types are fixed. PM states it for what it says
about significance, and that is not captured.

## Differences from the printed proofs

∗13·12 is derived from ∗13·101 and symmetry; PM puts ∼ψ for ψ. ∗13·3 is proved as a
tautology. ∗13·196 is proved directly; PM transposes ∗13·195. The others follow
the printed citations, with propositional steps done at once.
