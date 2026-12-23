# Transport of the Section A derivations to quantified formulas (CL-075)

Status: experimental, AI-drafted, pending independent review by Codex. All of
it is in the extended calculus `XTrace`.

File: `Research/M2/SectionATransport.lean` (namespace
`M2.SectionB.Transport`), stacked on #141. It imports `Solution`, the
formalized Section A, so its theorems are used as they stand there. All 9
checked declarations are axiom-free.

## Results

| Theorem | Statement | Hypothesis |
|---|---|---|
| `transport` | every `Principia.Derives` derivation holds at every assignment of admissible formulas to its letters | ∗1·2 at admissible formulas |
| `transport_911` | the same | ∗9·11 at existential bodies (through `con_general`, #140) |
| `transport0` | the same, for derivations that do not use ∗1·2 | none |
| `syll_quantified` | ∗2·05 at three quantified formulas | none |
| `pm208_quantified`, `pm205_quantified` | ∗2·08 and ∗2·05 from Solution.lean's own proofs | ∗9·11 at existential bodies |

`instA` replaces each Section A letter by an M2 formula. The proof of
`transport` follows the derivation:

- each primitive instance comes from the generalized primitive (#141);
- ∗1·2 comes from the hypothesis;
- detachment is detachment.

So `transport_911` applies to every theorem of Solution.lean (∗1–∗5),
relative to one statement.

## What the transport needs and does not need

- It needs admissibility of the substituted formulas: typed and closed, no
  term-level quantifier in an atom, no vacuous quantifier, individual
  quantifiers only, and a fresh-name supply.
- It does not need anything about the derivation beyond its rules, so no
  theorem has to be reproved.
- The one open statement is ∗9·11 at a non-elementary body (CL-073, CL-074).
  Every Section A derivation that avoids ∗1·2 transports with no hypothesis.
  `Derives0` is that calculus, and `Derives0.toDerives` embeds it in Section
  A. Whether a given theorem of ∗2–∗5 has a derivation without ∗1·2 is not
  decided here: `Derives` is a `Prop`, so the derivations in Solution.lean
  cannot be inspected from Lean.

## Historical qualification

`transport` is induction on derivations, a modern metatheoretic argument.
Whitehead and Russell do not argue this way. In ∗9 (1910 pp. 134–135) they say
that the propositions of ∗1–∗5 are to be "proved for propositions of any
order" by repeating the proofs, and on p. 135 they decline mathematical
induction in favour of proceeding step by step. The present result says that,
in this reconstruction, the repetition succeeds uniformly, relative to ∗9·11
at higher-order bodies. It does not say that the authors had this argument
(CL-077).
