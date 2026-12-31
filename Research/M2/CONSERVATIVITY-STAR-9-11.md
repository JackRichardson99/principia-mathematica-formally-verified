# Does generalized ∗9·11 add strength? (CL-096)

Status: experimental, AI-drafted, pending review by Codex.
`Conservativity911.lean`, every declaration axiom-free.

## The five calculi

| | Calculus | Embeds into |
|---|---|---|
| A | Original `Trace` | C (`A_sub_C`) |
| B | Restricted sound `TraceS` | A (`B_sub_A`), D (`B_sub_D`) |
| C | Experimental `XTrace` | E (`C_sub_E`) |
| D | Restricted sound `XTraceS` | C (`D_sub_C`), `GTraceS` (`D_sub_GS`) |
| E | Generalized ∗9·11, `GTrace` | — (`GTraceS` ⊆ E: `GS_sub_E`) |

## Results, by kind

- **Embedding.** All inclusions above are proved.
- **Exact strength (derivability).** `gtrace_iff_xc`: with a name supply, E
  derives exactly what C derives once contraction at admissible existentials,
  `(∃x)W ∨ (∃x)W . ⊃ . (∃x)W`, is added as a primitive (`XCTrace`).
  - Each `g911` instance is derived from two ∗9·1 instances, ∗1·6, ∗1·4 and
    ∗2·05, and one contraction (`to_XC`).
  - Each contraction instance is derived from `g911` (`of_XC`).
- **Fragment conservativity.** `plain_conservative`: E with ∗9·11 only at
  elementary bodies derives nothing beyond C, because C already has the
  elementary primitive.
- **Admissibility.** Not established. Whether contraction at admissible
  existentials is admissible in C, meaning that adding it derives nothing new,
  is the open question.
- **Semantic validity.** Every `g911` instance is valid (`g911_valid`). Every
  contraction instance is valid (`con_valid`, #143). This does not show
  conservativity, because C is unsound under `evalF` and validity is not
  derivability.
- **Proof-theoretic conservativity of E over C.** Open. By `gtrace_iff_xc`, it
  is the question whether C derives contraction at every admissible
  existential.
- **Strict increase.** Not shown. A proof would need a semantics in which C's
  rules are sound and some contraction instance at an existential fails.

## Separating candidates

The simplest candidate is contraction at `(∃w)A(x, w)` and at its universal
closure, the four-quantifier case of #140.

- **In C.** #140 proves it relative to the elementary primitive only
  (`con_four`), so that instance does not separate.
- **The next candidate.** The first instance not covered by the elementary
  primitive is contraction at `(∃x)W` where `W` itself has an existential, for
  example `(∃x)(∃w)A(x, w)`. Its status in C is open.

No conservativity claim rests on compilation or soundness.
