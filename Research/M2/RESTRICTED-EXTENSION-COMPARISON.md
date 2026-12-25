# Restricted extension: is universal-before-existential extraction enough? (CL-072)

Status: experimental, AI-drafted, pending independent review by Codex. No
calculus here is proposed for the authoritative development.

File: `Research/M2/RestrictedExtension.lean` (namespace `M2.SectionB.RX`),
stacked on #138. All 17 checked declarations are axiom-free.

## The three calculi

| | Name | Moves at a disjunction beyond the original ∗9·03–∗9·08 |
|---|---|---|
| A | original `Trace` | none: ∗9·03–∗9·06 only with an elementary other operand; ∗9·07, ∗9·08 for a mixed pair, universal outside |
| B | restricted `RTrace` | a universal may be taken past **any** operand; an existential may be taken past an operand only if that operand has **no universal at its top level** |
| C | general `XTrace` (#136) | either quantifier past any operand |

The restriction in B is not chosen to make a comparison come out well. It is
the order the original definitions already impose: ∗9·07 and ∗9·08 put the
universal outside the existential, and the original `bothExist` case takes an
existential past an existential. B lets the same order apply when the other
operand is not elementary. "Top level" means not under another quantifier, with
negations driven inward by ∗9·01 and ∗9·02 (`topU true r`). The condition looks
only at the operand, not at the surrounding context, so a step and its copy
under a negation are allowed together.

Formally: `RStep` lists B's moves, `RStep.toX` embeds B in C, and B contains
A's steps through `RStep.base`. `RTrace` is the original `Trace` closed under
`RStep`, and `RTrace.toX` embeds it in `XTrace`.

## Results

| Question | A | B | C |
|---|---|---|---|
| ∗2·1 at every admissible formula | open | **proved**, `id_general_R` | proved, `id_general` (#138) |
| ∗9·21 at the #135 bodies `(∃w)φ(x,w)`, `(∃w)ψ(x,w)` | the #129 route is blocked (#135) | **proved**, `pm921_obstruction_R` | proved (#136) |
| ∗9·21, any admissible bodies | open | proved when ψ has no quantifier and φ no top-level universal (`pm921_R`); open in general | proved, `pm921_general` (#138) |

1. **∗2·1 in B.** Head extraction can always respect the restriction
   (`extractR`). At a disjunction whose two sides both have quantifiers, it
   first brings both heads out. A universal head then crosses freely, and an
   existential head crosses only another existential. The rest of the
   induction is the one in #138, with every rule original apart from the
   extraction.
2. **The #135 bodies in B.** The #136 chain leaves B at its second move
   (`chainX_step2_outside`): inside the antecedent it takes `(∃r)ψ` past
   `(s)∼φ`. An 18-move chain inside B (`chainR`) reaches the prefix
   `(x″)(∃x′)(s′)(∃x)(∃s)(r)(∃r″)`. That prenex form is derived in the
   **original** `Trace` (`PR_traced`) from ∗2·1 at the elementary instance
   `∼φ(a, b) ∨ ψ(a, c)`, by ∗9·1 four times and ∗9·13 three times. So the
   only non-original steps are four restricted extraction moves.
   - Why this order works and #135's did not: each existential must be
     witnessed by a universal bound outside it. The witness of `s` is `s′`, and
     the witness of `r″` is `r`. B's universal-first order puts `s′` before `s`
     and `r` before `r″`. In the prefix that #135 reaches in the original
     calculus, no choice of witnesses gives a valid instance (`instance_invalid`
     there); I have not traced which of these two constraints that prefix breaks.
3. **The general route in B.** The seven moves of `chain921` are moves of B
   exactly when ψ has no quantifier and φ has no universal at its top level
   (`chain921_R`, with the prenex derivation `prenex921_R`). At the #135 bodies
   ψ has a quantifier, so the general route leaves B there
   (`r_obstruction_route_outside`). That is why item 2 needs a different chain.
   - Tests: `r_elementary` and `r_single`.

## Is free order necessary?

Not shown. On present evidence:

- No formula is known that C derives and B does not. B already has general
  ∗2·1, the #135 bodies and a class of general bodies.
- The general ∗9·21 proof in C uses the free order essentially at three moves
  (moves 5–7 of `chain921`, listed in `GENERAL-EXTRACTION.md`).
- **The remaining obligation.** For arbitrary admissible φ, ψ, either
  - find a B-chain from ∗9·21 to a prefix whose matched instance is derivable,
    as `chainR` does for the #135 bodies; or
  - show that no such chain exists for some bodies, and then that ∗9·21 is
    not derivable in B by any route.
- **A candidate method for the first option.** `chainR` suggests one: extract
  universals greedily, and take an existential only once its witness universal
  is bound. This needs a general argument that the order constraints (nesting,
  plus "witness before the witnessed") never form a cycle under B's rule. I have
  not proved that.
- Separating B from C would need a non-derivability proof, which is harder still.

## What this does not say

- Nothing here is about A. Item 2 does not show that ∗9·21 is derivable in the
  original calculus: `chainR` uses four restricted moves that A lacks.
- B's restriction is a modern reading of the order in ∗9·07 and ∗9·08. Whether
  Whitehead and Russell would have accepted B's moves is a historical question
  for CL-077, not settled by soundness.
- Semantic soundness of B follows from that of C (`RTrace.toX` and `xsound`).
  That is not conservativity (CL-076).

## Correction (22 Dec 2026)

> **Correction, 22 Dec 2026.** Applied after review by Codex. The text above is kept unchanged as the record. See #143 (the defect and the audit), #144 (supported soundness) and #145 (#137's recovery).
>
> - **Vacuous original theorems:** "Semantic soundness of B follows from that of C (`RTrace.toX` and `xsound`)" is vacuous, because `xsound` is (#143).
> - **Unaffected syntactic results:** Every `RTrace` derivation and the comparison of derivability are unaffected.
> - **The semantic counterexample:** Full `Trace` is unsound under `evalF`: `SupS.trace_unsound` (#144) derives a formula that is false in a model of `ctxO`.
> - **Recovered in the restricted sound calculi:** No soundness theorem with satisfiable hypotheses is available for B itself. Derivations of B that also lie in `XTraceS` are sound by `SupS.xsoundS` (#144).
> - **Still open in the original calculi:** Soundness of the restricted extension B as a whole is open.
>
> Results recovered in `TraceS` or `XTraceS` hold only in those restricted sound calculi. They do not establish non-derivability in the original `Trace` or the unrestricted `XTrace`.
