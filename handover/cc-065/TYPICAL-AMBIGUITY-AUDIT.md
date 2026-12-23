# Typical ambiguity and ∗10·121 (CC-059, CC-060)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `TypicalAmbiguity.lean` (unchanged), `SameType.lean`.

## 1. PM p. 172 against the theorem

> if we prove any proposition on the assumption that one of our variables is an
> individual, and another is a function of order n, the proof will still hold if,
> in place of an individual, we take a function of order m, and in place of our
> function of order n we take a function of order n + m, with corresponding
> changes for any other variables that may be involved. This results from the
> assumption that our primitive propositions are to apply to variables of any
> order.

| PM | `ambiguity` | Verdict |
|---|---|---|
| "any proposition" we prove | any formula derivable in A, B, C or D | agrees, for these theories |
| in place of an individual, a function of order m | one type τ for *all* individuals, in the whole formula and context | **narrower**: PM speaks of one of the variables |
| order n becomes n + m | every order rises by the order of τ (`ordF_raise`, `order_raise`) | agrees |
| "corresponding changes for any other variables" | `raise τ` acts on types throughout | our reading of an unspecific phrase |
| "the proof will still hold" | the derivation is translated step by step (`trace_raise`) | agrees |
| primitive propositions apply to any order | each schema is closed under raising (`comp_raise`, `comp2_raise`, `red_raise`, `red2_raise`) | the same reason |

## 2. Modern assumptions

1. **τ is well formed** (`WF τ`). PM does not ask, since it has no ill-formed types.
2. **The statement is about derivations**, in a metalanguage that quantifies over
   types and orders. The calculus has no such variables
   (`no_quantifying_over_orders`).
3. **Orders are exact.** With cumulative orders the theorem would have to be proved
   again.
4. **All axioms are schemata in types and orders.** An axiom for one type only,
   such as an axiom of infinity for individuals, would not be closed under
   raising.
5. **Reducibility is not assumed**: the theorem holds for A.
6. **Two types of individual-like variables are not separated.** A formula whose
   individuals fall into unconnected groups could be raised group by group. PM's
   wording allows it. We have not proved it.
7. **The converse is not claimed**: a theorem about functions need not come from
   one about individuals.

The propositional position is untouched: `raise` moves propositions of order n to
order n + m, as p. 172 requires for "other variables".

## 3. ∗10·121 (CC-060)

"If φx is significant, then if a is of the same type as x, φa is significant, and
vice versa." With exact types the converse fails where x is in function position:
φ̂c is significant for φ of order 1 and of order 2 (`star10_121_converse_fails`).

**Is exact matching to blame? No.**

| Typing | Converse | Lean |
|---|---|---|
| simple types, no orders | **holds** in every formula and every position | `same_type` |
| exact orders | the two types agree up to orders | `same_type_exact` |
| cumulative orders | the two types agree up to orders | `same_type_cumulative` |
| cumulative, function position | the same example fails | `cumulative_fails_too` |
| cumulative, function position | and more fails: the arguments may differ in order too, and the two types need have no common upper type | `cumulative_fails_wider` |
| exact, function position | the argument types must agree | `exact_same_arguments` |

The failure comes from putting orders into types. Cumulative typing makes it worse.
Read "type" as type *without order* and ∗10·121 is right in every case considered.
That is a possible reading of PM, not one that PM states. The cumulative
interpretation is a separate judgement (`CHas`, `CTyped`); the calculus is
unchanged.
