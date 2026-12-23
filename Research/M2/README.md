# M2c · Real and apparent variables in Volume I

**Decision for [issue #8](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/8) · Retain the candidate for substitution on resolved syntax. Defer the choice of a historical calculus.**

Whitehead and Russell distinguish the role a letter plays in an expression from the force of an assertion containing it. A binding index can settle which occurrence belongs to which quantifier. It cannot settle whether the author was entitled to assert an arbitrary value of a function. This distinction determines where the seven [Lean results](Binding.lean) apply.

This AI-assisted reading uses the linked first-edition transcriptions of *Principia Mathematica*, I (1910). Page numbers below are printed pages. Formulas are modernized readings. No second-edition collation or independent facsimile certification is claimed. The assessment concerns the Introduction, ∗1·72 and the opening of ∗9. It leaves later chapters and the full theory of orders open.

## 1. Three questions to ask of a letter

| Question | Evidence | Consequence for Lean |
|---|---|---|
| Which occurrences depend on a binder? | [p. 17](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/39) distinguishes the scope of a variable from its range of meaningful values. Changing a bound letter consistently preserves meaning in the same context. | `resolve` and `env` record the nearest binder in an already parsed expression. `Scoped` checks index bounds. Neither determines the range of significance. |
| Which undetermined arguments may be identified? | [pp. 13](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/35)–[14](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/36) and [∗1·72, p. 101](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/123) require compatibility when combining functions on a shared argument. The elementary case concerns functions of elementary propositions and extends to several arguments. | A single free identifier in `G` has one simple type. Equal spelling alone cannot justify sharing across independently transcribed contexts. Record the argument correspondence and check compatibility first. |
| What warrants universal assertion? | [pp. 18](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/40)–[20](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/42), especially [p. 19](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/41), distinguish assertion at an undetermined argument from assertion of a quantified proposition. [pp. 137](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/159)–[138](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/160) explain ∗9·13. | `T.free` records a syntactic dependency. `Has` records typing. Neither records an assertion or its warrant. Introduce a separate judgement for derivability at an arbitrary argument. |

An apparent variable can be renamed because the proposition no longer depends on the choice of its letter. A real variable can stand for a function as well as an individual. On [p. 19](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/41) the authors require the real parameters of a defining expression to be represented in the defined symbol. A transcription should record these parameters even where a function argument appears only to show how the function is applied.

## 2. Two tests that distinguish the interpretations

### Same letter, different dependencies

Consider the modern schematic reading `(∀x. P x) ∨ Q x`. Its left argument resolves to index 0. The right occurrence remains free. Under free substitution of y for x the result is `(∀x. P x) ∨ Q y`, up to renaming. In the isolated left body, starting with scope [x], that same substitution leaves `P x` unchanged. This is the enclosing-scope defect that motivated the experiment. Compare [pp. 17](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/39)–[18](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/40).

There is a further historical step. [∗9·03–08, p. 135](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/157) and the explanation on [p. 136](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/158) give definitions under which the effective scope extends over the assertion. For ∗9·03 first choose a fresh z, then expand to `∀z. (P z ∨ Q x)`. Expanding directly to `∀x. (P x ∨ Q x)` would bind the independent x. A two-element check exposes the difference. Let P be everywhere false and Q hold only at 0. At free x = 0 the first expansion is true and the second false.

Record both printed grouping and expanded scope. In ∗9·07 and ∗9·08 the universal binder is outermost in **both** orders of the disjuncts. Test both, including the case with the existential disjunct printed first. Preserve operand order in the matrix. These are historical definitions, outside the current Lean grammar, which has application and universal binding but no dedicated disjunction, negation or existential constructors.

### A generic assertion and a true instance

The authors expressly reject the object-language reading `φ(y) → ∀x. φ(x)` of ∗9·13 on [p. 137](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/159). Let the domain be {0,1}, y = 0 and φ hold only at 0. The antecedent holds and the consequent fails. The example diagnoses the invalid implication. It leaves the printed inference intact because the premise was established only at a selected value.

For a modern reconstruction, try the following rule with an explicit context of open assumptions Γ and a typed parameter y.

```text
Γ, y : A ⊢ φ(y)       y arbitrary in A, y absent from the free parameters of Γ
──────────────────────────────────────────────────────────────────────────────
Γ ⊢ ∀x : A. φ(x)
```

The context condition is an implementation proposal for the arbitrariness requirement. The book does not print this sequent. Test the rule by blocking generalization from the open assumption φ(y) and allowing it from a uniform derivation independent of such an assumption. Do not confuse this direction with instantiation on [p. 20](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/42), or with detachment in ∗9·12. Simply wrapping a tree in `T.all` leaves free names free. A closing operation must bind the selected occurrences and preserve existing references.

## 3. Limits of the comparison

- **Elementary status.** [pp. 132](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/154)–[133](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/155) distinguish propositions containing apparent variables. `Ty.prop` alone cannot certify that the input to ∗1·72 is elementary. Add a separate eligibility check before using that principle.
- **Significance and type.** [∗9·131, ∗9·14 and ∗9·15, p. 138](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/160) addresses sameness of type, meaningful application and the passage between a significant instance and a function. `subst_preserves_typing` assumes typing evidence for both the term and replacement. It supplies neither a classification of historical types nor the converse significance claim. Compare predicates of the same simple arrow type but different proposed orders before adopting an encoding.
- **Proof level.** On [p. 135](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/157) the authors distinguish iterating a step for any assigned number of apparent variables from appealing to induction at that stage. Lean's structural induction establishes facts about our syntax. It earns no numbered PM theorem credit.
- **Implementation.** [The checked revision](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50579046420) proves agreement of two Lean operations for arbitrary finite scopes. The named Lean operation systematically freshens binders during replacement. The Python experiment freshens selectively. Its tests are separate evidence. The agreement theorem assumes a resolved lexical structure and does not verify an edition parser.

## 4. Scope of the reconstruction and review criteria

1. **Closing and opening.** Define abstraction of a free identifier under existing binders and instantiation of the new binder. Prove typing, scope preservation and an opening-after-closing law. Include a test with an enclosing reference, an intervening binder and a shadowed spelling.
2. **Expansion.** Represent both quantifiers and the connectives of ∗9·01–08. Check the two disjunction orders above, retention of independent parameters and correct shifts under nested binders. Keep a source locator for each expansion.
3. **Assertion.** Separate `Has` from derivability. Record ∗9·13 as a historical primitive inference with an explicit justification for the context restriction. If a semantic model is supplied, prove soundness there separately. A substitution lemma cannot discharge this obligation.
4. **Independent review.** Recheck dots and binder order against the page images on pp. 135–136 and the rule wording on pp. 137–138. Compare the proposed restrictions with ∗10 and the subsequent account of orders before extending the representation to ramified functions.

**Disposition.** The binding experiment supports a lexical account of resolved occurrences. Historical adequacy remains conditional on expansion, significance and assertion. No merge, final encoding choice or change to the Section A ledger follows from this assessment.

## 5. Lean implementation and limits

[SectionB.lean](SectionB.lean) imports [Binding.lean](Binding.lean). The earlier M2c assessment describes the starting point. The new layer `F` adds negation, disjunction and two distinct quantifiers over embedded terms. It assumes grouping and reference resolution are already supplied. All results concern syntax in a simple type system.

| Source or obligation | Implementation | Check |
|---|---|---|
| Binding under arbitrary nesting | `abstractF` closes a free name and shifts older references. `instantiateF` replaces index zero and lowers older references. | `open_close` recovers the original formula when reopened with the same name. `close_names` removes exactly that parameter. Both actions preserve typing and scope with the appropriate change of context. |
| [∗9·01–02, p. 135](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/157) | `d01`, `d02` exchange the quantifiers under negation. | ∗9·011 and ∗9·021 are spelling conventions for the same input trees. |
| [∗9·03–06, p. 135](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/157) | `d03`–`d06` shift the companion under the binder while retaining operand order. | The companion is restricted to binder-free syntax, including its embedded terms. This conservative restriction implements the elementary case. |
| [∗9·07–08, p. 135](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/157) and [continuation, p. 136](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/158) | `d07`, `d08` put the universal outside the existential. | The universal reference moves to index 1. The existential reference stays at 0. Previously enclosing references shift over the inserted binder. Both orders have concrete regression examples. |
| [∗9·13, pp. 137](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/159)–[138](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/160) | `Assert.pm913` requires a derivation, declared type, real occurrence and independence from all open hypotheses. | `assertion_ready` proves every assertion is typed and scoped. `typing_insufficient` rules out the converse in this fragment. `instance_only` blocks universal closure of the selected instance. `independent_example` demonstrates an admissible uniform inference. |

`Expands` records one directed step. `expansion_unique` proves that two steps from the same input have the same output. `expand_ty`, `expand_scope` and `expand_names` prove preservation of typing, scope and the exact set of free names. This is a partial relation. It does not normalize arbitrary formulas or assert semantic equivalence in every domain.

`Assert` has only hypothesis, left addition and the proposed generalization rule. Left addition supplies an example with an independent assumption. The judgement does not establish the full transfer of Section A to higher types. The stronger non-derivability examples are relative to these constructors. The independence guard on ∗9·13 applies to the entire supplied context, even unused assumptions. Narrow the context explicitly before invoking the rule if necessary.

CI compiles both modules, runs the Python regressions and requires axiom-free reports for the named results. This establishes syntactic obligations. The historical rule is a constructor, not a theorem derived from substitution. Semantic soundness, independent image collation, ramification and comparison with ∗10 remain separate questions. No numbered theorem credit is assigned.

## 6. Compatibility with the Section A calculus (CL-014)

[SectionABridge.lean](SectionABridge.lean) embeds `Principia.Formula` into the quantifier-free part of `SectionB.F`, reading schematic variable i as the free propositional name i. The embedding is injective, commutes with ∗1·01 and with simultaneous substitution (through `substAtoms`, which shifts replacements under binders), and produces well-typed closed formulas when every name is propositional. `DerivesF` restates the five primitive schemata and detachment over all of `F`. Every Section A derivation transfers, and `conservative` shows the converse for embedded formulas, even when a `DerivesF` derivation passes through quantified formulas. A modern bridge, AI-drafted: it is not a reconstruction of ∗9's extension of the elementary primitives, and `DerivesF` is not the `Assert` judgement above.

## 7. Alpha-equivalence on named syntax (CL-016)

`Research/M2/Alpha.lean` defines `Alpha l m s t` by syntax alone: a variable bound on both sides points at the same binder (`idx`), a free variable is the same name on both sides, a bound name never matches a free one, and binders carry the same type. `alpha_iff` proves that this relation holds exactly when `resolve` gives the same indexed term, so alpha-equivalence is reflexive, symmetric and transitive, and `namedSub_alpha` shows that named substitution respects it in both arguments. Two controls show that renaming a binder onto a free name, or matching a free name with a bound one, is not alpha-equivalent. This is modern metatheory, not a reading of PM; all nine declarations are axiom-free.
