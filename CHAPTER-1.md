# ∗1 · Primitive ideas and propositions

**Volume I, Section A · Representation audit · 18 December 2026 · Issue [#2](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/2) · Status: dispositions proposed, awaiting review**

∗1 (pp. 95–101) has 11 numbered entries: one definition, five primitive propositions and five primitive rules. None of them is a theorem, so none earns theorem credit, and none is a comparator target. This report says how each entry is represented in [Calculus.lean](Calculus.lean), what evidence supports that representation, and what the representation leaves out.

## What was and was not checked

- **Representation.** Every Lean declaration named below is in the shared prefix `Calculus.lean`, which `verify.sh` requires to be byte-identical at the head of `Challenge.lean` and `Solution.lean`.
- **Source readings.** The statements are the ledger's `statement_pm`. The page readings for pp. 95–105 in [M1b.md](M1b.md) were made earlier against the Wikisource scan. **For this audit the page images were not reachable and were not consulted again.**
- **Machine evidence.** `Principia.sound`, `Principia.consistent` and `Principia.not_derives_var` in `Solution.lean` are checked by Lean on every run of `verify.sh`. They are not comparator targets.

## Dispositions

| Entry | Page | Kind | Printed content | Lean representation | Disposition |
| --- | ---: | --- | --- | --- | --- |
| ∗1·01 | 98 | Definition | p ⊃ q .=. ∼p ∨ q Df | `def imp (p q : Formula) : Formula := disj (neg p) q` | **Represented exactly.** Implication is an abbreviation, unfolded by definitional equality, as the printed Df licenses a change of notation only. |
| ∗1·1 | 98 | Primitive rule | Anything implied by a true elementary proposition is true | `Derives.mp : Derives (imp p q) → Derives p → Derives q` | **Represented as an inference rule.** It is a constructor of `Derives`, not a Lean axiom and not a theorem. Limitation: the model does not separate truth from assertion. It represents ∗1·1 only through the asserted form ∗1·11. |
| ∗1·11 | 99 | Primitive rule | If ⊢ φx and ⊢ φx ⊃ ψx, x a real variable, then ⊢ ψx | `Derives.mp`, with both occurrences of p matched exactly | **Represented, restricted.** The two premises must be schemata over one shared environment of numbered variables. A mismatched antecedent is rejected (Lean test in `Solution.lean` after ∗2·08). Limitation: there is no separate notion of real variable or type; see below. |
| ∗1·2 | 100 | Primitive proposition, Taut | ⊢: p ∨ p .⊃. p | `Derives.taut` | **Represented exactly**, as a schema over all formulas. |
| ∗1·3 | 100 | Primitive proposition, Add | ⊢: q .⊃. p ∨ q | `Derives.add` | **Represented exactly.** |
| ∗1·4 | 100 | Primitive proposition, Perm | ⊢: p ∨ q .⊃. q ∨ p | `Derives.perm` | **Represented exactly.** The ledger records erratum E-008 in a modern transcription, not in the 1910 print. |
| ∗1·5 | 101 | Primitive proposition, Assoc | ⊢: p ∨ (q ∨ r) .⊃. q ∨ (p ∨ r) | `Derives.assoc` | **Represented exactly.** Bernays (1926) showed it derivable from the other four; see [the research note](Research/HistoricalComparisons/bernays-1926-assoc.md). The model keeps it primitive, as printed. |
| ∗1·6 | 101 | Primitive proposition, Sum | ⊢:. q ⊃ r .⊃: p ∨ q .⊃. p ∨ r | `Derives.sum` | **Represented exactly.** |
| ∗1·7 | 101 | Primitive rule | If p is elementary, ∼p is elementary | `Formula.neg : Formula → Formula` | **Represented by construction.** Every value of `Formula` counts as elementary, so the rule holds by typing. Limitation: there is no non-elementary proposition to exclude. |
| ∗1·71 | 101 | Primitive rule | If p and q are elementary, p ∨ q is elementary | `Formula.disj : Formula → Formula → Formula` | **Represented by construction**, as for ∗1·7. |
| ∗1·72 | 101 | Primitive rule | If φp and ψp are elementary propositional functions of an elementary proposition p, φp ∨ ψp is too | Schemata over numbered variables, with `substF` and `Principia.instantiate` | **Modeled, not represented as a rule.** A formula with free numbered variables plays the role of an elementary propositional function, and `instantiate` proves that substituting formulas for its variables preserves derivability. That is the closure ∗1·72 is used for in ∗2 and ∗3·03. Limitation: there is no function application, no binding of a variable and no type of functions. |

**Summary.** Seven entries are represented exactly or as stated (∗1·01, ∗1·2–∗1·6, ∗1·11 with its restriction), one as an inference rule only through ∗1·11 (∗1·1), two by construction (∗1·7, ∗1·71) and one is modeled without a corresponding rule (∗1·72).

## Real variables and the shared environment

∗1·11 and ∗1·72 concern propositional functions of a *real* variable: an assertion ⊢ φx asserts φx for any value of x of the right type, without quantifying over x. The model has no such variable. Each `Formula` is a schema over one common environment of numbered propositional variables, `var 0`, `var 1`, …. Two premises of detachment are about the same propositions exactly when they are syntactically the same formula over that environment. This is the identification of real variables that ∗1·11 requires, imposed by syntax rather than by a type discipline.

What this covers. Every use of ∗1·11 and ∗1·72 in ∗2–∗5 combines elementary schemata over the same propositions, and `instantiate` carries a derivation to any substitution instance, which is the convention of p. 102.

What it does not cover. Propositional functions of individuals, apparent variables and the theory of types do not exist in the model. The audit makes no claim that the representation extends to ∗9 or beyond. That decision belongs to M2.

## Historical primitives and Lean axioms

The five primitive propositions and detachment are constructors of the inductive predicate `Derives`. They are not Lean `axiom` declarations, and Lean reports that every historical target depends on no axioms at all. A derivation in `Derives` therefore uses only what ∗1 asserts.

The axiom-free result could hide a mistake if the constructors asserted too much. Two checks rule that out:

- **Soundness.** `Principia.sound` proves that every derivable formula is true under every assignment of truth values `v`, read by `holds`. This uses Lean's classical logic, and its axiom report lists `propext`, `Classical.choice` and `Quot.sound`. It is a statement about the model, not part of any historical proof.
- **Non-triviality.** `Principia.consistent` shows that no formula is derivable together with its negation. `Principia.not_derives_var` shows that a bare variable is not derivable. Both follow from soundness.

Soundness shows the primitives are not too strong. It does not show they are complete, and completeness is not needed: each theorem target is proved by an explicit derivation.

## Negative cases

- A mismatched antecedent in detachment fails to type-check (`Solution.lean`, test after ∗2·08).
- A wrong substitution instance of ∗2·05 fails to type-check (same test).
- The proof of p. 104 cannot close the p. 103 target `E001_printed` (`fail_if_success` in that proof).
- A bare variable and any formula paired with its negation are not derivable (`not_derives_var`, `consistent`).
- `verify.sh` rejects a changed conclusion of the detachment control and of the last theorem target.

## Ledger

The rows for ∗1·01, ∗1·1, ∗1·11 and ∗1·2–∗1·6 move to `stated`, with the Lean representation in `lean_statement`. ∗1·7 and ∗1·71 move to `stated` with the constructor types. ∗1·72 stays `todo`, because it is modeled and has no declaration of its own. No ∗1 row is `proved` or `landed`, and the theorem count is unchanged at 189/189.

## Follow-up

- [ ] Independent review of these dispositions, especially ∗1·1 and ∗1·72.
- [ ] Re-read pp. 95–101 against the scan for the wording of ∗1·1, ∗1·11 and ∗1·72.

**AI assistance.** Claude (Claude Code) wrote this audit, `consistent` and `not_derives_var` at Jack Richardson's request. `sound` and the Lean tests were already in the repository.
