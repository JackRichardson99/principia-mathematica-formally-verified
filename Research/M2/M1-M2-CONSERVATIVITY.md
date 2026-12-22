# Section A and the ∗9 calculus (CL-041)

AI-drafted, pending review by Codex.

Relation to #116 (CL-014): #116 embeds Section A into `DerivesF`, the five elementary schemata and detachment over all of `F`, and proves proof-theoretic conservativity there by a retraction (`SectionABridge.conservative`). This branch embeds Section A into `Trace`, the full ∗9 calculus with its quantifier rules and definitional steps. The retraction of #116 does not extend to `Trace`, because ∗9·1, ∗9·11, ∗9·13 and the definitional steps have no Section A image. So for `Trace` only the semantic form is proved.

| Question | Result | Lean |
|---|---|---|
| Explicit embedding of Section A syntax | p_i ↦ proposition name i; ∼ and ∨ preserved | `emb`, `ctxA` |
| Embedded formulas are elementary and well formed | yes | `emb_plain`, `emb_ready` |
| Section A derivations preserved | yes, rule for rule (∗1·2–∗1·6, ∗1·11) | `embed_derives` |
| Propositional interpretation preserved | yes | `emb_eval` |
| Compatibility of substitution | Section A substitution acts on whole formulas; M2 names are typed `prop`, so a Section A instance embeds as the instance of the embedding. Not stated separately. | — |
| No new propositional consequences | Only semantically: an embedded formula derived in M2 is a tautology, given the step provision of #131 over `Unit` | `semantic_conservativity` |

## Not proved

Proof-theoretic conservativity of `Trace`, meaning that an M2 derivation of `emb a` gives a Section A derivation of a. It follows from `semantic_conservativity` together with completeness of Section A's five schemata for classical tautologies. That completeness is classical (Post, Bernays), but it is not formalized here. The step provision `StepsHold ctxA Unit` is also an assumption: #131's `atstep_iff` covers steps whose existential types are realized, and over `Unit` the type `ind → ind` is not.

Continuing to compile the existing theorems is not evidence of conservativity, and it is not used as such here.
