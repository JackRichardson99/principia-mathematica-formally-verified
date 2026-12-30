# Generalized ∗9·11 (CL-090 to CL-093)

Status: experimental, AI-drafted, pending review by Codex. Authorized by Jack
and Codex on 22 Dec 2026 as a separate experimental branch. The original
calculus (`Trace`, Section A's `Derives`) and the extended calculus (`XTrace`)
are imported and not changed. Nothing is merged.

Files: `Generalized911.lean` (calculus, contraction, transport) and
`Generalized911Soundness.lean` (soundness, models, controls).

## CL-090 · The calculus `GTrace`

`GTrace` has the five constructors of `XTrace` (`base` from `Trace`,
`context`, `detach`, `generalize`) and one more, `g911`:

> from `BodyAt G .ind W`, `Good (ex W)`, `G a = some .ind`,
> `G b = some .ind`, `a ≠ b`, `¬ Occurs a W` and `¬ Occurs b W`, derive
> `W[a] ∨ W[b] . ⊃ . (∃x).W`.

| Requirement | How it is stated | Notes |
|---|---|---|
| Admissible bodies | `W` is the body of an individual binder and `(∃x)W` is `Good` | `W` may itself contain quantifiers |
| Typing | `BodyAt G .ind W`: `W` is well typed with bound index 0 an individual | Only individuals (`IndOnly` inside `Good`) |
| Substitution | Only names `a` and `b` are substituted for the bound variable, by `instantiateF` | Never a compound term |
| Freshness | `a ≠ b`, and neither occurs in `W` | Stricter than the elementary primitive of `Trace`, which allows `a = b` and does not ask freshness |
| Occurrence | The bound variable occurs in `W` (`NonVac` inside `Good`) | |
| Logical complexity | Any finite number of quantifiers, of either kind, in any order | |
| Quantifier restrictions | Every quantifier in `W` is over individuals; no atom contains a term-level quantifier (`Adm` inside `Good`) | Same four side conditions as #138 |

### Embeddings

- **`Trace` → `GTrace`:** `GTrace.ofTrace`.
- **`XTrace` → `GTrace`:** `GTrace.ofX`.
- **`XTraceS` → `GTraceS` → `GTrace`:** `GTraceS.base` and `GTraceS.toG`.
- **`TraceS` → `GTrace`:** composed through `XTraceS.base`.
- **`RTrace` (#139):** embeds into `XTrace` by `RTrace.toX` on the #139 branch,
  and so into `GTrace`. That branch is not in this stack, so the composite is not
  compiled here.

### The change to the trusted basis

The change is exactly one inductive constructor, `GTrace.g911`, in a new
inductive type. There is no new Lean `axiom`, and no `sorry`. Every
declaration in `Generalized911.lean` is axiom-free by `#print axioms`.

## CL-091 · Soundness

- **The calculus.** `GTraceS` is `XTraceS` (#144) with `g911`.
- **`g911_valid`.** Every instance of `g911` is true in every model of the
  context. It needs no extra assumption, because each disjunct implies the
  existential by ∗9·1.
- **`gsoundS`.** `GTraceS` is sound given an inhabitant of the domain and a
  model of the context. It does not use `StepsHold` or `XStepsHold`.
- **Models (`gsoundS_nonvacuous`).** `gsoundS` is applied to two derived
  instances, in models of `ctxO`:
  - **The bodies:** a nested body `(∃w)A(x, w)`, and a mixed body
    `(y)(∃w).A(x, w) ∨ A(y, x)`.
  - **The domains:** one individual (`Unit`), two individuals (`Bool`) and
    infinitely many (`Nat`).
  - **Function types:** relation variables are interpreted as functions
    `ind → ind → prop`, which `Realizes` supports.
- **Controls.**
  - `ctxO_no_empty_model`: `ctxO` has no empty-domain model.
  - `unsound_still_excluded`: the unsupported step behind `trace_unsound` is
    still flagged.
  - `guard_function_types` (#147) still holds.
- **Regression guard.** `gsoundS` is registered in `NONVACUITY-REGISTRY.csv`
  with its certificate. `scripts/semantic_regression.py` now also catches an
  unregistered `gsoundS`.
- **Not proved.** Full `GTrace` contains `Trace`, so it is unsound under `evalF`
  (`trace_unsound`). Whether the derivations of CL-092 and CL-093 lie in
  `GTraceS` is open.

## CL-092 · Unconditional contraction

`con_generalG` and `con_allG` (axiom-free) prove ∗1·2 at every admissible
formula in `GTrace`. The only assumption is a supply of fresh individual
names.

- **Dependency on the new primitive.** `g911` is used only in `con_existG`, once
  for each existential that the extraction meets. Universal heads use ∗9·1 and
  ∗9·13 only (`con_univG`). Quantifier-free formulas use ∗1·2 itself.
- **Not circular.** `g911` is a primitive, and no proof here derives it from
  contraction. `con_generalG` does not use ∗9·21.
- **Two different claims.**
  - **Unconditional in the extended object calculus `GTrace`:** this result.
  - **Relative to the original calculus:** `con_general` (#140), which needs
    ∗9·11 as a hypothesis. It is unchanged.
  - **The link:** `relative_discharged` shows that `g911` meets that hypothesis
    in `GTrace`.
  - **What it does not show:** that contraction is derivable in `XTrace` or
    `Trace`. By #146, `XTrace` would need exactly ∗9·11 at those bodies.

## CL-093 · Section A transport

`transportG` (axiom-free) carries every Section A derivation. For any
assignment of admissible formulas to its letters, it gives a `GTrace`
derivation of the instance. It is uniform: the same construction applies to
every derivation, under the documented admissibility conditions (`Ready`,
`Good` for each letter, and a name supply).

| Class (#146) | Count | In `GTrace` |
|---|---|---|
| Proposition schemata | 188 | All transport, by `transportG` |
| The rule ∗3·03 | 1 | Transports, by `transport_pm303` |
| Contraction-free derivations | 14 | Transport with no use of `g911` (`transportC`, #146, kept as an independent result; `transportC_in_G`) |
| Shown to need ∗1·2 | 65 | Transport. Wherever an instance of ∗1·2 has an existential, the transport goes through `g911` |
| Undetermined | 109 | Transport. Their current proofs use ∗1·2, so this transport uses `con_allG` |

Each count is per Section A proposition, not per instance. Transport says
nothing new about which propositions need ∗1·2 in Section A itself.

## Open

- **Historical warrant.** Whether ∗9·11 at every body has historical warrant is
  CL-097.
- **The sound sub-calculus.** Whether the CL-092 and CL-093 derivations lie in
  `GTraceS` is open.
- **Strength.** Whether `g911` increases deductive strength over `XTrace` is
  CL-096.
