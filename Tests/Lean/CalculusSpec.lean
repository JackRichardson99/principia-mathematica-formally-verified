/-
Proposed specification of the shared Section A calculus (review item H2).

This file states, independently of `Calculus.lean`, what the primitive syntax and
the five primitive schemata are meant to be. `scripts/check_calculus_spec.sh` runs it
separately against `Calculus`, `Challenge` and `Solution`, prepending `import Lean` and
one module import. Every check is its own command, so a single change produces a
single named error.

Status: proposed, AI-drafted, pending independent human approval against Vol. I
pp. 95–102 (1910). Agreement of a module with this file is not historical evidence.
It shows only that the module has not drifted from the approved text.

What it fixes:
- `Formula` has exactly the constructors var, neg, disj with the stated types.
- `imp p q` unfolds to `disj (neg p) q` (∗1·01, p. 98).
- `substF` satisfies its three defining equations definitionally (p. 102), which
  fixes it as a function on every formula by structural induction.
- `Derives` is a `Prop`-valued inductive family with exactly six constructors,
  in this order and with these statements (∗1·2–∗1·6, pp. 100–101; ∗1·11, pp. 99–100).

What it does not fix: `holds`, comments and docstrings, binder names, the
implicitness of binders, and anything outside the Principia namespace.
-/
open Lean Elab Term Meta

/-- The stored type of `decl` must equal the elaborated `expected`, without unfolding. -/
def specType (decl : Name) (expected : Syntax) : TermElabM Unit := do
  let some info := (← getEnv).find? decl | throwError "spec: missing {decl}"
  let e ← instantiateMVars (← elabTerm expected none)
  unless info.type.eqv e do
    throwError "spec: type of {decl} differs:{indentExpr info.type}\nexpected{indentExpr e}"

/-- `ind` must be a safe, non-mutual inductive with exactly `ctors`, in order. -/
def specCtors (ind : Name) (ctors : List Name) (params indices : Nat) : MetaM Unit := do
  let some (.inductInfo i) := (← getEnv).find? ind | throwError "spec: {ind} is not an inductive type"
  unless i.ctors == ctors do
    throwError "spec: constructors of {ind} are {i.ctors}, expected {ctors}"
  unless i.numParams == params && i.numIndices == indices do
    throwError "spec: {ind} has {i.numParams} parameters and {i.numIndices} indices"
  if i.isUnsafe || i.all.length != 1 then
    throwError "spec: {ind} is unsafe or mutual"

/-- True when `stx` elaborates with no error, sorry or unassigned metavariable. -/
def elabsCleanly (stx : Syntax) : TermElabM Bool :=
  try
    withoutErrToSorry do
      let e ← elabTerm stx none
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasSorry || e.hasMVar then
        pure false
      else
        Meta.check e
        pure true
  catch _ => pure false

def specRfl (label : String) (stx : Syntax) : TermElabM Unit := do
  unless ← elabsCleanly stx do
    throwError "spec: equation {label} does not hold by rfl"

open Principia Principia.Formula

-- Elementary expressions, pp. 95–101.
run_elab specCtors ``Formula [``Formula.var, ``Formula.neg, ``Formula.disj] 0 0
run_elab specType ``Formula (← `(Type))
run_elab specType ``Formula.var (← `(Nat → Formula))
run_elab specType ``Formula.neg (← `(Formula → Formula))
run_elab specType ``Formula.disj (← `(Formula → Formula → Formula))

-- ∗1·01, p. 98.
run_elab specType ``imp (← `(Formula → Formula → Formula))
run_elab specRfl "imp" (← `(fun (p q : Formula) => (rfl : imp p q = disj (neg p) q)))

-- Simultaneous replacement, p. 102.
run_elab specType ``substF (← `((Nat → Formula) → Formula → Formula))
run_elab specRfl "substF var" (← `(fun (σ : Nat → Formula) (i : Nat) =>
  (rfl : substF σ (var i) = σ i)))
run_elab specRfl "substF neg" (← `(fun (σ : Nat → Formula) (p : Formula) =>
  (rfl : substF σ (neg p) = neg (substF σ p))))
run_elab specRfl "substF disj" (← `(fun (σ : Nat → Formula) (p q : Formula) =>
  (rfl : substF σ (disj p q) = disj (substF σ p) (substF σ q))))

-- The five primitive schemata and detachment.
run_elab specCtors ``Derives [``Derives.taut, ``Derives.add, ``Derives.perm, ``Derives.assoc, ``Derives.sum, ``Derives.mp] 0 1
run_elab specType ``Derives (← `(Formula → Prop))
-- ∗1·2, p. 100. Taut: p ∨ p .⊃. p
run_elab specType ``Derives.taut (← `(∀ p, Derives (imp (disj p p) p)))
-- ∗1·3, p. 100. Add: q .⊃. p ∨ q
run_elab specType ``Derives.add (← `(∀ p q, Derives (imp q (disj p q))))
-- ∗1·4, p. 100. Perm: p ∨ q .⊃. q ∨ p
run_elab specType ``Derives.perm (← `(∀ p q, Derives (imp (disj p q) (disj q p))))
-- ∗1·5, p. 101. Assoc: p ∨ (q ∨ r) .⊃. q ∨ (p ∨ r)
run_elab specType ``Derives.assoc (← `(∀ p q r, Derives (imp (disj p (disj q r)) (disj q (disj p r)))))
-- ∗1·6, p. 101. Sum: q ⊃ r .⊃: p ∨ q .⊃. p ∨ r
run_elab specType ``Derives.sum (← `(∀ p q r, Derives (imp (imp q r) (imp (disj p q) (disj p r)))))
-- ∗1·11, pp. 99–100, elementary case. Both occurrences of p coincide.
run_elab specType ``Derives.mp (← `(∀ {p q}, Derives (imp p q) → Derives p → Derives q))
