import Lean
import Research.M3.Audit
import Research.M3.Embedding
/-
Reads the statement of every theorem of the M3 modules and prints, for each
derivability claim `RTrace G Ax p` in its conclusion, the primitive theory Ax and
the sign:   DEP|theorem|theory|+ or -|side conditions
Used by scripts/reducibility_dependencies.py. The theory is read off the
elaborated statement, not off a comment.
-/
open Lean Meta Elab Command

def theoryOf (ax : Expr) : MetaM String := do
  let f := ax.getAppFn
  if let some n := f.constName? then
    if n == ``M3.ThA then return "A"
    if n == ``M3.ThB then return "B"
    if n == ``M3.ThC then return "C"
    if n == ``M3.ThD then return "D"
    if n == ``M3.Theory then return "schematic"
    return s!"other:{n}"
  if ax.isFVar then return "any"
  if ax.isLambda then
    let b := ax.bindingBody!
    if b.isConstOf ``False then return "none"
    if (b.find? fun e => e.isConstOf ``M3.ThA).isSome then return "A+"
    return "lambda"
  return "?"

partial def claims (sign : Bool) (e : Expr) : MetaM (Array (Bool × String)) := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``M3.RTrace, #[_, ax, _]) => return #[(sign, ← theoryOf ax)]
  | (``And, #[a, b]) => return (← claims sign a) ++ (← claims sign b)
  | (``Not, #[a]) => claims (!sign) a
  | (``Exists, #[_, p]) => lambdaTelescope p fun _ b => claims sign b
  | (``Iff, _) => return #[]
  | _ =>
    if e.isForall then
      forallTelescope e fun xs b => do
        let mut out ← claims sign b
        if b.isConstOf ``False then
          for x in xs do out := out ++ (← claims (!sign) (← inferType x))
        return out
    else return #[]

run_cmd liftTermElabM do
  let env ← getEnv
  for (m, i) in env.header.moduleNames.zipIdx do
    unless (`Research.M3).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constNames do
      let some (.thmInfo t) := env.find? c | continue
      if c.isInternal then continue
      forallTelescope t.type fun xs b => do
        let cl ← claims true b
        if cl.isEmpty then return
        let mut side : Array String := #[]
        for x in xs do
          let ty ← inferType x
          if (ty.find? fun e => e.isConstOf ``M3.ThA).isSome then side := side.push "contains A"
          if (ty.find? fun e => e.isConstOf ``M3.Red).isSome then side := side.push "contains ∗12·1"
          if (ty.find? fun e => e.isConstOf ``M3.Red2).isSome then side := side.push "contains ∗12·11"
          if ty.getAppFn.isConstOf ``M3.Rep then side := side.push "ψ is represented"
          if (← claims true ty).any (·.1) then side := side.push "from derivations"
        for (s, th) in cl do
          IO.println s!"DEP|{c}|{th}|{if s then "+" else "-"}|{String.intercalate "; " side.toList}"
