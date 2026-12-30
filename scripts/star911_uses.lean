/-
CC-130 · Every use of ∗9·11 in the research modules, from the compiled proofs.
Run from the repository root, after scripts/check_cc012.py has compiled the modules:

  lake env lean --run scripts/star911_uses.lean > handover/cc-152-2/STAR-911-USES.csv

One row for each declaration whose statement or proof contains a constructor named `pm911`
(∗9·11 at an elementary function, by `Fits911.elementary`) or `g911` (at any admissible one, except in
`GTraceP`, whose `g911` asks for an elementary one). The `pm911` of `Hist911`, `Rep` and `Own` is a general one too.
The tables of the earlier rounds, in handover/cc-135, handover/cc-135-2 and handover/cc-151, are kept: all their rows are in the new one.
`transitive` marks the propositions of ∗9, ∗10 and ∗11 in `S9Q`, `S10`, `S10E`, `S11` and `TRules`
that reach a `g911` through other declarations. The modules read are those whose compiled files exist.
-/
import Lean
open Lean

def last (n : Name) : String := match n with | .str _ s => s | _ => ""

def general (u : Name) : Bool :=
  (last u == "g911" && last u.getPrefix != "GTraceP") || (last u == "pm911" && ["Hist911", "Rep", "Own"].contains (last u.getPrefix))

def modules : IO (Array Name) := do
  let mut out := #[]
  for d in ["M2", "M3"] do
    for f in ← (System.FilePath.mk "Research" / d).readDir do
      if f.path.extension == some "lean" then
        if ← (System.FilePath.mk s!".lake/build/lib/lean/Research/{d}/{f.path.fileStem.get!}.olean").pathExists then
          out := out.push (`Research ++ .mkSimple d ++ .mkSimple f.path.fileStem.get!)
  return out.qsort Name.lt

partial def reaches (env : Environment) (n : Name) : StateM (NameMap Bool) Bool := do
  if let some b := (← get).find? n then return b
  modify (·.insert n false)
  let some c := env.find? n | return false
  if general n && c matches .ctorInfo _ then modify (·.insert n true); return true
  -- an inductive type mentions its constructors only by name: it does not use them
  let used := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  for m in used do
    if ← reaches env m then modify (·.insert n true); return true
  return false

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let mut rows : Array String := #[]
  -- one module at a time: some of them declare the same auxiliary name and cannot be loaded together
  for m in ← modules do
    let env ← importModules #[{ module := m }] {}
    let mut memo : NameMap Bool := {}
    let some i := env.getModuleIdx? m | continue
    for n in env.header.moduleData[i.toNat]!.constNames do
      let some c := env.find? n | continue
      if n.isInternalDetail then continue
      if ["rec", "recOn", "casesOn", "below", "brecOn", "noConfusion", "noConfusionType", "ctorIdx"].contains (last n) then continue
      if c matches .ctorInfo _ then continue
      let used := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for u in used.toList.eraseDups do
        if (last u == "pm911" || last u == "g911") && (env.find? u matches some (.ctorInfo _)) then
          rows := rows.push s!"direct,{n},{m},{u},{if general u then "any admissible function" else "elementary function"}"
      if c matches .thmInfo _ then
        if [`M2.SectionB.S9Q, `M2.SectionB.S10, `M2.SectionB.S10E, `M2.SectionB.S11, `M2.SectionB.S11B, `M2.SectionB.TRules].contains n.getPrefix then
          let (b, s) := (reaches env n).run memo
          memo := s
          if b then rows := rows.push s!"transitive,{n},{m},g911,any admissible function"
    env.freeRegions
  IO.println "use,declaration,module,constructor,function"
  for r in rows.qsort (· < ·) do IO.println r
