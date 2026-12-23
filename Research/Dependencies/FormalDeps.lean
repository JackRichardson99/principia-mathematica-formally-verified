/-
Formal dependency graph of the Section A theorems (CL-010), read from the elaborated
proof terms in Solution.lean rather than from the source text.

For each numbered theorem PM_x_y, `direct_refs` lists the numbered theorems,
primitive schemata (∗1·2–∗1·6), named helpers (`rule:<name>`) and the substitution
metatheorem (`subst`) that occur in its proof term. `expanded_refs` follows every
named helper down to numbered theorems and primitives, the convention of
scripts/lean_refs.py. Definitions (∗2·33, ∗3·01, ∗3·02, ∗4·01, ∗4·02, ∗4·34),
implication (∗1·01) and detachment (∗1·11) are left out.

Run: FORMAL_DEPS_OUT=<file> lake env lean Research/Dependencies/FormalDeps.lean
AI-drafted research tooling, pending review. Not part of the Lean modules.
-/
import Lean
import Solution
open Lean Meta

/-- Numbered PM constant names look like `Principia.PM_<chapter>_<number>`. -/
def pmId? (n : Name) : Option String :=
  match n with
  | .str (.str .anonymous "Principia") s =>
    if s.startsWith "PM_" then
      match ((s.drop 3).toString).splitOn "_" with
      | [a, b] => some s!"∗{a}·{b}"
      | _ => none
    else none
  | _ => none

def primitive? (n : Name) : Option String :=
  if n == ``Principia.Derives.taut then some "∗1·2"
  else if n == ``Principia.Derives.add then some "∗1·3"
  else if n == ``Principia.Derives.perm then some "∗1·4"
  else if n == ``Principia.Derives.assoc then some "∗1·5"
  else if n == ``Principia.Derives.sum then some "∗1·6"
  else none

/-- Definitions are left out, as in the chapter reports and lean_refs.py. -/
def definitions : List String := ["∗2·33", "∗3·01", "∗3·02", "∗4·01", "∗4·02", "∗4·34"]

/-- Formal references of `n`: numbered theorems and primitives reached through its proof
term, following helpers and auxiliary declarations that are not themselves numbered. -/
partial def refs (env : Environment) (n : Name) (seen : IO.Ref NameSet) (follow : Bool) : IO (List String) := do
  let some ci := env.find? n | return []
  let some v := ci.value? (allowOpaque := true) | return []
  let mut out : List String := []
  for c in v.getUsedConstants do
    if (← seen.get).contains c then continue
    seen.modify (·.insert c)
    if let some id := pmId? c then
      unless definitions.contains id do out := id :: out
    else if let some id := primitive? c then
      out := id :: out
    else if c == ``Principia.instantiate then
      out := "subst" :: out
    else if c.isInternal || (c.getPrefix == n && !(`Principia.Rule).isPrefixOf c) then
      -- auxiliary proofs and matchers generated for this declaration: always follow
      out := out ++ (← refs env c seen follow)
    else if (`Principia).isPrefixOf c && !(c == ``Principia.Derives.mp) && c != ``Principia.Formula
        && c != ``Principia.Derives && !(`Principia.Formula).isPrefixOf c && c != ``Principia.imp then
      -- named helpers (Principia.Rule and others): follow, or record as a leaf
      if follow then
        out := out ++ (← refs env c seen follow)
      else
        out := s!"rule:{c.componentsRev.head!}" :: out
  return out

run_meta do
  let env ← getEnv
  let names := env.constants.toList.map (·.1) |>.filter (fun n => (pmId? n).isSome)
  let names := names.toArray.qsort (fun a b => a.toString < b.toString)
  let mut lines : Array String := #["lean_name,pm_id,direct_refs,expanded_refs"]
  for n in names do
    let some ci := env.find? n | continue
    unless (match ci with | .thmInfo _ => true | _ => false) do continue
    let mut cols : Array String := #[]
    for follow in [false, true] do
      let seen ← IO.mkRef ({} : NameSet)
      seen.modify (·.insert n)
      let rs ← refs env n seen follow
      cols := cols.push (" ".intercalate (rs.eraseDups.toArray.qsort (· < ·)).toList)
    lines := lines.push s!"{n.componentsRev.head!},{(pmId? n).get!},{cols[0]!},{cols[1]!}"
  let out := (← IO.getEnv "FORMAL_DEPS_OUT").getD "formal-dependencies.csv"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
  logInfo m!"wrote {lines.size - 1} theorems to {out}"
