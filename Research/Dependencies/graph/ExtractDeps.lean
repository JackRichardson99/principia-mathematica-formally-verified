/-
Raw dependency extraction for the cross-section graph (CC-143).

Reads the compiled `.olean` file of every module named on the command line and prints,
for each constant in it, the constants that occur in its type and in its value (for a
theorem: the elaborated proof term). Nothing is read from source text or comments.
Reading files one at a time, and not importing all modules together, means that two
modules may declare the same name; `build_graph.py` resolves a name through the import
closure of the module that uses it.

For constants outside this repository (Lean's own library) it prints the axioms they
depend on, so that `build_graph.py` can recompute every axiom report independently.

Output, one record on a line, tab-separated:
  M  module  import…
  C  module  name  kind  parent  aux|-  typeDeps  valueDeps     (space-separated names)
  X  external name  axioms

Run through `build_graph.py`, or:
  LEAN_PATH=.lake/build/lib/lean lean --run ExtractDeps.lean <olean dir> <module>…
AI-drafted research tooling, pending review. Proves nothing; no module imports it.
-/
import Lean
open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- The inductive type a constructor or recursor belongs to. -/
def parentOf : ConstantInfo → String
  | .ctorInfo c => c.induct.toString | .recInfo r => r.name.getPrefix.toString | _ => "-"

def names (e : Expr) : Array Name := e.getUsedConstants

def show' (ns : Array Name) : String :=
  if ns.isEmpty then "-" else " ".intercalate (ns.map toString).toList

unsafe def main (args : List String) : IO UInt32 := do
  let dir :: mods := args | throw <| IO.userError "usage: <olean dir> <module>…"
  initSearchPath (← findSysroot)
  let mut own : Std.HashSet Name := {}
  let mut used : Std.HashSet Name := {}
  let out ← IO.getStdout
  for m in mods do
    -- a file that begins with `module` keeps its proofs in `.olean.private`: in the plain
    -- `.olean` they would look like axioms
    let base := dir ++ "/" ++ m.replace "." "/" ++ ".olean"
    let files : Array System.FilePath := #[base, base ++ ".server", base ++ ".private"]
    let mut parts : Array System.FilePath := #[]
    for f in files do if ← f.pathExists then parts := parts.push f
    let some (data, _) := (← readModuleDataParts parts).back?
      | throw <| IO.userError s!"{m}: not compiled"
    out.putStrLn s!"M\t{m}\t{" ".intercalate (data.imports.map (·.module.toString)).toList}"
    for c in data.constants do
      let ty := names c.type
      let val := match c.value? (allowOpaque := true) with
        | some v => names v | none => #[]
      own := own.insert c.name
      for n in ty ++ val do used := used.insert n
      let aux := if c.name.isInternalDetail then "aux" else "-"
      out.putStrLn s!"C\t{m}\t{c.name}\t{kindOf c}\t{parentOf c}\t{aux}\t{show' ty}\t{show' val}"
  -- axioms of the library constants, from Lean's own environment
  enableInitializersExecution
  let env ← importModules #[{module := `Lean}] {} (loadExts := true)
  let ext := used.toArray.filter (!own.contains ·) |>.qsort (·.toString < ·.toString)
  let run : CoreM Unit := do
    for n in ext do
      if (← getEnv).contains n then
        let ax ← collectAxioms n
        IO.println s!"X\t{n}\t{show' (ax.qsort (·.toString < ·.toString))}"
      else throwError "{n}: neither in the given modules nor in Lean's library"
  let _ ← run.toIO {fileName := "extract", fileMap := default} {env}
  return 0
