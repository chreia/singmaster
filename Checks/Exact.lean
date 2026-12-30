import Lean

/- Check isolated compiled declarations without loading project extensions. -/
open Lean System

private def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError msg

private def readEnv (dir : FilePath) (mod : Name) : IO Environment := do
  initSearchPath (← findSysroot) [dir]
  let expected ← IO.FS.realPath (modToFilePath dir mod "olean")
  ensure ((← IO.FS.realPath (← findOLean mod)) == expected) s!"Unexpected path for {mod}"
  importModules #[{module := mod}] {} (trustLevel := 0) (loadExts := false)

private def closed (e : Expr) : Bool := !(e.hasFVar || e.hasMVar || e.hasLooseBVars)

private def decl (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  ensure (c.name == n && !c.isUnsafe && !c.isPartial) s!"Invalid declaration {n}"
  ensure (closed c.type) s!"Open type {n}"
  if let some e := c.value? true then
    ensure (closed e) s!"Open body {n}"
  return c

private def origin (env : Environment) (n : Name) : IO Name := do
  let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"Missing module for {n}"
  return env.header.moduleNames[i.toNat]!

private def edges (c : ConstantInfo) : Array Name := Id.run do
  let mut ns := c.type.getUsedConstants
  if let some e := c.value? true then ns := ns ++ e.getUsedConstants
  match c with
  | .inductInfo i => ns := ns ++ i.all.toArray ++ i.ctors.toArray
  | .ctorInfo i => ns := ns.push i.induct
  | .recInfo i =>
    ns := ns ++ i.all.toArray
    for r in i.rules do ns := (ns.push r.ctor) ++ r.rhs.getUsedConstants
  | _ => pure ()
  return ns

private def closure (env : Environment) (roots : Array Name) :
    IO (Std.HashSet Name × List String) := do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms := []
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let c ← decl env n
    if let .axiomInfo _ := c then axioms := n.toString :: axioms
    todo := todo ++ edges c
  return (seen, axioms.mergeSort)

private def same (a b : ConstantInfo) : IO Unit := do
  ensure (a == b && Expr.equal a.type b.type) s!"Different declaration {a.name}"
  if let some v := a.value? true then
    ensure (Expr.equal v (b.value! true)) s!"Different body {a.name}"
  if let .recInfo ra := a then
    let .recInfo rb := b | throw <| IO.userError s!"Different recursor {a.name}"
    for x in ra.rules, y in rb.rules do
      ensure (Expr.equal x.rhs y.rhs) s!"Different rule {x.ctor}"

/-- Translate only the module component of generated binder scopes. -/
private def translateScope : Name → Name
  | .str (.str (.str p "FormalConjectures") "Wikipedia") "Singmaster" =>
      .str (translateScope p) "Singmaster"
  | .str p s => .str (translateScope p) s
  | .num p i => .num (translateScope p) i
  | .anonymous => .anonymous

private def renameBinder (n : Name) : Name :=
  if n.hasMacroScopes then translateScope n else n

private def mainBinders : Expr → Expr
  | .lam n t b i => .lam (renameBinder n) (mainBinders t) (mainBinders b) i
  | .forallE n t b i => .forallE (renameBinder n) (mainBinders t) (mainBinders b) i
  | .letE n t v b i => .letE (renameBinder n) (mainBinders t) (mainBinders v) (mainBinders b) i
  | .app f a => .app (mainBinders f) (mainBinders a)
  | .mdata m b => .mdata m (mainBinders b)
  | .proj n i b => .proj n i (mainBinders b)
  | e => e

def main (args : List String) : IO Unit := do
  let [project] := args | throw <| IO.userError "Expected the built project directory"
  let official := `FormalConjectures.Wikipedia.Singmaster
  let theoremName := `Singmaster.singmaster
  let solution := `Singmaster.solutions
  let ref ← readEnv "reference" official
  let ans ← readEnv "candidate" official
  let built ← readEnv (FilePath.mk project / ".lake/build/lib/lean") `Singmaster
  for (env, mod) in [(ref, official), (ans, official), (built, `Singmaster)] do
    for n in [theoremName, solution] do
      ensure ((← origin env n) == mod) s!"Wrong origin of {n}"
  let .thmInfo challenge ← decl ref theoremName | throw <| IO.userError "No challenge theorem"
  let .thmInfo proof ← decl ans theoremName | throw <| IO.userError "No answer theorem"
  ensure (challenge.value.getUsedConstants.contains `sorryAx &&
          (ref.find? `Singmaster.countedPairs).isNone && (ans.find? `Singmaster.countedPairs).isSome)
    "Reference separation failed"
  ensure (challenge.levelParams.isEmpty && proof.levelParams.isEmpty &&
          Expr.equal challenge.type proof.type) "Different theorem type"
  same (← decl ref solution) (← decl ans solution)
  let (types, typeAx) ← closure ans proof.type.getUsedConstants
  ensure (types.contains solution && types.contains `Nat.choose && types.contains `Set.ncard &&
          types.contains `Set.Finite && (← decl ans solution).hasValue) "Missing statement dependencies"
  for n in types do
    same (← decl ref n) (← decl ans n)
    ensure ((← origin ref n) == (← origin ans n)) s!"Changed module of {n}"
  IO.println s!"Exact theorem type and {types.size} matching statement declarations, including Singmaster.solutions."
  IO.println s!"Statement dependencies use axioms {typeAx}"
  let (sol, solAx) ← closure ans #[solution]
  ensure solAx.isEmpty s!"Unexpected solution axioms {solAx}"
  IO.println s!"Singmaster.solutions reaches {sol.size} declarations. Axioms {solAx}"
  let (deps, ax) ← closure ans #[theoremName]
  ensure (ax == ["Classical.choice", "Quot.sound", "propext"]) s!"Unexpected axioms {ax}"
  IO.println s!"Singmaster.singmaster reaches {deps.size} declarations. Axioms {ax}"
  ensure (!(built.allImportedModuleNames.contains official)) "Catalogue theorem loaded into Singmaster"
  let mainImports := built.allImportedModuleNames.toList.map toString
  let ansImports := ans.allImportedModuleNames.toList.map fun n =>
    if n == official then "Singmaster" else n.toString
  ensure (mainImports.mergeSort == ansImports.mergeSort) "Different import lists"
  let mut modules : Std.HashSet Name := {}
  for n in deps do
    modules := modules.insert (← origin built n)
    let a ← decl ans n
    let b ← decl built n
    let mod ← origin ans n
    ensure ((← origin built n) == (if mod == official then `Singmaster else mod)) s!"Wrong Singmaster origin for {n}"
    if [solution, `Singmaster.solutions.match_1, theoremName].contains n then
      let va := a.value! true
      let vb := b.value! true
      ensure (a == b && Expr.equal (mainBinders a.type) b.type &&
              Expr.equal (mainBinders va) vb) s!"Different Singmaster declaration {n}"
      if !Expr.equal va vb then
        IO.println s!"Translated the module in generated binder names for {n}."
      if n == theoremName then
        ensure (Expr.equal a.type b.type) "Different Singmaster theorem type"
        let .app f (.lam t d (.lam z u body bi) bj) := va
          | throw <| IO.userError "Unexpected shape of the witness"
        ensure (Expr.equal (.app f (.lam t d (.lam (renameBinder z) u body bi) bj)) vb)
          "Singmaster body changed beyond the one anonymous binder"
        IO.println s!"Anonymous proof binder {z} becomes {renameBinder z}."
    else
      same a b
  IO.println "Singmaster agrees on the theorem type and proof closure after module-specific binder names."

  let direct := proof.value.getUsedConstants
  for n in [`Singmaster.Numerals.bound, `Singmaster.solutions_finite, `Singmaster.Numerals.bound_all] do
    ensure (direct.contains n) s!"Missing proof term {n}"
  let (caps, ca) ← closure ans #[`Singmaster.Numerals.bound]
  ensure ca.isEmpty s!"Unexpected witness axioms {ca}"
  IO.println s!"The explicit witness reaches {caps.size} declarations. Axioms {ca}"
  IO.println s!"Singmaster imports {mainImports.length} modules. The proof uses {modules.size} modules."
  IO.FS.writeFile "imports.txt" (String.intercalate "\n" mainImports.mergeSort ++ "\n")
  IO.FS.writeFile "proof-modules.txt" (String.intercalate "\n" (modules.toList.map toString).mergeSort ++ "\n")
  IO.FS.writeFile "direct.txt" (String.intercalate "\n" (direct.toList.map toString).mergeSort ++ "\n")
