import Lean
open Lean

def ours (m : Name) : Bool :=
  m.toString.startsWith "QuaternaryA4118." || m.toString.startsWith "TestPlant"

def refs : ConstantInfo → Array Name
  | .axiomInfo v => v.type.getUsedConstants
  | .quotInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.rules.foldl (fun a r => (a ++ r.rhs.getUsedConstants).push r.ctor)
      (v.type.getUsedConstants ++ v.all.toArray)

def reach (env : Environment) (start : Array Name) : NameSet × Array Name × Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut stack := start
  let mut axs : Array Name := #[]
  let mut missing : Array Name := #[]
  let mut fuel := 10000000
  while fuel > 0 do
    fuel := fuel - 1
    match stack.back? with
    | none => break
    | some c =>
      stack := stack.pop
      if seen.contains c then continue
      seen := seen.insert c
      match env.find? c with
      | none => missing := missing.push c
      | some ci =>
        if ci matches .axiomInfo _ then axs := axs.push c
        for d in refs ci do
          if !seen.contains d then stack := stack.push d
  if !stack.isEmpty then missing := missing.push (Name.mkSimple "FuelExhausted")
  return (seen, axs, missing)

def main (args : List String) : IO UInt32 := do
  match args with
  | namesFile :: roots@(_ :: _) =>
    initSearchPath (← findSysroot)
    let env ← importModules (roots.toArray.map fun r => ({ module := r.toName } : Import)) {}
    let mut decls : Array Name := #[]
    let mut nmods := 0
    for (m, i) in env.header.moduleNames.zipIdx do
      if ours m then
        nmods := nmods + 1
        let cs := env.header.moduleData[i]!.constNames
        IO.println s!"MODULE {m} {cs.size}"
        decls := decls ++ cs
    let isUns := fun (c : Name) => match env.find? c with
      | some ci => ci.isUnsafe || (match ci with | .defnInfo v => v.safety == .partial | _ => false)
      | none => false
    let unsafeDecls := decls.filter isUns
    let start := decls.filter fun c => !isUns c
    let (seen, axs, missing) := reach env start
    let mut bad := 0
    for c in unsafeDecls do
      IO.println s!"UNSAFE {c} in_closure={seen.contains c}"
      if seen.contains c then
        IO.println s!"BAD unsafe-in-closure {c}"
        bad := bad + 1
    for a in axs do
      IO.println s!"BAD axiom-reached {a}"
      bad := bad + 1
    for c in missing do
      IO.println s!"BAD missing {c}"
      bad := bad + 1
    if !axs.isEmpty then
      for c in start do
        let (_, a1, _) := reach env #[c]
        if !a1.isEmpty then
          IO.println s!"BAD decl {c} uses {a1.toList}"
    let plain := start.filter fun c => c.components.all fun p => p.isStr
    -- Keep maximal declarations, then cover detached recursive components.
    let mut used : NameSet := {}
    for c in plain do
      if let some ci := env.find? c then
        for dep in refs ci do
          if dep != c then used := used.insert dep
    let mut exportRoots := plain.filter (fun c => !used.contains c)
    let (covered, _, _) := reach env exportRoots
    let mut covered := covered
    for c in plain do
      if !covered.contains c then
        exportRoots := exportRoots.push c
        let (more, _, _) := reach env #[c]
        covered := more.foldl (fun acc n => acc.insert n) covered
    if !plain.all (fun c => covered.contains c) then return 1
    IO.FS.writeFile (namesFile ++ ".roots") (String.intercalate "\n" (exportRoots.toList.map toString) ++ "\n")
    IO.println s!"ROOTS={exportRoots.size} covered={covered.size}"
    IO.FS.writeFile namesFile (String.intercalate "\n" (plain.toList.map toString) ++ "\n")
    IO.println s!"AXSCAN mods={nmods} decls={decls.size} scanned={start.size} plain={plain.size} reach={seen.size} axioms={axs.toList} unsafe={unsafeDecls.size} bad={bad}"
    return (if bad == 0 then 0 else 1)
  | _ =>
    IO.println "usage: AxScan.lean <names-out> <root> [<root> …]"
    return 2
