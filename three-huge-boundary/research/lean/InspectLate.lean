import Lean

open Lean

def entryPoints : Array Name := #[
  `Q5Bounds.ThirdBarrier.largeBoth,
  `Q5Bounds.ThirdBarrier.largeUnderThree,
  `Q5Bounds.FiniteTable.JWindow.WideReserve.fifth,
  `ThreeHuge.Tree.Chart.tileBraid
]

def permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def inspectClosure (env : Environment) (roots : Array Name) (label : String) : IO Unit := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  let mut axioms : NameSet := {}
  let mut proofs := 0
  let kernel := env.checked.get
  while !todo.isEmpty do
    let k := todo.back!
    todo := todo.pop
    if seen.contains k then continue
    seen := seen.insert k
    let some ci := kernel.find? k | throw <| IO.userError s!"Absent constant {k}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Untrusted dependency {k}"
    match ci with
    | .axiomInfo _ =>
      unless permitted.contains k do throw <| IO.userError s!"Unexpected axiom {k}"
      axioms := axioms.insert k
    | .thmInfo _ => proofs := proofs + 1
    | _ => pure ()
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  IO.println s!"{label} | roots {roots.size} | dependencies including roots {seen.size} | theorems {proofs} | axioms {axioms.toArray.qsort Name.lt}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let list := args.headD "localmodules.txt"
  let files := (← IO.FS.lines list).filterMap fun s =>
    if s.trimAscii.isEmpty then none else some s.trimAscii.toString.toName
  let localNames := Std.HashSet.ofArray files
  let env ← Lean.importModules #[{module := `Notebook}] {}
  do
    let mut seen := 0
    let mut proofs := #[]
    let mut count := 0
    for name in env.header.moduleNames, info in env.header.moduleData do
      if !localNames.contains name then continue
      seen := seen + 1
      for ci in info.constants do
        count := count + 1
        match ci with
        | .axiomInfo _ => throw <| IO.userError s!"Local axiom {ci.name} in {name}"
        | .thmInfo _ => proofs := proofs.push ci.name
        | _ => pure ()
    unless seen == files.size do throw <| IO.userError s!"Found {seen} of {files.size} local modules"
    IO.println s!"Local modules {seen} | declarations {count} | theorem declarations {proofs.size} | local axioms 0"
    for k in entryPoints do
      unless proofs.contains k do throw <| IO.userError s!"Missing theorem {k}"
    inspectClosure env entryPoints "Entry points"
    inspectClosure env proofs "All local theorems"
    IO.println "Dependency audit passed."
