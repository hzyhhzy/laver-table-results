import Lean

/-!
Run this independent audit from the lean/ directory, after building Boundary.
It reads declaration types and values in the kernel environment, including
opaque proof bodies. No #print axioms output or precomputed axiom cache is used.
-/
open Lean

def entryPoints : Array Name := #[
  `Q5Bounds.Boundary.comparison,
  `Q5Bounds.Boundary.boundary,
  `Q5Bounds.Boundary.both_ends,
  `Q5Bounds.Boundary.finite_end,
  `Q5Bounds.Boundary.exact_reading,
  `Q5Bounds.Boundary.q5_same,
  `Q5Bounds.Boundary.entries,
  `Q5Bounds.Boundary.five_of_almost,
  `ThreeHuge.least_points,
  `ThreeHuge.below_full,
  `ThreeHuge.ThreeHugeMeasure.lower_towers,
  `ThreeHuge.H3_implies_bounded_AH3,
  `ThreeHuge.q5_of_AH3,
  `ThreeHuge.q5_of_almost_three_huge_measure,
  `ThreeHuge.H3_implies_AH3,
  `ThreeHuge.Almost.Tower.period32,
  `ThreeHuge.Almost.fromLine,
  `ThreeHuge.Almost.Coherent.glue,
  `Q5Bounds.ThirdBarrier.q9_finite_barrier,
  `Q5Bounds.ThirdBarrier.q9_threehuge_barrier,
  `Q5Bounds.ThirdBarrier.all_ge_nine_finite,
  `Q5Bounds.ThirdBarrier.all_ge_nine_threehuge,
  `Q5Bounds.ThirdBarrier.q9_maxima,
  `Q5Bounds.ThirdBarrier.threshold_reading,
  `Q5Bounds.ThirdBarrier.pureNine,
  `Q5Bounds.FiniteTable.JWindow.hingeHighPure,
  `Q5Bounds.FiniteTable.JWindow.shortEighth,
  `Q5Bounds.FiniteTable.JWindow.tiltNine,
  `Q5Bounds.FiniteTable.JWindow.pureBudget,
  `Q5Bounds.Q5.Lower.Third.projectShort,
  `Q5Bounds.Q5.bounded_reflection,
  `Q5Bounds.Q5.witness_limit_of_funded,
  `Q5Bounds.Membership.theory_in_sets,
  `Q5Bounds.Membership.theory_image,
  `Q5Bounds.StandardReading.models_iff,
  `Q5Bounds.StandardReading.three_huge_iff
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
    if label == "Tower bound" && #[`ThreeHuge.q5_of_H3, `ThreeHuge.Huge.period32,
        `ThreeHuge.q5_of_three_huge_measure, `ThreeHuge.Huge.q5, `ThreeHuge.H3,
        `ThreeHuge.ThreeHugeMeasure, `ThreeHuge.H3_implies_AH3].contains k then
      throw <| IO.userError s!"Full measure or previous upper theorem in tower bound {k}"
    if label == "Descent" && #[`ThreeHuge.Q5, `ThreeHuge.q5_of_H3, `ThreeHuge.q5_of_AH3,
        `ThreeHuge.Period32, `Q5Bounds.period, `ThreeHuge.tables].contains k then
      throw <| IO.userError s!"Period result used to compare large cardinals {k}"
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
  let list := args.headD "../audit/modules.txt"
  let files := (← IO.FS.lines list).filterMap fun s =>
    if s.trimAscii.isEmpty then none else some s.trimAscii.toString.toName
  let localNames := Std.HashSet.ofArray files
  let env ← Lean.importModules #[{module := `Boundary}] {}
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
    inspectClosure env #[`ThreeHuge.q5_of_AH3, `Q5Bounds.Boundary.five_of_almost] "Tower bound"
    inspectClosure env #[`ThreeHuge.least_points, `ThreeHuge.ThreeHugeMeasure.lower_towers] "Descent"
    inspectClosure env entryPoints "Entry points"
    inspectClosure env proofs "All local theorems"
    IO.println "Dependency audit passed."
