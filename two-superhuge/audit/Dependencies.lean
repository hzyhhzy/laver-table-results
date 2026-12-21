import Lean

/-!
Run this independent audit from the lean/ directory, after building Combined.
It reads declaration types and values in the kernel environment, including
opaque proof bodies. No #print axioms output or precomputed axiom cache is used.
-/
open Lean

def entryPoints : Array Name := #[
  `ThreeHuge.three_huge_q5, `Q5Bounds.Q5.bounded_reflection,
  `Q5Bounds.Q5.witness_limit_of_funded, `Q5Bounds.q5_theory_bound,
  `Q5Bounds.entry_twohuge, `Q5Bounds.q13_17_bound,
  `Q5Bounds.ordered_crossings, `Q5Bounds.maxima_at_word, `Q5Bounds.pure_ordered_crossings,
  `Q5Bounds.three_huge_pure, `Q5Bounds.Membership.theory_image, `Q5Bounds.Membership.theory_in_sets,
  `Q5Bounds.Membership.table_only, `Q5Bounds.Membership.table_barrier,
  `Q5Bounds.Membership.high_barrier, `Q5Bounds.Membership.table_and_hierarchy,
  `Q5Bounds.Membership.proof_to_table, `Q5Bounds.Membership.proof_to_table_in_sets,
  `Q5Bounds.Membership.from_word, `Q5Bounds.Membership.no_short_proofs,
  `Q5Bounds.three_huge_full_chain, `Q5Bounds.super_two_and_three_huge,
  `Q5Bounds.StandardReading.two_huge_iff, `Q5Bounds.StandardReading.models_iff,
  `Q5Bounds.Targets.first_iff_last, `Q5Bounds.Targets.many_iff_last,
  `Q5Bounds.Targets.Pair.repeatTarget, `Q5Bounds.Targets.Duo.cofinal,
  `Q5Bounds.StandardReading.super_models_iff,
  `Q5Bounds.Membership.cardinal_axiom_cost, `Q5Bounds.Membership.witness_chain, `Q5Bounds.Membership.Below.guarantee,
  `Q5Bounds.Membership.print_pure, `Q5Bounds.Membership.tree_subset_lines,
  `Q5Bounds.Membership.at_column64, `Q5Bounds.Membership.three_in_sets,
  `Q5Bounds.Membership.super_two_lower_bound, `Q5Bounds.Membership.barriers_of_word,
  `Q5Bounds.Cert.no_short_proofs, `Q5Bounds.Cert.first_in_sets,
  `Q5Bounds.Cert.shared_first, `Q5Bounds.Cert.shared_thirteen, `Q5Bounds.Cert.shared_word
]

def permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def inspectClosure (env : Environment) (roots : Array Name) (label : String)
    (required : Array Name := #[]) (excluded : Array Name := #[]) : IO Unit := do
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
  for n in required do
    unless seen.contains n do
      throw <| IO.userError s!"Missing dependency of {label}: {n}"
  for n in excluded do
    if seen.contains n then
      throw <| IO.userError s!"Unexpected dependency of {label}: {n}"
  if !required.isEmpty || !excluded.isEmpty then
    IO.println s!"{label} | verified {required.size} inclusions and {excluded.size} exclusions"
  IO.println s!"{label} | roots {roots.size} | dependencies including roots {seen.size} | theorems {proofs} | axioms {axioms.toArray.qsort Name.lt}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let list := args.headD "../audit/modules.txt"
  let files := (← IO.FS.lines list).filterMap fun s =>
    if s.trimAscii.isEmpty then none else some s.trimAscii.toString.toName
  let localNames := Std.HashSet.ofArray files
  let env ← Lean.importModules #[{module := `Combined}] {}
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
    inspectClosure env #[`Q5Bounds.Membership.witness_chain] "Finite-table lower bound"
      #[`Q5Bounds.Membership.Theory2, `Q5Bounds.Membership.W,
        `Q5Bounds.Q5.Lower.ZFCsuperTwo, `Q5Bounds.Q5.Lower.Two.unbounded,
        `Q5Bounds.Q5.Lower.Two.cofinal, `Q5Bounds.Q5.Lower.Two.hugeAt,
        `Q5Bounds.Q5.bounded_reflection, `Q5Bounds.Q5.scales_of_word]
      #[`ThreeHuge.H3, `Q5Bounds.Q5.Lower.ZFCtwoHuge, `Q5Bounds.Q5.Lower.ZFCsuperhuge,
        `Q5Bounds.Q5.Lower.Two.single, `Q5Bounds.Targets.ManyFirst]
    inspectClosure env #[`Q5Bounds.Membership.theory_in_sets] "Semantic identification"
      #[`Q5Bounds.Membership.Theory2, `Q5Bounds.Q5.Lower.Two.unbounded,
        `Q5Bounds.Targets.ManyFirst, `Q5Bounds.Targets.Last.first,
        `Q5Bounds.Targets.Pair.repeatTarget, `Q5Bounds.Targets.Duo.cofinal]
      #[`ThreeHuge.H3, `Q5Bounds.Q5.bounded_reflection]
    inspectClosure env #[`Q5Bounds.super_two_and_three_huge] "Combined result"
      #[`ThreeHuge.H3, `Q5Bounds.Membership.super_two_lower_bound,
        `Q5Bounds.Membership.theory_in_sets, `Q5Bounds.SameThreshold.existence]
      #[`Q5Bounds.StandardReading.models_of_h3]
    inspectClosure env entryPoints "Entry points"
    inspectClosure env proofs "All local theorems"
    IO.println "Dependency audit passed."
