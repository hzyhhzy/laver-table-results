import YarnChoice
import Lean
open Lean Elab Command

#print YarnChoice.Critical
#check YarnChoice.Critical.simultaneous
#check YarnChoice.Critical.square
#print axioms YarnChoice.Critical.simultaneous
#print axioms YarnChoice.Critical.square
#print axioms YarnChoice.clean_map

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut mods : Array Name := #[]
  let mut used : Array Name := #[]
  for (nm, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? nm | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`YarnChoice).isPrefixOf modName do continue
    if !mods.contains modName then mods := mods.push modName
    decls := decls + 1
    if info.isTheorem then count := count + 1
    let ax ← collectAxioms nm
    for d in ax do
      unless #[`propext, `Classical.choice, `Quot.sound].contains d do
        throwError "Unexpected axiom {d} in {nm}"
      unless used.contains d do used := used.push d
  if count < 60 then throwError "Incomplete project import graph"
  logInfo m!"Checked {decls} declarations, including {count} theorems, in {mods.size} modules. Axioms {used}"
  logInfo m!"Audited modules {mods}"
