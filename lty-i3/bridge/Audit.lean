import YarnBridge
import Lean
open Lean Elab Command

#check YarnBridge.groundBase
#print axioms YarnBridge.groundBase
#check YarnBridge.groundRegular
#print axioms YarnBridge.groundRegular
#check YarnBridge.step
#print axioms YarnBridge.step
#check YarnBridge.principle
#print axioms YarnBridge.principle
#check YarnBridge.keep
#print axioms YarnBridge.keep
#check YarnBridge.iteration
#print axioms YarnBridge.iteration
#check YarnBridge.Iteration.direct
#print axioms YarnBridge.Iteration.direct
#check YarnBridge.Iteration.stop
#print axioms YarnBridge.Iteration.stop

#check YarnBridge.Iteration.advance
#print axioms YarnBridge.Iteration.advance
#check YarnBridge.Iteration.back
#print axioms YarnBridge.Iteration.back
#check YarnBridge.Extension.stable
#print axioms YarnBridge.Extension.stable
#check YarnBridge.Iteration.Link.graph
#print axioms YarnBridge.Iteration.Link.graph
#check YarnBridge.Iteration.Link.fixed
#print axioms YarnBridge.Iteration.Link.fixed
#check YarnBridge.Iteration.Link.square
#print axioms YarnBridge.Iteration.Link.square
#check YarnBridge.Preserved.table
#print axioms YarnBridge.Preserved.table
#check YarnBridge.Preserved.elementary
#print axioms YarnBridge.Preserved.elementary
#check YarnBridge.Iteration.Link.embedding
#print axioms YarnBridge.Iteration.Link.embedding
#check YarnBridge.Preserved.upElem
#print axioms YarnBridge.Preserved.upElem
#check YarnBridge.Tree.Node.up
#print axioms YarnBridge.Tree.Node.up

#check YarnBridge.Iteration.oldIdentity
#print axioms YarnBridge.Iteration.oldIdentity
#check YarnBridge.Iteration.Link.Tracks.critical
#print axioms YarnBridge.Iteration.Link.Tracks.critical
#check YarnBridge.Iteration.Link.Tracks.continues
#print axioms YarnBridge.Iteration.Link.Tracks.continues
#check YarnBridge.Iteration.tip
#print axioms YarnBridge.Iteration.tip
#check YarnBridge.Iteration.Tip.mem
#print axioms YarnBridge.Iteration.Tip.mem
#check YarnBridge.Iteration.Tip.follows
#print axioms YarnBridge.Iteration.Tip.follows

#check YarnBridge.Coding.holds
#print axioms YarnBridge.Coding.holds
#check YarnBridge.Iteration.Link.fall
#print axioms YarnBridge.Iteration.Link.fall
#check YarnBridge.Iteration.value_of_active
#print axioms YarnBridge.Iteration.value_of_active
#check YarnBridge.Iteration.Active.next
#print axioms YarnBridge.Iteration.Active.next
#check YarnBridge.Iteration.descending
#print axioms YarnBridge.Iteration.descending
#check YarnBridge.Define.Inputs.coded
#print axioms YarnBridge.Define.Inputs.coded
#check YarnBridge.Define.definable
#print axioms YarnBridge.Define.definable
#check YarnBridge.Define.noFirst
#print axioms YarnBridge.Define.noFirst

#check YarnBridge.Tree.scoring
#print axioms YarnBridge.Tree.scoring
#check YarnBridge.Iteration.serial
#print axioms YarnBridge.Iteration.serial
#check YarnBridge.Iteration.Link.serialUp
#print axioms YarnBridge.Iteration.Link.serialUp
#check YarnBridge.Tree.branch
#print axioms YarnBridge.Tree.branch
#check YarnBridge.Tree.Branch.Union.elem
#print axioms YarnBridge.Tree.Branch.Union.elem
#check YarnBridge.Tree.serial_i3
#print axioms YarnBridge.Tree.serial_i3
#check YarnBridge.Iteration.first_extension
#print axioms YarnBridge.Iteration.first_extension
#check YarnBridge.countable_exclusion
#print axioms YarnBridge.countable_exclusion
#check YarnBridge.exclusion
#print axioms YarnBridge.exclusion
#check YarnBridge.not_rich
#print axioms YarnBridge.not_rich
#check YarnBridge.sound
#print axioms YarnBridge.sound
#check YarnBridge.strict
#print axioms YarnBridge.strict
#check YarnBridge.LTY_gt_PTO
#print axioms YarnBridge.LTY_gt_PTO
#check YarnBridge.target_iff
#print axioms YarnBridge.target_iff

#check YarnBridge.target_of_segment_sound
#print axioms YarnBridge.target_of_segment_sound
#check YarnBridge.LTY_gt_PTO_of_segment_sound
#print axioms YarnBridge.LTY_gt_PTO_of_segment_sound

#check YarnBridge.logical_sound
#print axioms YarnBridge.logical_sound
#check YarnBridge.logical_strict
#print axioms YarnBridge.logical_strict
#check YarnBridge.pure_eq_logical
#print axioms YarnBridge.pure_eq_logical
#check YarnBridge.full_bound
#print axioms YarnBridge.full_bound
#check YarnBridge.any_checker
#print axioms YarnBridge.any_checker

#check YarnBridge.target_of_tests
#print axioms YarnBridge.target_of_tests
#check YarnBridge.target_of_trace_sound
#print axioms YarnBridge.target_of_trace_sound
#check YarnBridge.LTY_gt_PTO_of_trace_sound
#print axioms YarnBridge.LTY_gt_PTO_of_trace_sound
#check YarnBridge.logical_of_trace_sound
#print axioms YarnBridge.logical_of_trace_sound

#check YarnBridge.target_iff_tests
#print axioms YarnBridge.target_iff_tests
#check YarnBridge.trace_bounds
#print axioms YarnBridge.trace_bounds
#check YarnBridge.segment_bounds
#print axioms YarnBridge.segment_bounds

#check YarnBridge.target_iff_trace_sound
#print axioms YarnBridge.target_iff_trace_sound
#check YarnBridge.trace_comparison
#print axioms YarnBridge.trace_comparison
#check YarnBridge.trace_logical_comparison
#print axioms YarnBridge.trace_logical_comparison
#check YarnBridge.trace_dominates
#print axioms YarnBridge.trace_dominates

#check YarnBridge.target_iff_segment_sound
#print axioms YarnBridge.target_iff_segment_sound
#check YarnBridge.comparison_chain
#print axioms YarnBridge.comparison_chain
#check YarnBridge.segment_comparison
#print axioms YarnBridge.segment_comparison
#check YarnBridge.segment_logical_comparison
#print axioms YarnBridge.segment_logical_comparison

#check YarnBridge.pure_iff_checked
#print axioms YarnBridge.pure_iff_checked
#check YarnBridge.PTO_eq_pure
#print axioms YarnBridge.PTO_eq_pure
#check YarnBridge.checker_independent
#print axioms YarnBridge.checker_independent

#check YarnBridge.version_strict
#print axioms YarnBridge.version_strict
#check YarnBridge.cofinal_strict
#print axioms YarnBridge.cofinal_strict
#check YarnBridge.cofinal_comparison
#print axioms YarnBridge.cofinal_comparison
#check YarnBridge.cofinal_iff_target
#print axioms YarnBridge.cofinal_iff_target
#check YarnBridge.strict_of_stable
#print axioms YarnBridge.strict_of_stable
#check YarnBridge.manuscript_iff
#print axioms YarnBridge.manuscript_iff
#check YarnBridge.manuscript_iff_sound
#print axioms YarnBridge.manuscript_iff_sound
#check YarnBridge.manuscript
#print axioms YarnBridge.manuscript
#check YarnBridge.v30_comparison
#print axioms YarnBridge.v30_comparison

#check YarnBridge.target_of_models
#print axioms YarnBridge.target_of_models
#check YarnBridge.target_of_segment_models
#print axioms YarnBridge.target_of_segment_models
#check YarnBridge.manuscript_of_models
#print axioms YarnBridge.manuscript_of_models
#check YarnBridge.target_of_wellFounded
#print axioms YarnBridge.target_of_wellFounded
#check YarnBridge.target_of_wellFounded_segments
#print axioms YarnBridge.target_of_wellFounded_segments
#check YarnBridge.ordinary_strict
#print axioms YarnBridge.ordinary_strict
#check YarnBridge.ordinary_comparison
#print axioms YarnBridge.ordinary_comparison
#check YarnBridge.ordinary_iff_sound
#print axioms YarnBridge.ordinary_iff_sound

#check YarnBridge.records_above
#print axioms YarnBridge.records_above
#check YarnBridge.finite_widths
#print axioms YarnBridge.finite_widths
#check YarnBridge.single_order
#print axioms YarnBridge.single_order

#check YarnBridge.target_iff_one
#print axioms YarnBridge.target_iff_one
#check YarnBridge.manuscript_iff_one
#print axioms YarnBridge.manuscript_iff_one
#check YarnBridge.of_one
#print axioms YarnBridge.of_one
#check YarnBridge.test_not_i3
#print axioms YarnBridge.test_not_i3
#check YarnBridge.separating_order
#print axioms YarnBridge.separating_order
#check YarnBridge.universal_trace_chain
#print axioms YarnBridge.universal_trace_chain
#check YarnBridge.universal_segment_chain
#print axioms YarnBridge.universal_segment_chain
#check YarnBridge.LTY₁_gt_ZFC_I3_of_exists
#print axioms YarnBridge.LTY₁_gt_ZFC_I3_of_exists
#check YarnBridge.LTY₁_gt_PTO_ZFC_I3
#print axioms YarnBridge.LTY₁_gt_PTO_ZFC_I3
#check YarnBridge.LTY₁_gt_PTO_ZFC_I3_iff
#print axioms YarnBridge.LTY₁_gt_PTO_ZFC_I3_iff
#check YarnBridge.LTY₁_gt_PTO_ZFC_I3_iff_WF
#print axioms YarnBridge.LTY₁_gt_PTO_ZFC_I3_iff_WF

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
    unless (`YarnBridge).isPrefixOf modName do continue
    if !mods.contains modName then mods := mods.push modName
    decls := decls + 1
    if info.isTheorem then count := count + 1
    let ax ← collectAxioms nm
    for d in ax do
      unless #[`propext, `Classical.choice, `Quot.sound].contains d do
        throwError "Unexpected axiom {d} in {nm}"
      unless used.contains d do used := used.push d
  if count < 35 then throwError "Incomplete project import graph"
  logInfo m!"Checked {decls} declarations, including {count} theorems, in {mods.size} modules. Axioms {used}"
  logInfo m!"Audited modules {mods}"
