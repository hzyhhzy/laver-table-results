import YarnBridge.FromTraces
import YarnI3.KBSound

/-! Exact restricted form and upper bounds for the first yarn. The supremum in the middle is taken over explicit primitive recursive word codes. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open YarnI3.Dyadic YarnI3.Bounded

theorem target_iff_tests : Target ↔ Traces.Tests :=
  target_iff.trans KB.tests_iff.symm

theorem trace_bounds (R : Traces.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Plain.LogicalSound Plain.Consequence),
      Plain.ordinal S < LTY H wf ∧ LTY H wf ≤ Plain.ordinal (Q:=Traces.Proves) R := by
  obtain ⟨H,wf⟩ := Traces.existence R
  exact ⟨H,wf,logical_sound wf,logical_strict wf,KB.below_trace wf R⟩

theorem segment_bounds (R : SegmentTheory.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Plain.LogicalSound Plain.Consequence),
      Plain.ordinal S < LTY H wf ∧ LTY H wf ≤ Plain.ordinal (Q:=SegmentTheory.Proves) R := by
  obtain ⟨H,wf⟩ := KB.existence R
  exact ⟨H,wf,logical_sound wf,logical_strict wf,KB.below_segment wf R⟩

end
end YarnBridge
