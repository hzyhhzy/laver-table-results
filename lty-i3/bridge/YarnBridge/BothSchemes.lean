import YarnBridge.TraceEquivalence
import YarnI3.SegmentEquality

/-! The two threshold theories and the strict lower comparison. -/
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

open YarnI3.Dyadic

theorem target_iff_segment_sound : Target ↔ SegmentTheory.Reliable :=
  target_iff.trans SegmentTheory.reliable_iff.symm

theorem comparison_chain (R : Traces.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound) (B : SegmentTheory.Reliable),
      PTO S < LTY H wf ∧ LTY H wf = Traces.PTO₁ R ∧ Traces.PTO₁ R = SegmentTheory.PTOseg B := by
  obtain ⟨H,wf,S,p,q⟩ := trace_comparison R
  let B := SegmentTheory.reliable_of_wf wf
  exact ⟨H,wf,S,B,p,q,(SegmentTheory.equals_trace B R).symm⟩

theorem segment_comparison (B : SegmentTheory.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound) (R : Traces.Reliable),
      PTO S < LTY H wf ∧ LTY H wf = SegmentTheory.PTOseg B ∧ SegmentTheory.PTOseg B = Traces.PTO₁ R := by
  obtain ⟨H,wf⟩ := SegmentTheory.reliable_iff.mp B
  let R := Traces.reliable_of_wf wf
  exact ⟨H,wf,sound wf,R,LTY_gt_PTO H wf,SegmentTheory.LTY_eq_PTOseg wf B,
    SegmentTheory.equals_trace B R⟩

theorem segment_logical_comparison (B : SegmentTheory.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Plain.LogicalSound Plain.Consequence),
      Plain.ordinal S < LTY H wf ∧ LTY H wf = SegmentTheory.PTOseg B := by
  obtain ⟨H,wf⟩ := SegmentTheory.reliable_iff.mp B
  exact ⟨H,wf,logical_sound wf,logical_strict wf,SegmentTheory.LTY_eq_PTOseg wf B⟩

end
end YarnBridge
