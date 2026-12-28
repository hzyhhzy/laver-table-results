import YarnI3.SingleValidity

/-! The scheme and its universal closure differ. One explicit PR order is provable in either universal closure and is unprovable in either scheme, assuming only the reliability of the scheme. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open LTF.HUGE.Rows (TheoremAt plain)
open LTF.A.Model (S)
open YarnI3.Universal YarnI3.Dyadic
open scoped LTF.HUGE.Finite F1PA.Sets.World
attribute [local instance] World.pa
namespace Bounded.KB.Series
variable {H : Periods}

theorem test_above (wf : WellFounded (yarn H).lt) (t : test.sound) :
    LTY H wf < WO.typeOf (test.order t) := by
  have s := records_sound (tests_iff.mpr ⟨H,wf⟩)
  exact WO.type_lt.mpr (WO.lt_le (WO.type_lt.mp (records_above_yarn wf s))
    (WO.le_of_lt (WO.type_lt.mp (test_above_records s t))))

theorem trace_not_proved (R : Traces.Reliable) : ¬ Traces.Proves test := by
  intro h
  obtain ⟨H,wf⟩ := Traces.existence R
  have p := R _ h
  have k : WO.typeOf (test.order p) ≤ LTY H wf := by
    rw [Traces.LTY_eq_PTO₁ wf R]
    exact WO.type_le.mpr (WO.le_sup (Plain.family (Q:=Traces.Proves) R) ⟨_,h⟩)
  exact WO.lt_iff.mp (WO.type_lt.mp (test_above wf p)) (WO.type_le.mp k)

theorem segment_not_proved (R : SegmentTheory.Reliable) : ¬ SegmentTheory.Proves test := by
  intro h
  obtain ⟨H,wf⟩ := SegmentTheory.reliable_iff.mp R
  have p := R _ h
  have k : WO.typeOf (test.order p) ≤ LTY H wf := by
    rw [SegmentTheory.LTY_eq_PTOseg wf R]
    exact WO.type_le.mpr (WO.le_sup (Plain.family (Q:=SegmentTheory.Proves) R) ⟨_,h⟩)
  exact WO.lt_iff.mp (WO.type_lt.mp (test_above wf p)) (WO.type_le.mp k)

theorem uniform_trace_gt (R : Traces.uniform.Reliable) (wf : WellFounded (yarn H).lt) :
    LTY H wf < Traces.uniform.ordinal R :=
  WO.type_lt.mpr (WO.lt_le (WO.type_lt.mp (test_above wf (R _ trace_proof)))
    (WO.le_sup (Plain.family (Q:=Traces.uniform.Proves) R) ⟨_,trace_proof⟩))

theorem uniform_segment_gt (R : SegmentTheory.uniform.Reliable) (wf : WellFounded (yarn H).lt) :
    LTY H wf < SegmentTheory.uniform.ordinal R :=
  WO.type_lt.mpr (WO.lt_le (WO.type_lt.mp (test_above wf (R _ segment_proof)))
    (WO.le_sup (Plain.family (Q:=SegmentTheory.uniform.Proves) R) ⟨_,segment_proof⟩))

theorem stronger_trace (R : Traces.uniform.Reliable) :
    Traces.PTO₁ (Traces.uniform_reliable R) < Traces.uniform.ordinal R := by
  obtain ⟨H,wf⟩ := Traces.existence (Traces.uniform_reliable R)
  rw [← Traces.LTY_eq_PTO₁ wf]
  exact uniform_trace_gt R wf

theorem stronger_segment (R : SegmentTheory.uniform.Reliable) :
    SegmentTheory.PTOseg (SegmentTheory.uniform_reliable R) < SegmentTheory.uniform.ordinal R := by
  obtain ⟨H,wf⟩ := SegmentTheory.reliable_iff.mp (SegmentTheory.uniform_reliable R)
  rw [← SegmentTheory.LTY_eq_PTOseg wf]
  exact uniform_segment_gt R wf

end Bounded.KB.Series

end
end YarnI3
