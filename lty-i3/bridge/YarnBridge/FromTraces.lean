import YarnBridge.Logical
import YarnI3.TraceTheory

/-! The manuscript's hypothesis of correctness for PR well-order claims of the first trace theory suffices. The hypotheses of the strict comparison are derived, including existence of both ordinals. -/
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

theorem target_of_tests (R : Traces.Tests) : Target :=
  target_iff.mpr R.existence

theorem target_of_trace_sound (R : Traces.Reliable) : Target :=
  target_of_tests (Traces.tests R)

theorem LTY_gt_PTO_of_trace_sound (R : Traces.Reliable) :
    PTO (sound ((Traces.tests R).wf (Traces.tests R).periods)) <
      LTY (Traces.tests R).periods ((Traces.tests R).wf (Traces.tests R).periods) :=
  LTY_gt_PTO _ _

theorem logical_of_trace_sound (R : Traces.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt)
      (S : Plain.LogicalSound Plain.Consequence), Plain.ordinal S < LTY H wf :=
  by
    obtain ⟨H,wf⟩ := Traces.existence R
    exact ⟨H,wf,logical_sound wf,logical_strict wf⟩

end
end YarnBridge
