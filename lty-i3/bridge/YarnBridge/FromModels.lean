import YarnBridge.Manuscript
import YarnI3.Models

/-! Direct comparisons from well-founded models. None of the premises require a comparison of ordinals or the well-foundedness of a Laver order. -/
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

open YarnI3.Absoluteness YarnI3.Dyadic YarnI3.Normal

theorem target_of_models (h : WidthModels) : Target :=
  target_of_trace_sound (of_models h)

theorem target_of_segment_models (h : SegmentModels) : Target :=
  target_of_trace_sound (of_segment_models h)

theorem manuscript_of_models (h : WidthModels) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt)
      (S : Plain.LogicalSound cofinal.Proved),
      Plain.ordinal S < LTY H wf ∧ LTY H wf = Traces.PTO₁ (of_models h) :=
  cofinal_comparison (of_models h)

theorem target_of_wellFounded (A : World X) (wf : WellFounded A.rel)
    (h : ∀ k, Traces.HoldsAt A k) : Target :=
  target_of_trace_sound (of_model A wf h)

theorem target_of_wellFounded_segments (A : World X) (wf : WellFounded A.rel)
    (h : ∀ k, SegmentTheory.HoldsAt A (k+1)) : Target :=
  target_of_trace_sound (of_segment_model A wf h)

end
end YarnBridge
