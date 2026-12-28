import YarnBridge.TestBounds
import YarnI3.TraceEquality

/-! The first-yarn identity and the strict bound, together. No soundness assumption is needed to prove the equivalence of the two propositions. -/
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

theorem target_iff_trace_sound : Target ↔ Traces.Reliable :=
  target_iff.trans Traces.reliable_iff.symm

theorem trace_comparison (R : Traces.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      PTO S < LTY H wf ∧ LTY H wf = Traces.PTO₁ R := by
  obtain ⟨H,wf⟩ := Traces.existence R
  exact ⟨H,wf,sound wf,LTY_gt_PTO H wf,Traces.LTY_eq_PTO₁ wf R⟩

theorem trace_logical_comparison (R : Traces.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Plain.LogicalSound Plain.Consequence),
      Plain.ordinal S < LTY H wf ∧ LTY H wf = Traces.PTO₁ R := by
  obtain ⟨H,wf⟩ := Traces.existence R
  exact ⟨H,wf,logical_sound wf,logical_strict wf,Traces.LTY_eq_PTO₁ wf R⟩

theorem trace_dominates (R : Traces.Reliable) (S : Sound) : PTO S < Traces.PTO₁ R := by
  obtain ⟨H,wf⟩ := Traces.existence R
  rw [← Traces.LTY_eq_PTO₁ wf R]
  exact strict wf S

end
end YarnBridge
