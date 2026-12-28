import YarnBridge.Checkers
import YarnI3.SelfFormulas

/-! Strict comparison with the literal critical-orbit convention for I3, including the chosen proof codes. -/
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

open YarnI3.Dyadic YarnI3.Normal

theorem version_strict (C : Convention) {H : Periods} (wf : WellFounded (yarn H).lt) :
    Plain.ordinal (C.sound (sound wf)) < LTY H wf := by
  rw [C.equal_PTO (sound wf)]
  exact LTY_gt_PTO H wf

theorem cofinal_strict {H : Periods} (wf : WellFounded (yarn H).lt) :
    Plain.ordinal (cofinal.sound (sound wf)) < LTY H wf :=
  version_strict cofinal wf

theorem cofinal_comparison (R : Traces.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Plain.LogicalSound cofinal.Proved),
      Plain.ordinal S < LTY H wf ∧ LTY H wf = Traces.PTO₁ R := by
  obtain ⟨H,wf⟩ := Traces.existence R
  exact ⟨H,wf,_,cofinal_strict wf,Traces.LTY_eq_PTO₁ wf R⟩

theorem cofinal_iff_target :
    (∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Plain.LogicalSound cofinal.Proved),
      Plain.ordinal S < LTY H wf) ↔ Target :=
  ⟨fun ⟨H,wf,_,_⟩ => target_iff.mpr ⟨H,wf⟩,
    fun ⟨H,wf,_,_⟩ => ⟨H,wf,_,cofinal_strict wf⟩⟩

end
end YarnBridge
