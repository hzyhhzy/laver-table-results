import YarnBridge.FromModels
import YarnI3.OrdinaryPTO
import YarnI3.TraceWidths

/-! Direct statement for textbook primitive recursion and the least-element definition of well-order, plus the width-indexed supremum from the manuscript. -/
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

theorem ordinary_strict {H : Periods} (wf : WellFounded (yarn H).lt)
    {C : Convention} (S : Ordinary.Reliable C) : Ordinary.ordinal S < LTY H wf := by
  rw [Ordinary.ordinal_eq S (sound wf)]
  exact LTY_gt_PTO H wf

theorem ordinary_comparison (R : Traces.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Ordinary.Reliable cofinal),
      Ordinary.ordinal S < LTY H wf ∧ LTY H wf = WO.typeOf (WO.sup (Traces.fragment R)) := by
  obtain ⟨H,wf⟩ := Traces.existence R
  exact ⟨H,wf,Ordinary.of_sound _ (sound wf),ordinary_strict wf _,
    (Traces.LTY_eq_PTO₁ wf R).trans (Traces.union_ordinal R)⟩

theorem ordinary_iff_sound :
    (∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Ordinary.Reliable cofinal),
      Ordinary.ordinal S < LTY H wf) ↔ Traces.Reliable := by
  constructor
  · rintro ⟨H,wf,_⟩
    exact Traces.reliable_of_wf wf
  intro R
  obtain ⟨H,wf,S,h,_⟩ := ordinary_comparison R
  exact ⟨H,wf,S,h⟩

end
end YarnBridge
