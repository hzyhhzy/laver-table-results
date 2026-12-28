import YarnBridge.ChoiceI3

/-! Comparison theorem. Once the first yarn is a well-order, soundness of the checked presentations and the strict inequality both follow. No model extension or reflection hypotheses remain. -/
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

open YarnI3.Dyadic YarnI3.ArrayRows.Model

theorem countable_exclusion : DescentModel.CountableExclusion := by
  intro X A e s
  obtain ⟨C⟩ := witness s
  exact (iteration C e).excludes

theorem exclusion : ExcludeReal := DescentModel.reduce countable_exclusion

variable {H : Periods}

theorem not_rich (wf : WellFounded (yarn H).lt) : ¬ YarnI3.Universal.Rich H := by
  intro h
  obtain ⟨_,A,t,g⟩ := countermodel wf h
  exact exclusion A t g

theorem sound (wf : WellFounded (yarn H).lt) : Sound :=
  YarnI3.Universal.sound_of_not_rich wf (not_rich wf)

theorem strict (wf : WellFounded (yarn H).lt) (S : Sound) :
    PTO S < LTY H wf :=
  strict_of_segment wf S exclusion

theorem LTY_gt_PTO (H : Periods) (wf : WellFounded (yarn H).lt) :
    PTO (sound wf) < LTY H wf :=
  strict wf (sound wf)

theorem target_iff :
    Target ↔ ∃ H : Periods, WellFounded (yarn H).lt := by
  constructor
  · rintro ⟨H,wf,_⟩
    exact ⟨H,wf⟩
  rintro ⟨H,wf⟩
  exact ⟨H,wf,sound wf,LTY_gt_PTO H wf⟩

end
end YarnBridge
