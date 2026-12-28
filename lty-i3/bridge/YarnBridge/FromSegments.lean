import YarnBridge.Comparison
import YarnI3.KBJumps

/-! A sufficient arithmetic reliability condition. It supplies both existence hypotheses, and the actual proof for ZFC + I3 supplies its own soundness. -/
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

theorem target_of_segment_sound (R : SegmentTheory.Reliable) : Target :=
  target_iff.mpr (KB.existence R)

theorem LTY_gt_PTO_of_segment_sound (R : SegmentTheory.Reliable) :
    PTO (sound (KB.wf R (periods R))) < LTY (periods R) (KB.wf R (periods R)) :=
  LTY_gt_PTO _ _

end
end YarnBridge
