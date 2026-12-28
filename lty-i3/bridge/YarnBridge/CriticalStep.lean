import YarnBridge.TwoRanks
import YarnHu.LTF.CHOICE.TapeStep
import YarnHu.LTF.CHOICE.CodeDC

/-! The critical step uses a higher initial segment and the whole union. Its reflecting source is one stage lower. -/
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

open scoped F1PA.Sets.World
attribute [local instance] World.pa
variable {A : World X} (C : Witness A)

open LTF.A.Model (num S le lt le_refl zero_le lt_succ_self)

theorem strong (i : A.NatIn) : LTF.CHOICE.Syntax.RankRegular C.mem (C.height i) :=
  ⟨limit.mp (C.ground_limit i),_,(groundBase C).stageAt (ordinal.mp (C.ground_limit i).1),
    groundRegular C i⟩

theorem action (i : A.NatIn) : Elementary C.mem C.mem (C.act i) :=
  isElem (C.move i)

theorem step (i : A.NatIn) :
    Collapse.Step (stageBase C (S i)) (groundBase C) (lower C i) (inn C (S i)) (other C i) where
  initial := initial C (S i)
  inclusion := isElem (C.groundMap _)
  move := isElem ((C.groundMap (S i)).comp (C.move i))
  low := lowerLim C i
  high := by rw [otherHeight]; exact limit.mp (C.ground_limit (S i))
  larger := by rw [otherHeight]; exact C.up i
  small := lowerRegular C i
  strong := by rw [otherHeight]; exact groundRegular C (S i)
  range := by rw [otherHeight,groundStage]; exact C.ground_back
  fixed := by
    rw [lowerStage]
    intro x m
    exact C.act_fixed (i:=i) (x:=inn C _ x) m
  graph := otherRestricted C i

theorem small (i : A.NatIn) (x : LevelObj C i) :
    levelMem C (S i) ((C.incl i).fn x) ((stageBase C (S i)).stage (lower C i)) := by
  rw [lowerStage]
  exact x.property

theorem low_to_ground (i : A.NatIn) : Collapse.TVMap (levelMem C i) C.mem (inn C i) :=
  (isElem (C.groundMap i)).asTV ⟨A.w,C.omega_mem i⟩

theorem low_to_next (i : A.NatIn) : Collapse.TVMap (levelMem C i) (levelMem C (S i)) (C.incl i).fn :=
  (isElem (C.incl i)).asTV ⟨A.w,C.omega_mem i⟩

end
end YarnBridge
