import YarnBridge.RankSyntax
import YarnBridge.Collect
import YarnHu.LTF.CHOICE.TapeStages
import YarnHu.LTF.CHOICE.CollapseTranslate

/-! An actual pair of consecutive stages provides the two different maps in Hu's critical step. -/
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

abbrev LevelObj (i : A.NatIn) := InSet A.rel (C.V i)
abbrev levelMem (i : A.NatIn) := Rel A.rel (C.V i)
abbrev inn (i : A.NatIn) : LevelObj C i → C.Ground := (C.groundMap i).fn

theorem initial (i : A.NatIn) : LTF.G.Initial (levelMem C i) C.mem (inn C i) := by
  refine ⟨fun _ _ => (C.groundMap i).injective,(C.groundMap i).mem,?_⟩
  intro y z m
  obtain ⟨x,_,h⟩ := (C.ground_member y z).mp m
  exact ⟨x,h⟩

theorem groundStage (i : A.NatIn) : (groundBase C).stage (C.height i) = C.stage i :=
  ((groundBase C).stageEq (ordinal.mp (C.ground_limit i).1) (stage.mp (C.ground_stage i))).symm

theorem groundRegular (i : A.NatIn) :
    ∀ x, C.mem x ((groundBase C).stage (C.height i)) → Collapse.RegularOn C.mem x (C.height i) := by
  rw [groundStage]
  exact fun _ h _ m => C.ground_regular i h (maps.mpr m)

def lower (i : A.NatIn) : LevelObj C (S i) := ⟨C.κ i,C.higher i⟩
def lowerRank (i : A.NatIn) : LevelObj C (S i) := ⟨C.V i,C.next_member i⟩

theorem lowerLim (i : A.NatIn) : LTF.G.Limit (levelMem C (S i)) (lower C i) := by
  apply limit.mp
  refine ⟨((C.frame _).ordinal _).mpr (C.lim i).1,?_,?_⟩
  · exact fun e => (C.lim i).2.1 fun x h =>
      e ⟨x,(C.frame _).trans _ (lower C i).property _ h⟩ h
  intro x h
  obtain ⟨y,u,t⟩ := (C.lim i).2.2 _ h
  exact ⟨⟨y,(C.frame _).trans _ (lower C i).property _ u⟩,u,t⟩

theorem lowerStage (i : A.NatIn) :
    (stageBase C (S i)).stage (lower C i) = lowerRank C i :=
  ((stageBase C (S i)).stageEq (lowerLim C i).1
    (stage.mp (((C.frame _).level (lower C i) (lowerRank C i)).mpr (C.level i)))).symm

theorem lowerRegular (i : A.NatIn) :
    ∀ x, levelMem C (S i) x ((stageBase C (S i)).stage (lower C i)) →
      Collapse.RegularOn (levelMem C (S i)) x (lower C i) := by
  rw [lowerStage]
  intro x t f g
  obtain ⟨b,h,w⟩ := C.regular i t (((C.frame _).maps _ _ _).mp (maps.mpr g))
  exact ⟨⟨b,(C.frame _).trans _ (lower C i).property _ h⟩,h,
    fun _ _ u => w _ _ (((C.frame _).graph _ _ _).mp u)⟩

def other (i : A.NatIn) : LevelObj C (S i) → C.Ground := fun x => C.act i (inn C _ x)

theorem otherHeight (i : A.NatIn) : other C i (lower C i) = C.height (S i) :=
  C.act_height (le_refl i)

theorem otherRestricted (i : A.NatIn) :
    Collapse.Restricted (levelMem C (S i)) C.mem (inn C (S i)) (other C i) := by
  intro V
  obtain ⟨g,_,h⟩ := C.graph_ground i (inn C _ V)
  exact ⟨g,fun x m w => (h _ w).trans (and_iff_right ((C.groundMap _).mem x V |>.mp m))⟩

end
end YarnBridge
