import YarnBridge.GroundNumbers
import YarnBridge.ForceBounds
import YarnHu.LTF.CHOICE.CollapseRecovery

/-! At any generic critical stage satisfying the two conclusions of stabilization, the original challenge rules out an internal elementary self-embedding. -/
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

variable {P : Poset C.mem} {H : P.Cond → Prop} (J : P.Context H)

namespace Extension

abbrev d (i : A.NatIn) := J.check (groundBase C) (C.height i)
abbrev V (i : A.NatIn) := (J.base (groundBase C)).stage (d C J i)
abbrev R (i : A.NatIn) := Rel J.mem (V C J i)

theorem lim (i : A.NatIn) : LTF.G.Limit J.mem (d C J i) :=
  J.checkLimit (groundBase C) _ (limit.mp (C.ground_limit i))

theorem rank (i : A.NatIn) : Level J.mem (d C J i) (V C J i) :=
  stage.mpr ((J.base (groundBase C)).stageAt (lim C J i).1)

theorem frame (i : A.NatIn) : Frame J.mem (V C J i) :=
  ⟨(extensionPA C J).U,_,limit.mpr (lim C J i),rank C J i⟩

theorem member (i : A.NatIn) : J.mem (J.check (groundBase C) (omega C)) (V C J i) :=
  (rank C J i).contains (extensionPA C J).U (lim C J i).1.1 _
    (((J.initial (groundBase C)).edge _ _).mp (below C i))

def Strong (i : A.NatIn) :=
  ∀ x, J.mem x (V C J i) → Collapse.RegularOn J.mem x (d C J i)

def Ordered (i : A.NatIn) := ∀ x, ∃ W, Collapse.WellOrdered (R C J i) x W

theorem close {i : A.NatIn} (st : Strong C J i) : Numeric.Closed J.mem (V C J i) :=
  closed (J.base (groundBase C)) (extensionPA C J).U (lim C J i) st

theorem zf {i : A.NatIn} (st : Strong C J i) : PureZF (R C J i) :=
  Numeric.rank_pure (extensionPA C J) (frame C J i) (member C J i) (close C J st)

theorem ac {i : A.NatIn} (st : Strong C J i) (o : Ordered C J i) : ChoiceIn (R C J i) :=
  choice (sets (zf C J st) (frame_covers (frame C J i))) o

theorem no_i3 {i : A.NatIn} (bad : ArrayRows.Model.BadReal A)
    (st : Strong C J i) (o : Ordered C J i) : ¬ I3 (R C J i) := by
  obtain ⟨q,_,g,t⟩ := keep C J bad
  exact Numeric.rank_no_i3 (extensionPA C J) (frame C J i) (member C J i)
    (close C J st) q g t (ac C J st o)

end Extension

end
end YarnBridge
