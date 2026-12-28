import YarnI3.SegReduction
import F1PA.OmegaPA
import F1PA.FiberMinimum
import F1PA.PowerFix
import F1PA.TraceWidth
import F1PA.AdjacentFormula

/-! Use the internal serial version of width one. All stages, powers and ranks are indexed by the given world's omega. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace FiniteLift
open scoped F1PA.Sets.World
open LTF.A.Model (num S le lt add lt_succ_self le_refl)
open ArrayRows.Model
variable {A : World X}
attribute [local instance] World.pa

structure Witness (A : World X) where
  l : X
  v : X
  j : X
  k : X
  p : X
  data : Core A.rel A.w l v j k p
  stop : ¬ ∃ d, Serial A.rel (num 1 : A.NatIn).val A.w k p d

theorem witness (h : SegOne A) : Nonempty (Witness A) := by
  obtain ⟨_,_,w,l,v,j,k,p,c,no⟩ := no_serial A.U _ h
  have e : w = A.w := F1PA.Sets.ext A.U fun x => (c.1 x).trans (A.W x).symm
  subst w
  exact ⟨⟨l,v,j,k,p,c,no⟩⟩

namespace Witness
variable (C : Witness A)

def κ (i : A.NatIn) := (C.data.orbit.1.1.get i.property).choose
def power (i : A.NatIn) := (C.data.powers.1.get i.property).choose

theorem point (i : A.NatIn) : At A.rel C.k i.val (C.κ i) :=
  (C.data.orbit.1.1.get i.property).choose_spec
theorem term (i : A.NatIn) : At A.rel C.p i.val (C.power i) :=
  (C.data.powers.1.get i.property).choose_spec

theorem bound (i : A.NatIn) : Bound A.rel C.k i.val (num 1 : A.NatIn).val (C.κ (S i)) :=
  ⟨(S i).val,(A.presentation.plus i (num 1) _).mpr rfl,C.point _⟩

theorem high (i : A.NatIn) : A.rel (C.κ i) C.l := C.data.orbit.1.2 _ _ (C.point i)
theorem lim (i : A.NatIn) : Limit A.rel (C.κ i) :=
  C.data.limits A.presentation (i := i) (C.point _)
theorem up (i : A.NatIn) : A.rel (C.κ i) (C.κ (S i)) :=
  C.data.increasing A.presentation (lt_succ_self i) (C.point i) (C.point _)

theorem elem (i : A.NatIn) : Elem A.rel (C.power i) C.v C.v :=
  C.data.element A.presentation (i := i) (C.term i)

theorem shift (i : A.NatIn) : At A.rel (C.power i) (C.κ i) (C.κ (S i)) :=
  C.data.shift A.presentation (le_refl i) (C.term i) (C.point i) (C.point (S i))

theorem rank (i : A.NatIn) : ∃ v, Level A.rel (C.κ i) v :=
  C.data.2.2.2.1.lower A.U C.data.2.1.1 (C.high i)

def V (i : A.NatIn) := (C.rank i).choose

theorem level (i : A.NatIn) : Level A.rel (C.κ i) (C.V i) := (C.rank i).choose_spec

theorem fixed (i : A.NatIn) (x : X) (h : A.rel x (C.V i)) : At A.rel (C.power i) x x :=
  C.data.power_fixes_rank A.presentation (i := i) (C.point i) (C.level i) (C.term i) x h

theorem next_level (i : A.NatIn) : At A.rel (C.power i) (C.V i) (C.V (S i)) :=
  C.data.power_level A.presentation (i := i) (C.point _) (C.point _) (C.level _) (C.level _) (C.term _)
end Witness

end FiniteLift

end
end YarnI3
