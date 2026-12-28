import F1PA.FiniteApproximants
/-! A finite move that fixes all predecessors suffices to give a
limit ordinal. This is applied separately at every internal index. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}

namespace Grid
variable {G : Grid A}

variable {R : G.Rows m l k} {C : Chain A l v k} {θ : X}
namespace Approximants
variable (Z : Approximants R C θ) [IsPA M]
include Z

open LTF.B.Fm (setAt)
open Presentation (Test three at_three)

theorem frames (i : M) : Frame r (C.part i) := by
  obtain ⟨a,d,L⟩ := C.isPart i
  obtain ⟨b,e,H⟩ := C.isPart (S i)
  have ab := C.asc i _ _ d e
  obtain ⟨f,j⟩ := Z.frequent i (S G.start) (le_of_lt (lt_succ_self _))
  have k := R.shift _ _ _ j _ (zero_le _)
  rw [add_zero] at k
  have h := k _ _ d e
  have E := (Z.map j).elem
  have av := Z.dst.trans _ (E.1.2 _ _ h) _ ab
  refine ⟨A.U,a,⟨C.lim.1.lower (C.seq.2 _ _ d),?_,?_⟩,L⟩
  · have z := (Test.mem A (by decide : 1 < 2) (by decide : 0 < 2)).neg.all (by decide : 1 < 2)
    have u := z.transfer (s:=fun _ => a) (t:=fun _ => b) E (fun _ _ => h)
    simp [setAt] at u
    exact fun n => u.mp (fun x _ => n x) a av ab
  intro x xa
  have fx := Z.fixed _ _ _ _ j d _ xa
  have y := A.no_middle_test.transfer (s:=three a x x) (t:=three b x x) E
    (fun i _ => at_three h fx fx i)
  simp [three] at y
  apply Classical.byContradiction
  exact fun n => y.mp (fun z _ m k => n ⟨z,m,k⟩) a av ab xa

end Approximants
end Grid

end
end F1PA.Sets

