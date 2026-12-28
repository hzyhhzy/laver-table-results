import YarnI3.CriticalRanks
import F1PA.UnionChain

/-! A fixed external formula can be carried through all, including nonstandard, stages by separation followed by internal induction. -/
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

namespace Witness
variable (C : Witness A)

open LTF.A.Model (le_antisymm zero_le lt_succ)

def chain : Chain A.presentation C.l C.v C.k where
  lim := C.data.2.1
  rank := C.data.2.2.2.1
  seq := C.data.orbit.1
  unbounded a h := by
    obtain ⟨i,hi,b,k,u⟩ := C.data.orbit.2.2.2 a h
    exact ⟨⟨i,hi⟩,b,k,u⟩
  asc i a b h e := C.data.increasing A.presentation (lt_succ_self i) h e
  part := C.V
  isPart i := ⟨_,C.point i,C.level i⟩

theorem test_set (P : PureZF r) (u : X) (b : Nat → X) (p : Fm) :
    ∃ d, ∀ D, r D d ↔ r D u ∧ confined r D b p := by
  have e (D : X) (a : Nat → X) : Holds r (reserve D a) (boundedFm p) ↔ confined r D a p := by
    induction p generalizing a with
    | eq i j | mem i j => rfl
    | neg p h => exact not_congr (h a)
    | imp p q h k => exact imp_congr (h a) (k a)
    | all i p h =>
      have q (x : X) : setAt (reserve D a) (i+1) x = reserve D (setAt a i x) := by
        funext j
        cases j <;> simp [reserve,setAt]
      have t (x : X) : setAt a i x i = x := by simp [setAt]
      simp only [boundedFm,Holds,confined,q,reserve,t]
      exact forall_congr' fun x => imp_congr Iff.rfl (h _)
  have q (x : X) : setAt (reserve u b) 0 x = reserve x b := by
    funext n
    cases n <;> simp [reserve,setAt]
  apply F1PA.Sets.cut P u (i:=N 0) (s:=reserve u b) (φ:=fun _ => N (boundedFm p).code)
  exact fun x => ⟨boundedFm p,rfl,by rw [q]; exact e _ _⟩

theorem carry {i j : A.NatIn} (h : le i j) (b : Nat → X) (hb : ∀ n, A.rel (b n) (C.V i))
    (p : Fm) : confined A.rel (C.V i) b p ↔ confined A.rel (C.V j) b p := by
  obtain ⟨d,H⟩ := test_set A.U C.v b p
  have W (t : A.NatIn) := (H (C.V t)).trans (and_iff_right (C.chain.inside t))
  let R := fun t => le i t → ∀ D, Part A.rel C.k (A.presentation.bar t) D →
    (A.rel (C.V i) d ↔ A.rel D d)
  have L : Local A.rel (Root A.presentation.bar) R := by
    unfold R
    apply Local.imp (Local.leM A.presentation (.const _) (Var.root _))
    apply Local.all
    exact (Local.part C.k (Var.root A.presentation.bar).wk (Var.top _)).imp
      ((Local.mem (.const _) (.const _)).iff (Local.mem (Var.top _) (.const _)))
  have J : R j := by
    apply A.presentation.induct L
    · intro g D e
      rw [← C.chain.unique _ e,le_antisymm g (zero_le _)]
      exact Iff.rfl
    intro t ih g D e
    rw [← C.chain.unique _ e]
    rcases g with g|rfl
    · have l := lt_succ.mp g
      refine (ih l _ (C.chain.isPart t)).trans ((W t).trans (Iff.trans ?_ (W (S t)).symm))
      exact C.data.adjacent_formula A.presentation (i:=t) (C.point _) (C.point _)
        (C.level _) (C.level _) b (fun n => C.chain.monotone l _ (hb n)) p
    exact Iff.rfl
  exact (W i).symm.trans ((J h _ (C.chain.isPart _)).trans (W j))

end Witness

end FiniteLift

end
end YarnI3
