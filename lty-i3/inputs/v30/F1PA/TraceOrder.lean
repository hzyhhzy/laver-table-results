import F1PA.TraceCut

/-! The ordering argument must work for nonstandard table heights. Bound
the induction by a member of ω and form the induction set by Separation. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}
open LTF.A.Model (num_lt num_inj zero_le le_of_not_lt not_lt_of_le lt_succ lt_succ_self
  lt_of_le_of_lt le_refl lt_irrefl lt_of_lt_of_le le_of_lt le_trans lt_trans)
open LaverReflection (T Z N exZ allZ inSet onSet joinZ andS impS notZ memZ eqZ atZ succZ)
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:30 " →ₛ " => joinZ impS

open LTF.A.Model (lt_trichotomy pow_zero two_pow_pos pow_lt_pow_two succ_le_of_lt)
open Machine (size)

namespace Presentation
variable (A : Presentation r w M)

theorem if_mem_cut (U : PureZF r) (w x y : X) :
    ∃ D, ∀ u, r u D ↔ r u w ∧ (r u x → r u y) := by
  apply cut U w (i:=N 3) (s:=setAt (fun _ => x) 2 y)
    (φ:=memZ (N 0) (N 1) →ₛ memZ (N 0) (N 2))
  intro t
  exact (View.mem ⟨by decide,rfl⟩ ⟨by decide,rfl⟩).imp
    (View.mem ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)

theorem bounded_induction [IsPA M] (P : X → Prop) (n : M)
    (defP : ∃ D, ∀ x, r x D ↔ r x w ∧ P x)
    (base : lt (num 0) n → P (A.bar (num 0)))
    (step : ∀ i, lt (S i) n → P (A.bar i) → P (A.bar (S i)))
    (i : M) (hi : lt i n) : P (A.bar i) := by
  obtain ⟨D,hD⟩ := defP
  suffices r (A.bar i) (A.bar n) → r (A.bar i) D from
    ((hD _).mp (this ((A.order _ _).mpr hi))).2
  apply A.induction_cut (fun u => r u (A.bar n) → r u D) (if_mem_cut A.U w _ _) _ _ i
  · exact fun h => (hD _).mpr ⟨A.mem _,base ((A.order _ _).mp h)⟩
  intro j ih p
  have l := (A.order _ _).mp p
  exact (hD _).mpr ⟨A.mem _,step j l ((hD _).mp (ih
    ((A.order _ _).mpr (lt_trans (lt_succ_self _) l)))).2⟩

end Presentation

namespace MemberTable
variable {A : Presentation r w M} {h n : M} {θ : X}
    (D : MemberTable A k p h n θ g) [IsPA M]

omit [IsPA M] in
theorem to_index (q : At r g a x) : ∃ t, a = A.bar t ∧ lt t n ∧ x = D.cp (size t) := by
  obtain ⟨t,rfl,b⟩ := A.below_bar _ (D.graph.dom q)
  exact ⟨t,rfl,b,D.graph.unique q (D.list t b)⟩

theorem at_start : D.cp (size (num 0)) = D.cp (num 1) := by
  rw [size,pow_zero]

theorem grow (C : Core r w l v j k p) {i b : M} (d : lt i b) (bn : lt b n) :
    r (D.cp (size i)) (D.cp (size b)) := by
  let x := D.cp (size i)
  suffices retain r (A.bar b) g x (A.bar (S i)) by
    obtain ⟨t,q,u⟩ := this (fun e => not_lt_of_le (succ_le_of_lt d) ((A.order _ _).mp e))
    exact D.graph.unique q (D.list b bn) ▸ u
  apply A.bounded_induction (fun u => retain r u g x (A.bar (S i))) n
    (retain_cut A.U w g x (A.bar (S i))) _ _ b bn
  · intro _ h
    exact (h ((A.order _ _).mpr (LTF.A.Model.zero_lt_succ _))).elim
  intro a an ih no
  have l : le i a := le_of_not_lt (fun h => no ((A.order _ _).mpr (LTF.A.Model.succ_lt_succ h)))
  refine ⟨_,D.list _ an,?_⟩
  rcases l with ia|ia
  · obtain ⟨t,q,u⟩ := ih (fun e => not_lt_of_le (succ_le_of_lt ia) ((A.order _ _).mp e))
    have eq := D.graph.unique q (D.list a (lt_trans (lt_succ_self _) an))
    subst t
    have sl := C.2.1.1.1 _ (C.orbit.1.2 _ _ D.height) _
      (D.inside _ (two_pow_pos _) (pow_lt_pow_two an))
    exact C.2.1.1.2.1 _ sl _ (D.successive C an) _ u
  · subst a; exact D.successive C an

include D
theorem slice (C : Core r w l v j k p) : Slice A l k n g := by
  refine ⟨⟨D.graph,?_⟩,?_,?_⟩
  · intro a x q
    obtain ⟨t,_,b,rfl⟩ := D.to_index q
    exact C.2.1.1.1 _ (C.orbit.1.2 _ _ D.height) _
      (D.inside _ (two_pow_pos _) (pow_lt_pow_two b))
  · intro a x e q
    have a0 := e.unique A.U A.zero
    subst a
    have b := (A.order _ _).mp (D.graph.dom q)
    rw [D.graph.unique q (D.list _ b),D.at_start]
    exact D.base
  · intro a b x y q t e
    obtain ⟨i,rfl,_,rfl⟩ := D.to_index q
    obtain ⟨j,rfl,l,rfl⟩ := D.to_index t
    exact D.grow C ((A.order _ _).mp e) l

end MemberTable
end
end F1PA.Sets

