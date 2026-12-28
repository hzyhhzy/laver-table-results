import F1PA.UnionChain
/-! Every internally finite tuple of elements of the union is
contained in one member of the chain, even when it has no external
finite listing. -/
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

variable {D E Y Z B U V W F H J L N P Q R T : X}

namespace Chain
variable (C : Chain A l v k) [IsPA M]


def InitialRange (r : X → X → Prop) (a z D : X) :=
  ∀ j x, r j z → At r a j x → r x D

omit [IsPA M] in
theorem range_def (A : Presentation r w M) (a k : X) :
    Local r (Root A.bar) (fun i => ∃ n D, Part r k (A.bar n) D ∧ InitialRange r a (A.bar i) D) := by
  unfold InitialRange
  apply Local.existsM A
  apply Local.ex
  apply Local.both (Local.part k (Var.top A.bar).wk (Var.top _))
  apply Local.all; apply Local.all
  have J := (Var.top (Γ:=More (More (Root A.bar) A.bar) id) (id (α:=X))).wk (b:=id (α:=X))
  exact (Local.mem J (Var.root A.bar).wk.wk.wk.wk).imp
    ((Local.at_ (.const _) J (Var.top _)).imp (Local.mem (Var.top _) (Var.use (More.prev (More.prev More.this)))))

theorem contains (C : Chain A l v k) (p : NatSet r N) (s : Maps r a N v) :
    ∃ i, Maps r a N (C.part i) := by
  obtain ⟨b,rfl⟩ := A.full _ ((A.omega _).mpr p)
  let P := fun i => le i b → ∃ n D, Part r k (A.bar n) D ∧ InitialRange r a (A.bar i) D
  have h : Local r (Root A.bar) P :=
    (Local.leM A (Var.root _) (.const _)).imp (range_def A a k)
  suffices P b by
    obtain ⟨i,D,e,u⟩ := this (le_refl _)
    exact ⟨i,by rw [C.unique _ e]; exact ⟨s.1,fun j x t => u _ _ (s.1.dom t) t⟩⟩
  apply A.induct h
  · exact fun _ => ⟨num 0,_,C.isPart _,fun _ _ e => (A.zero _ e).elim⟩
  intro i ih q
  have d := lt_of_lt_of_le (lt_succ_self i) q
  obtain ⟨n,D,e,t⟩ := ih (le_of_lt d)
  obtain ⟨x,g⟩ := s.1.get ((A.order _ _).mpr d)
  obtain ⟨m,b⟩ := C.cover (s.2 _ _ g)
  refine ⟨add n m,_,C.isPart _,?_⟩
  intro j y u p
  rcases (A.next _ _).mp u with l|rfl
  · have o := t _ _ l p
    rw [← C.unique _ e] at o
    exact C.monotone (le_add_right ..) _ o
  rw [s.1.unique p g]
  exact C.monotone (le_add_left ..) _ b

end Chain

end
end F1PA.Sets

