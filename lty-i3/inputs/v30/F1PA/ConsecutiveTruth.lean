import F1PA.InitialCoherence
/-! Agreement for all adjacent levels follows by internal induction
from an initial fixed segment and the action on consecutive ranks. -/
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


theorem coherent_local (N L : X) {a b : I → X} (d : Var Γ b) (e : Var Γ a) :
    Local r Γ (fun i => Coherent r N L (b i) (a i)) := by
  unfold Coherent
  apply Local.all
  apply Local.imp (Local.maps (Var.top _) (.const _) d.wk)
  apply Local.all; apply Local.all
  apply Local.imp (Local.table _ _ d.wk.wk.wk (Var.use (More.prev More.this)))
  apply Local.imp (Local.table _ _ e.wk.wk.wk (Var.top _))
  apply Local.all
  apply Local.imp (Local.mem (Var.top _) (.const _))
  apply Local.iff
  · exact Local.at_ (Var.use (More.prev (More.prev More.this))) (Var.top _)
      (Var.use (More.prev (More.prev (More.prev More.this))))
  exact Local.at_ (Var.use (More.prev More.this)) (Var.top _)
    (Var.use (More.prev (More.prev (More.prev More.this))))

theorem adjacent (outer : ∃ W, Frame r W ∧ r v W) (frame : ∀ i, Frame r (C.part i))
    (base : ∃ F U V, RankMap r F U V ∧ At r F (C.part (num 0)) (C.part (S (num 0))) ∧
      ∀ x, r x (C.part (num 0)) → At r F x x)
    (jump : ∀ i, ∃ F U V, RankMap r F U V ∧ At r F (C.part i) (C.part (S i)) ∧
      At r F (C.part (S i)) (C.part (S (S i)))) : C.Adjacent := by
  refine ⟨outer,?_⟩
  intro i N L hn hl
  let P := fun i => ∀ D, Part r k (A.bar i) D → ∀ z, Succ r (A.bar i) z →
    ∀ E, Part r k z E → Coherent r N L D E
  have d : Local r (Root A.bar) P := by
    unfold P
    apply Local.all
    apply Local.imp (Local.part _ (Var.root A.bar).wk (Var.top _))
    apply Local.all
    apply Local.imp (Local.succ (Var.root A.bar).wk.wk (Var.top _))
    apply Local.all
    apply Local.imp (Local.part _ (Var.top id).wk (Var.top _))
    exact coherent_local _ _ (Var.top id).wk.wk (Var.top _)
  have back : ∀ j, Coherent r N L (C.part j) (C.part (S j)) → P j := by
    intro j h D a z s E b
    have e := s.unique A.U (A.next j)
    subst z
    rwa [← C.unique _ a,← C.unique _ b]
  suffices P i from this _ (C.isPart _) _ (A.next i) _ (C.isPart _)
  apply A.induct d
  · apply back
    obtain ⟨_,_,_,R,t,f⟩ := base
    exact R.fixed_coherent A (frame _) (frame _) t f hn hl
  intro j ih
  apply back
  obtain ⟨_,_,_,R,t,f⟩ := jump j
  have a := R.fixes_language A (R.elem.1.1.dom t) (frame _) (R.elem.1.2 _ _ t) (frame _) hn hl
  exact (R.coherent A (R.fixes_nat A hn) a t f).mp
    (ih _ (C.isPart _) _ (A.next j) _ (C.isPart _))

end Chain

end
end F1PA.Sets

