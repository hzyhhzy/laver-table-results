import F1PA.TableSyntax
/-! Propagate agreement along the chain by internal induction.
The tables at the two ends can be chosen independently. -/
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


structure Adjacent (C : Chain A l v k) : Prop where
  outer : ∃ W, Frame r W ∧ r v W
  step : ∀ i N L, NatSet r N → Lang r N L → Coherent r N L (C.part i) (C.part (S i))

variable {C} (Tg : C.Adjacent)
include Tg

omit [IsPA M] Tg in
theorem table (C : Chain A l v k) (i : M) (p : NatSet r N) (u : Lang r N L) : ∃ B, Table r N (C.part i) L B := by
  have f : Frame r v := ⟨A.U,l,C.lim,C.rank⟩
  exact f.satisfaction (C.inside _) p u

omit [IsPA M] in
theorem large_table (p : NatSet r N) (u : Lang r N L) : ∃ B, Table r N v L B := by
  obtain ⟨_,f,d⟩ := Tg.outer
  exact f.satisfaction d p u

theorem compare (p : NatSet r N) (u : Lang r N L) (h : le i n) :
    Coherent r N L (C.part i) (C.part n) := by
  let P := fun n => le i n → ∀ D, Part r k (A.bar n) D → Coherent r N L (C.part i) D
  have d : Local r (Root A.bar) P := by
    unfold P
    apply Local.imp (Local.leM A (.const _) (Var.root _))
    apply Local.all
    exact (Local.part k (Var.root A.bar).wk (Var.top _)).imp (local_coherent _ _ _ (Var.top _))
  suffices P n from this h _ (C.isPart _)
  apply A.induct d
  · intro e D a
    rw [← C.unique _ a,LTF.A.Model.le_antisymm e (zero_le i)]
    exact Coherent.refl A.U u
  intro t ih e D a
  rw [← C.unique _ a]
  rcases e with e|rfl
  · obtain ⟨B,w⟩ := C.table t p u
    have b := lt_succ.mp e
    intro x j f g l r y q
    exact (ih b _ (C.isPart _) x j f B l w y q).trans
      (Tg.step t N L p u x (j.weaken (C.monotone b)) B g w r y q)
  exact Coherent.refl A.U u

end Chain

end
end F1PA.Sets

