import F1PA.PowerSequence
import F1PA.DyadicSize

/-! Compute rows in decreasing order, columns in increasing order.
Both inductions use formulas in the ambient set model. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M] {A : Presentation r w M}

open Machine (Look Power Valid size Last)
open LTF.A.Model (num_lt le_antisymm zero_lt_one lt_iff_add succ_le_of_lt add_comm
  add_right_cancel add_left_cancel add_assoc add_zero add_succ zero_add le_add_left
  le_add_right lt_add_of_pos_right lt_add_of_pos_left lt_trichotomy lt_asymm)
variable {D : Algebra r} {m n i d : M}

namespace PowerSequence
variable (L : PowerSequence A D g) [IsPA M]

def Row (m a : M) := ∀ b c, Look m a b c → D.op (L.val a) (L.val b) = L.val c

omit [IsPA M] in
theorem row_def (m : M) {a : I → M} (h : Var Γ (fun e => A.bar (a e))) :
    Local r Γ (fun e => L.Row m (a e)) := by
  unfold Row
  apply Local.forallM A; apply Local.forallM A
  apply Local.imp (Local.look A m h.wk.wk (Var.use (More.prev More.this)) (Var.top _))
  exact L.product_def h.wk.wk (Var.use (More.prev More.this)) (Var.top _)

theorem one_row {a : M} (ad : lt a m)
    (above : ∀ t, lt a t → le t m → L.Row m t) : L.Row m a := by
  let P := fun b => ∀ c, Look m a b c → D.op (L.val a) (L.val b) = L.val c
  have dp : Local r (Root A.bar) P := by
    unfold P
    apply Local.forallM A
    apply Local.imp (Local.look A m (.const _) (Var.root _).wk (Var.top _))
    exact L.product_def (.const _) (Var.root _).wk (Var.top _)
  intro b
  change P b
  apply A.strong dp
  intro b ih c h
  rcases h.out.2.2.2.2.2.2 with ⟨rfl,_⟩|⟨_,⟨rfl,rfl⟩|⟨y,t,_,rfl,h₁,h₂⟩⟩
  · exact (lt_irrefl _ ad).elim
  · rw [L.first,L.step]
  change Look m a y t at h₁
  change Look m t (S a) c at h₂
  rw [L.step, D.ld (L.valid _) (L.valid _) L.seed, ih _ (lt_succ_self _) _ h₁,
    ← L.step, above _ (h₁.grow ad) h₁.bounds.2 _ _ h₂]

theorem table (H : L.val m = D.one) {a b c : M} (h : Look m a b c) :
    D.op (L.val a) (L.val b) = L.val c := by
  let P := fun i => ∀ a, add a i = m → L.Row m a
  have dp : Local r (Root A.bar) P := by
    unfold P
    apply Local.forallM A
    exact (Local.sumM A (Var.top _) (Var.root _).wk (.const _)).imp (L.row_def _ (Var.top _))
  obtain ⟨i,q⟩ := Machine.add_repr h.left.2
  suffices P i from this _ q _ _ h
  apply A.strong dp
  intro t ih a eq
  have am := le_add_right a t
  rw [eq] at am
  rcases am with ad|rfl
  · apply L.one_row ad
    intro u au um
    obtain ⟨j,e⟩ := Machine.add_repr um
    refine ih j ?_ u e
    apply Classical.byContradiction
    intro no
    have hm := LTF.A.Model.add_lt_add_right au t
    rw [eq, ← e] at hm
    exact not_lt_of_le (LTF.A.Model.add_le_add_left (le_of_not_lt no) _) hm
  intro u v r
  rw [H,D.unit (L.valid _),r.unique (Machine.look_top r.right)]

theorem First.last (H : L.First m) : Last m := by
  intro a h
  obtain ⟨c,q,_⟩ := Machine.look_total h.1 h.2 H.1 (le_refl _)
  have eq := L.table H.2.1 q
  rw [H.2.1,D.absorb (L.valid _)] at eq
  have e := First.reflect L H q.bounds (Valid.top H.1) (eq.symm.trans H.2.1.symm)
  exact e ▸ q

theorem First.dyadic (H : L.First m) : ∃ n, m = size n :=
  Machine.last_size H.1 (First.last L H)

end PowerSequence
end
end F1PA.Sets
