import F1PA.AlgebraRows
/-! The target need not be a function of the trace. Only one initial
witness and a one-step lowering property are needed. -/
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


def Algebra.Descent (D : Algebra r) (g : X) : Prop :=
  ∃ B G t, r t B ∧ At r G g t ∧
    ∀ x, r x D.carrier → x ≠ D.one → ∀ t, r t B → At r G x t →
      ∃ s, r s t ∧ r s B ∧ At r G (D.op x g) s

namespace PowerSequence
variable (L : PowerSequence A D g) [IsPA M]
include L

theorem finite (h : D.Descent g) : ∃ n, L.First (size n) := by
  obtain ⟨B,G,t,tb,gt,drop⟩ := h
  let P := fun z => ∃ i : M, lt (num 0) i ∧ ∃ x, L.val i = x ∧ At r G x z
  have dp : Local r (Root id) P := by
    unfold P
    apply Local.existsM A
    apply Local.both (Local.lt A (.const _) (Var.top _))
    apply Local.ex
    apply Local.both
    · exact L.value (Var.use (More.prev More.this)) (Var.top _)
    exact Local.at_ (.const _) (Var.top _) (Var.root id).wk.wk
  obtain ⟨R,H⟩ := Local.set A.U B dp
  have base : r t R := (H t).mpr ⟨tb,num 1,zero_lt_one,_,L.first,gt⟩
  obtain ⟨b,hb,low⟩ := foundation A.U base
  obtain ⟨bb,i,pi,_,rfl,u⟩ := (H _).mp hb
  have e : L.val i = D.one := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨s,sb,sm,qs⟩ := drop _ (L.valid i) bad _ bb u
    exact low s sb ((H _).mpr ⟨sm,S i,zero_lt_succ _,_,L.step i,qs⟩)
  obtain ⟨m,hm⟩ := L.least pi e
  obtain ⟨n,rfl⟩ := First.dyadic L hm
  exact ⟨n,hm⟩

theorem First.unique {n m : M} (h : L.First m) (u : L.First n) : m = n := by
  rcases lt_trichotomy m n with v|v|v
  · exact (u.2.2 _ h.1 v h.2.1).elim
  · exact v
  exact (h.2.2 _ u.1 v u.2.1).elim

end PowerSequence
end
end F1PA.Sets
