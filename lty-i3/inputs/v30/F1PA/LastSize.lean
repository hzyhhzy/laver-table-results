import F1PA.ReduceAny

/-! A finite table whose whole last column returns must have dyadic size.
No distributivity assumption is used. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}


variable [IsPA M]
theorem Residue.factor (h : Residue d a d) : ∃ t, a = mul d t := by
  obtain ⟨_,t,e⟩ := h
  exact ⟨S t,by rw [mul_succ,e]⟩

theorem Residue.plus (h : Residue d a d) : Residue d (add a d) d := by
  obtain ⟨t,e⟩ := h.factor
  exact ⟨h.1,t,by rw [e]⟩

theorem Residue.gap (h : Residue d a d) (g : Residue d b d) (ab : lt a b) :
    le (add a d) b := by
  obtain ⟨x,rfl⟩ := h.factor
  obtain ⟨y,rfl⟩ := g.factor
  have t : lt x y := by
    rcases lt_trichotomy x y with e|e|e
    · exact e
    · subst y; exact (lt_irrefl _ ab).elim
    exact (not_lt_of_le (mul_le_mul_left (le_of_lt e) d) ab).elim
  rw [←mul_succ]
  exact mul_le_mul_left (succ_le_of_lt t) _

theorem high_result (L : Last d) (h : Residue d a d) (l : le a y)
    (q : Look (add (add a d) d) y b c) (r : Residue d b d) (yd : lt y (add (add a d) d)) :
    c = add a d ∨ c = add (add a d) d := by
  obtain ⟨i,m⟩ := Residue.exists_of_pos h.1.1 q.left.1
  obtain ⟨z,v,s⟩ := divisible_projection h.1.1 L h.plus.plus q _ _ m r
  have e := s.unique (L _ m.1)
  subst z
  rcases h.gap v (lt_of_le_of_lt l (q.grow yd)) with t|t
  · exact .inr (le_antisymm q.bounds.2 (h.plus.gap v t))
  · exact .inl t.symm

theorem high_double (L : Last d) (h : Residue d a d) (l : le a y)
    (md : Last (add (add a d) d)) (yd : lt y (add (add a d) d))
    (q : Look (add (add a d) d) y d (add a d)) :
    Look (add (add a d) d) y (add d d) (add (add a d) d) := by
  let m := add (add a d) d
  have pd := h.1.1
  have pm : lt (num 0) (add a d) := lt_of_lt_of_le pd (le_add_left _ _)
  have l' := le_of_lt (lt_add_of_pos_right (add a d) pd)
  obtain ⟨c,k,_⟩ := look_total q.left.1 q.left.2 pm l'
  have e : le (add d d) m := add_le_add_right (le_add_left _ _) _
  have top := md _ q.left
  rcases high_result L h l k h.plus yd with eq|eq
  · subst c
    obtain ⟨t,r,s⟩ := synchronized q.left.1 yd (.inr q) (.inr k) d e (le_refl _)
    have et := s.unique (.inr top)
    subst t
    exact r.positive (lt_trans pd (lt_add_of_pos_right _ pd))
  · subst c
    have t := (repeat_cell yd k (.inr q) (le_refl _)).unique (.inr top)
    have bad := lt_add_of_pos_right (add a d) pd
    conv at bad => rhs; rw [←t]
    exact (lt_irrefl _ bad).elim

theorem short_period
    (q : Look m y (add d d) m) (top : Look m y m m)
    (z : M) (e : d = size z) (no : ¬ Multiple (S z) m) : Look m y d m := by
  obtain ⟨p,r⟩ := period_of_return q
  obtain ⟨v,t⟩ := r.divides q
  rw [e,←half_size] at t
  obtain ⟨i,rfl⟩ := power_factor t
  obtain ⟨x,u⟩ := r.divides top
  have iz : le i z := le_of_not_lt (fun l => no
    (Multiple.down (t:=i) (c:=m) ⟨x,u.symm⟩ (succ_le_of_lt l)))
  have p : le d m := le_trans (le_add_right _ _) q.right.2
  subst d
  obtain ⟨k,eq⟩ := add_repr iz
  subst z
  let P := fun k => le (size (add i k)) m → Look m y (size (add i k)) m
  have D : Definable P := by
    unfold Definable P
    apply dp_imp (dp_le (dt_pow (dt_const _) (dt_add (dt_const _) (dt_var 0))) (dt_const _))
    exact app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _)
      (dt_pow (dt_const _) (dt_add (dt_const _) (dt_var 0))) (dt_const _))
  suffices P k from this p
  apply induction_on k D
  · unfold P; rw [add_zero]; exact fun _ => r.1
  intro t ih h
  rw [add_succ,half_size] at h ⊢
  exact double_zero (ih (le_trans (le_add_right _ _) h)) h

end
end F1PA.Machine

