import F1PA.Period

/-! A direct alternative to the zero-bit count in §24.1. For u=2^b
and u < a < 2u, the value at u in the table of size 4u reduces to 2u.
If it were not 4u, there could have been no earlier return, and the
value would be at least a+u > 2u. This forces the long diagonal. -/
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

theorem prefix_growth (h : Look d a b c) (ad : lt a d)
    (no : ∀ x, le x b → ¬ Look d a x d) : le (add a b) c := by
  let P := fun t => lt (num 0) t → le t b → ∃ v, Look d a t v ∧ le (add a t) v
  have D : Definable P := by
    unfold Definable P
    apply dp_imp (dp_lt (dt_const _) (dt_var 0))
    apply dp_imp (dp_le (dt_var 0) (dt_const _))
    apply dp_ex
    exact dp_and (app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _) (dt_var 1) (dt_var 0)))
      (dp_le (dt_add (dt_const _) (dt_var 1)) (dt_var 0))
  suffices P b by
    obtain ⟨_,v,e⟩ := this h.right.1 (le_refl _)
    exact v.unique h ▸ e
  apply induction_on b D
  · exact fun e => (lt_irrefl _ e).elim
  intro i ih _ l
  rcases zero_le i with pi|eq
  · have j := lt_of_lt_of_le (lt_succ_self _) l
    obtain ⟨t,q,g⟩ := ih pi (le_of_lt j)
    have td : lt t d := by
      rcases q.bounds.2 with e|e
      · exact e
      exact (no i (le_of_lt j) (e ▸ q)).elim
    obtain ⟨r,s,x⟩ := look_total q.bounds.1 q.bounds.2 (zero_lt_succ _) (succ_le_of_lt ad)
    exact ⟨r,look_step ad (lt_of_lt_of_le j h.right.2) q s,
      by rw [add_succ]; exact succ_le_of_lt (lt_of_le_of_lt g (x td))⟩
  · subst i
    rw [←numeral]
    exact ⟨_,look_one h.left.1 ad,le_refl _⟩

theorem half_size (b : M) : size (S b) = add (size b) (size b) := two_pow_succ _
theorem less_double (b : M) : lt (size b) (size (S b)) := pow_lt_pow_two (lt_succ_self b)

theorem middle_return (lo : lt (size b) a) (hi : lt a (size (S b))) :
    Look (size (S (S b))) a (size b) (size (S (S b))) := by
  have pa := lt_trans (two_pow_pos _) lo
  have bh := less_double b
  have hi' := lt_trans hi (less_double _)
  have q : Look (size (S b)) a (size b) (size (S b)) := by
    obtain ⟨c,q,g⟩ := look_total pa (.inl hi) (two_pow_pos _) (.inl bh)
    have t := g hi
    rw [half_size] at q ⊢
    rcases half_last (two_pow_pos b) (last b) q (red_small (Valid.top (two_pow_pos _))) with e|e
    · rw [e] at t; exact (lt_asymm lo t).elim
    · exact e ▸ q
  obtain ⟨c,h,_⟩ := look_total pa (.inl hi') (two_pow_pos _) (.inl (lt_trans bh (less_double _)))
  have r := h
  rw [half_size] at r
  obtain ⟨x,hx,m⟩ := projection (two_pow_pos (S b)) (last _) r _ _
    (red_small q.left) (red_small q.right)
  have eq := m.unique q
  subst x
  rcases hx.2 with e|e
  · subst c
    have g := prefix_growth h hi' (fun _ j => no_early_return h (less_double _) j)
    rw [half_size] at g
    exact (not_lt_of_le g (add_lt_add_right lo _)).elim
  · change c = add (size (S b)) (size (S b)) at e
    rw [←half_size] at e
    exact e ▸ h

theorem middle_step (lo : lt (size b) a) (hi : lt a (size (S b))) :
    Look (size (S (S b))) a (S (size b)) (S a) :=
  look_step (lt_trans hi (less_double _)) (lt_trans (less_double _) (less_double _))
    (middle_return lo hi) (look_top (Valid.succ (lt_trans hi (less_double _))))

theorem diagonal_row (b : M) (u : M) (pu : lt (num 0) u) (ub : le u (size b)) :
    Look (size (S (S b))) (size b) u (add (size b) u) := by
  let d := size (S (S b))
  let m := size b
  have md : lt m d := lt_trans (less_double b) (less_double _)
  let P := fun t => lt (num 0) t → le t m → Look d m t (add m t)
  have D : Definable P := by
    unfold Definable P
    apply dp_imp (dp_lt (dt_const _) (dt_var 0))
    apply dp_imp (dp_le (dt_var 0) (dt_const _))
    exact app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _) (dt_var 0)
      (dt_add (dt_const _) (dt_var 0)))
  suffices P u from this pu ub
  apply induction_on u D
  · exact fun p => (lt_irrefl _ p).elim
  intro i ih _ l
  rcases zero_le i with pi|e
  · have im := lt_of_lt_of_le (lt_succ_self _) l
    have mi : lt (add m i) (size (S b)) := by rw [half_size]; exact add_lt_add_left im m
    rw [add_succ]
    exact look_step md (lt_trans im md) (ih pi (.inl im))
      (middle_step (lt_add_of_pos_right m pi) mi)
  · subst i
    rw [add_succ,add_zero,←numeral 0]
    exact look_one (two_pow_pos _) md

theorem diagonal (b : M) : Look (size (S (S b))) (size b) (size b) (size (S b)) := by
  have e := diagonal_row b (size b) (two_pow_pos _) (le_refl _)
  rw [←half_size] at e
  exact e

end
end F1PA.Machine

