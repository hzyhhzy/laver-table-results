import F1PA.Binary

/-! Least return to the last column in every internally finite row. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}


def Period (d a t : M) := Look d a t d ∧ ∀ x, lt x t → ¬ Look d a x d

theorem period_def (d a : M) : Definable (Period d a) := by
  unfold Definable Period
  apply dp_and (app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _) (dt_var 0) (dt_const _)))
  apply dp_all; apply dp_imp (dp_lt (dt_var 0) (dt_var 1))
  exact dp_not (app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _) (dt_var 0) (dt_const _)))

variable [IsPA M]

theorem period_of_return (h : Look d a b d) : ∃ t, Period d a t := by
  let P := fun b => Look d a b d → ∃ t, Period d a t
  have u : Definable P := by
    unfold Definable P
    apply dp_imp (app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _) (dt_var 0) (dt_const _)))
    apply dp_ex
    exact app₁ (period_def _ _) (dt_var 0)
  suffices P b from this h
  apply strong_induction_on b u
  intro v prev r
  by_cases w : ∃ x, lt x v ∧ Look d a x d
  · obtain ⟨x,l,y⟩ := w
    exact prev x l y
  exact ⟨v,r,fun x l y => w ⟨x,l,y⟩⟩

theorem Period.least (h : Period d a t) (v : Look d a b d) : le t b :=
  le_of_not_lt (fun l => h.2 _ l v)

theorem Period.divides (h : Period d a t) (v : Look d a b d) :
    ∃ x, mul t x = b := by
  let P := fun b => Look d a b d → ∃ x, mul t x = b
  have u : Definable P := by
    unfold Definable P
    apply dp_imp (app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _) (dt_var 0) (dt_const _)))
    apply dp_ex; exact dp_eq (dt_mul (dt_const _) (dt_var 0)) (dt_var 1)
  suffices P b from this v
  apply strong_induction_on b u
  intro w ih r
  rcases h.least r with tw|e
  · rcases r.left.2 with ad|e
    · obtain ⟨y,hy⟩ := lt_iff_add.mp tw
      have yw : lt (S y) w := by rw [hy]; exact lt_add_of_pos_left h.1.right.1 _
      have e : le (add t (S y)) d := hy ▸ r.right.2
      obtain ⟨c,q,_⟩ := look_total r.left.1 r.left.2 (zero_lt_succ y) (le_trans (le_of_lt yw) r.right.2)
      have k := (repeat_cell ad h.1 (.inr q) e).positive (lt_trans h.1.right.1
        (lt_add_of_pos_right _ (zero_lt_succ _)))
      rw [←hy] at k
      obtain ⟨x,l⟩ := ih _ yw (k.unique r ▸ q)
      exact ⟨S x,by rw [mul_succ,l,add_comm,hy]⟩
    · subst a
      have k := h.1.unique (look_top h.1.right)
      exact (not_lt_of_le r.right.2 (k.symm ▸ tw : lt d w)).elim
  · exact ⟨num 1,by rw [mul_one,e]⟩

theorem period (v : Valid (size z) a) : ∃ t, le t z ∧ Period (size z) a (size t) := by
  have l := last z a v
  obtain ⟨p,h⟩ := period_of_return l
  obtain ⟨x,u⟩ := h.divides l
  obtain ⟨t,rfl⟩ := power_factor u
  exact ⟨t,le_of_not_lt (fun r => not_lt_of_le (h.least l) (pow_lt_pow_two r)),h⟩

theorem no_early_return (v : Look (size z) a (size b) c) (h : lt c (size z))
    (r : le t (size b)) (u : Look (size z) a t (size z)) : False := by
  obtain ⟨p,_,l⟩ := period v.left
  have pb : le p b := le_of_not_lt (fun e => not_lt_of_le
    (le_trans (l.least u) r) (pow_lt_pow_two e))
  have j := v.unique (up_zero l.1 pb (le_of_not_lt fun e =>
    not_lt_of_le v.right.2 (pow_lt_pow_two e)))
  exact lt_irrefl _ (j ▸ h : lt (size z) (size z))

end
end F1PA.Machine

