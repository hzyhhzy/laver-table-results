import F1PA.Diagonal

/-! Read the exact valuation of a diagonal entry in a larger table by
projecting to the table of size 4u. This works uniformly in the height. -/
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
theorem project_look (az : le a (size z)) (bz : le b (size z)) (zt : le z t)
    (q : Look (size z) a b c) (h : Look (size t) a b y) (u : le i z) :
    Multiple i y ↔ Multiple i c := by
  obtain ⟨m,e⟩ := add_repr zt
  subst t
  let P := fun m => ∀ y, Look (size (add z m)) a b y → (Multiple i y ↔ Multiple i c)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp (app₁ prov_def (dt_tag4 0 (dt_pow (dt_const _)
      (dt_add (dt_const _) (dt_var 1))) (dt_const a) (dt_const b) (dt_var 0)))
    exact dp_iff (app₁ (multiple_def i) (dt_var 0)) (app₁ (multiple_def i) (dt_const c))
  suffices P m from this _ h
  apply induction_on m dp
  · intro y g; rw [add_zero] at g
    rw [g.unique q]
  · intro n ih y g
    rw [add_succ,half_size] at g
    have k := le_add_right z n
    have l := pow_le_pow_two k
    obtain ⟨x,r,d⟩ := projection (two_pow_pos _) (last _) g _ _
      (red_small ⟨q.left.1,le_trans az l⟩) (red_small ⟨q.right.1,le_trans bz l⟩)
    exact (r.divides (le_trans u k)).trans (ih _ d)

theorem diagonal_high (bound : lt (S b) z) :
    ∃ c, Look (size z) (size b) (size b) c ∧
      Multiple (S b) c ∧ ¬ Multiple (S (S b)) c := by
  have p : le (size b) (size z) := pow_le_pow_two (le_of_lt (lt_trans (lt_succ_self _) bound))
  obtain ⟨c,h,_⟩ := look_total (two_pow_pos _) p (two_pow_pos _) p
  have D := diagonal b
  have v {i : M} (u : le i (S (S b))) := project_look D.left.2 D.right.2
    (succ_le_of_lt bound) D h u
  refine ⟨c,h,?_,?_⟩
  · exact (v (le_of_lt (lt_succ_self _))).mpr (Multiple.size_mul (le_refl _))
  intro d
  have e := (v (le_refl _)).mp d
  have eq := (at_top D.bounds).mp e
  have l := less_double (S b)
  rw [eq] at l
  exact lt_irrefl _ l

end
end F1PA.Machine
