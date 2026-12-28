import F1PA.Valuation
import LTF.H.Length

/-! In an arbitrary model of PA, factor a positive entry as a power of
two times an odd factor. The coding-pair uniqueness theorem does the
arithmetic work, without assuming that any of the factors is standard. -/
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

theorem factors (h : lt (num 0) a) : ∃ t u, a = pair t u := by
  rcases LTF.H.zero_or_pair a with e|e
  · exact (lt_irrefl _ (e ▸ h : lt (num 0) (num 0 : M))).elim
  exact e

theorem pair_power (i : M) : pair i (num 0) = size i := by
  unfold pair size
  rw [mul_zero,←numeral,mul_one]

theorem mul_pair (i u j v : M) : mul (pair i u) (pair j v) =
    pair (add i j) (add (mul u (S (mul (num 2) v))) v) := by
  let V := S (mul (num 2) v)
  have e : mul (S (mul (num 2) u)) V = S (mul (num 2) (add (mul u V) v)) := by
    rw [succ_mul,mul_assoc,mul_add,← add_succ]
  unfold pair
  rw [pow_add,mul_assoc,←mul_assoc (S _) (pow _ _) _,mul_comm (S _) (pow _ _),
    mul_assoc,mul_assoc,e]

theorem power_factor (h : mul a b = size z) : ∃ i, a = size i := by
  have pa : lt (num 0) a := by
    rcases zero_le a with p|p
    · exact p
    subst a; rw [zero_mul] at h; exact (lt_irrefl _ (h.symm ▸ two_pow_pos z : lt (num 0) (num 0 : M))).elim
  have pb : lt (num 0) b := by
    rcases zero_le b with p|p
    · exact p
    subst b; rw [mul_zero] at h; exact (lt_irrefl _ (h.symm ▸ two_pow_pos z : lt (num 0) (num 0 : M))).elim
  obtain ⟨i,u,rfl⟩ := factors pa
  obtain ⟨j,v,rfl⟩ := factors pb
  rw [mul_pair,← pair_power] at h
  have g := (pair_inj h).2
  have u0 : le u (num 0) := g ▸ le_trans (le_mul_of_pos_right u (zero_lt_succ _)) (le_add_right _ _)
  rw [le_antisymm u0 (zero_le u)]
  exact ⟨_,pair_power _⟩

theorem pair_exact (t u : M) : Multiple t (pair t u) ∧ ¬ Multiple (S t) (pair t u) := by
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro ⟨y,e⟩
  unfold size pair at e
  rw [pow_succ,mul_assoc] at e
  exact oddEven u y (mul_left_cancel (two_pow_pos _) e)

theorem binary (p : lt (num 0) c) (h : lt c (size z)) :
    ∃ t, lt t z ∧ Multiple t c ∧ ¬ Multiple (S t) c := by
  obtain ⟨t,u,rfl⟩ := factors p
  refine ⟨t,?_,pair_exact _ _⟩
  rcases lt_trichotomy t z with e|e|e
  · exact e
  · subst z
    exact (not_lt_of_le (le_mul_of_pos_right _ (zero_lt_succ _)) h).elim
  exact (not_lt_of_le (le_trans (pow_le_pow_two (le_of_lt e))
    (le_mul_of_pos_right _ (zero_lt_succ _))) h).elim

theorem exact_unique (h : Multiple t c) (n : ¬ Multiple (S t) c)
    (d : Multiple u c) (e : ¬ Multiple (S u) c) : t = u := by
  rcases lt_trichotomy t u with l|l|l
  · exact (n (d.down (succ_le_of_lt l))).elim
  · exact l
  exact (e (h.down (succ_le_of_lt l))).elim

end
end F1PA.Machine

