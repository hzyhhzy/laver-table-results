import ThirdWord

/-! The first threshold is attained with equality, and equals the finite action plus one. -/
set_option autoImplicit false
namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower FiniteTable

section
variable (F : BinaryFamily) (m : Nat)
local notation "f" => act F m

/-- Strict unsaturation at any one order pins down the least order. -/
theorem threshold {a x : Nat} (live : f a x < m) :
    (F (f a x + 1)).mul a (2^x) ≠ 0 ∧
    ∀ i, i < f a x + 1 → (F i).mul a (2^x) = 0 := by
  constructor
  · exact (le_act_iff F m a x _ live).not.mp (Nat.not_succ_le_self _)
  · intro i hi
    exact (le_act_iff F m a x i (by omega)).mp (Nat.le_of_lt_succ hi)

end

theorem threshold_exact {a d k : Nat} (v : 2^k ≤ period d a)
    (u : ∀ e, e < d → period e a < 2^k) : period d a = 2^k := by
  apply Nat.le_antisymm _ v
  cases d with
  | zero =>
    have hv := (tables 0).firstZero_le_of_zero (period_spec 0 a) (by decide : 0 < 2^0)
      (by rw [← (tables 0).mul_mod_right a (2^0), Nat.mod_self, (tables 0).mul_zero])
    exact hv.trans (Nat.one_le_pow _ _ (by decide))
  | succ d =>
    have small := u d (Nat.lt_succ_self d)
    obtain ⟨j,_,hj⟩ := period_is_power_two tables d a _ (period_spec d a)
    rw [hj] at small
    have h : j < k := lt_of_not_ge (fun r => Nat.not_le_of_gt small
      (Nat.pow_le_pow_right (by decide) r))
    rcases period_stays_or_doubles (tables (d+1)) (tables d)
      (period_spec (d+1) a) (period_spec d a) with eq | dbl
    · exact (v.not_gt (eq.trans_lt (u _ (Nat.lt_succ_self _)))).elim
    · rw [dbl,hj,Nat.mul_comm,← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) h

def FirstAt (a p d : Nat) := period d a = p ∧ ∀ r < d, period r a < p

theorem nonzero_iff_cross (a k d : Nat) :
    (tables d).mul a (2^k) ≠ 0 ↔ 2^(k+1) ≤ period d a := by
  obtain ⟨m,_,eq⟩ := period_is_power_two tables d a _ (period_spec d a)
  constructor
  · intro w
    have high : k < m := lt_of_not_ge (fun t => w
      (((tables d).firstZero_iff_mod (period_spec d a) _).mpr
        (Nat.mod_eq_zero_of_dvd (eq.symm ▸ Nat.pow_dvd_pow 2 t))))
    rw [eq]
    exact Nat.pow_le_pow_right (by decide) high
  · intro h z
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)).not_ge
      (h.trans ((tables d).firstZero_le_of_zero (period_spec d a) (Nat.one_le_pow _ _ (by decide)) z))

theorem cross_action {a k m : Nat} (h : act tables m a k < m) :
    FirstAt a (2^(k+1)) (act tables m a k + 1) := by
  obtain ⟨top,prev⟩ := threshold tables m h
  have b := (nonzero_iff_cross a k _).mp top
  have low (r : Nat) (l : r < act tables m a k + 1) : period r a < 2^(k+1) :=
    lt_of_not_ge fun t => (nonzero_iff_cross a k _).mpr t (prev _ l)
  exact ⟨threshold_exact b low,low⟩

theorem FirstAt.unique {a p s t : Nat} (x : FirstAt a p s) (y : FirstAt a p t) : s = t :=
  Nat.le_antisymm (le_of_not_gt fun w => (x.2 _ w).ne y.1)
    (le_of_not_gt fun w => (y.2 _ w).ne x.1)


theorem first_word {m : Nat} (live : Third.cut tables m < m) :
    IsLeast {i | word i ≠ 0} (Third.cut tables m + 1) := by
  refine ⟨fun he => Nat.not_succ_le_self _ ((word_test _ m live).mpr he), ?_⟩
  intro i hi
  exact Nat.lt_of_not_ge fun v => hi ((word_test i m (v.trans live.le)).mp v)

end Q5Bounds.ThirdBarrier
