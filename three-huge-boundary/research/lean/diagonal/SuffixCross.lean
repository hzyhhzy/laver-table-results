import SuffixWindow

/-! Crossing a label with a low step forces the crossed row to start low. -/
set_option autoImplicit false
namespace Gamma11.Window
open LaverLowerBounds LaverLowerBounds.FiniteTable
variable {F : BinaryFamily} {k n : Nat} (w : Window F k n)

theorem exists_lift {v y : Nat} (low : Low n v) (res : v % 2^n = w.val y) :
    ∃ z, Low k z ∧ v = w.lift z := by
  by_cases h : y % 2^k = 0
  · refine ⟨2^k,⟨Nat.two_pow_pos _,Nat.le_refl _⟩,?_⟩
    rw [w.lift_full]
    apply low_inj low ⟨Nat.two_pow_pos _,Nat.le_refl _⟩
    rw [Nat.mod_self, res, (w.val_eq_zero _).mpr h]
  · have hz : Low k (y % 2^k) := ⟨Nat.pos_of_ne_zero h,
      Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
    refine ⟨_,hz,low_inj low (w.lift_low hz) ?_⟩
    rw [res,w.mod_lift,w.val_mod]

theorem R_bound (x b : Nat) : w.R x b < 2^(n+1) := (F _).mul_lt ..

theorem R_first_low {x b : Nat} (hx : 0 < x) (low : Low n (w.R x b)) :
    Low n (w.R x 1) := by
  induction b with
  | zero =>
    have hz : w.R x 0 = 0 := by simp [R, lift_zero, (F _).mul_zero]
    unfold Low at low
    omega
  | succ b ih =>
    by_cases hz : w.R x b = 0
    · rw [w.R_succ hx,hz,(F _).zero_mul,Nat.mod_eq_of_lt (w.R_bound _ _)] at low
      exact low
    · apply ih
      have hg := (F _).row_grows (w.R x b) (w.R x 1) (w.R_bound _ _)
      rw [← w.R_succ hx] at hg
      unfold Low at *
      omega

theorem cross {x y b : Nat} (hx : 0 < x) (xy : x ≤ y) (hy : y < 2^k)
    (low : Low n (w.R x b)) (past : w.lift y < w.R x b) :
    Low n (w.R y 1) := by
  induction e : y-x using Nat.strongRecOn generalizing x b with
  | ind d ih =>
    induction b with
    | zero =>
      have hz : w.R x 0 = 0 := by simp [R,lift_zero,(F _).mul_zero]
      omega
    | succ b prev =>
      have fr := w.R_first_low hx low
      by_cases same : x = y
      · exact same ▸ fr
      have first := w.R_one (Nat.lt_of_le_of_lt xy hy) fr
      have le : w.lift (x+1) ≤ w.lift y := by
        rcases Nat.eq_or_lt_of_le (by omega : x+1 ≤ y) with h|h
        · rw [h]; exact Nat.le_refl _
        · exact Nat.le_of_lt (w.lift_mono (by omega) h (Nat.le_of_lt hy))
      have nz : w.R x b ≠ 0 := by
        intro hz
        rw [w.R_succ hx,hz,(F _).zero_mul,Nat.mod_eq_of_lt (w.R_bound _ _)] at past
        omega
      have gr := (F _).row_grows (w.R x b) (w.R x 1) (w.R_bound _ _)
      rw [← w.R_succ hx] at gr
      have oldlow : Low n (w.R x b) := by unfold Low at *; omega
      by_cases bigger : w.lift y < w.R x b
      · exact prev oldlow bigger
      obtain ⟨z,hz,ez⟩ := w.exists_lift oldlow (w.R_mod x b)
      have lt : x < z := by
        have g := (F _).row_grows (w.lift x) (w.lift b) (w.lift_lt x)
        change w.R x b = 0 ∨ w.lift x < w.R x b at g
        by_cases h : x < z
        · exact h
        rcases Nat.eq_or_lt_of_le (by omega : z ≤ x) with he|hs
        · rw [he] at ez; omega
        · have := w.lift_mono hz.1 hs (by omega)
          omega
      have zy : z ≤ y := by
        by_cases h : z ≤ y
        · exact h
        have := w.lift_mono (by omega : 0 < y) (by omega : y < z) hz.2
        omega
      have link : w.R x (b+1) = w.R z (x+1) := by
        rw [w.R_succ hx,ez,first]; rfl
      rw [link] at past low
      exact ih (y-z) (by omega) (by omega) zy low past rfl

end Gamma11.Window
