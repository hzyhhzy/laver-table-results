import SuffixCross
/-! A nonzero upper-table lift of any old zero forces every later
generator in the same window to stay low on the first step. -/
set_option autoImplicit false
namespace Gamma11.Window
open LaverLowerBounds LaverLowerBounds.FiniteTable
variable {F : BinaryFamily} {k n : Nat} (w : Window F k n)

def row (a : Nat) := w.lift a - 1

theorem row_succ {a : Nat} (h : 0 < a) : w.row a + 1 = w.lift a := by
  unfold row
  have := w.lift_ne_zero h
  omega

theorem row_mod {a : Nat} (ha : 0 < a) (b : Nat) :
    (F n).mul (w.row a) b = w.val ((F k).mul (a-1) b) := by
  induction b with
  | zero => rw [(F n).mul_zero, (F k).mul_zero, w.val_zero]
  | succ b ih =>
    rw [(F n).row_recurrence, ih, w.row_succ ha,
      (F k).row_recurrence, Nat.sub_add_cancel ha, w.hom _ a,
      ← (F n).mul_mod_right _ (w.lift a),w.mod_lift]

theorem row_firstZero_iff {a : Nat} (ha : 0 < a) (b : Nat) :
    (F n).mul (w.row a) b = 0 ↔ (F k).mul (a-1) b = 0 := by
  rw [w.row_mod ha, w.val_eq_zero, Nat.mod_eq_of_lt ((F k).mul_lt _ _)]

theorem from_orbit {a y : Nat} (ha : 0 < a) (ay : a ≤ y) (hy : y < 2 ^ k)
    (b : Nat) (low : Low n ((F (n+1)).mul (w.row a) b))
    (past : w.lift y < (F (n+1)).mul (w.row a) b) :
    Low n (w.R y 1) := by
  induction b with
  | zero => rw [(F _).mul_zero] at past; omega
  | succ b ih =>
    let v := (F (n+1)).mul (w.row a) b
    have next : (F (n+1)).mul (w.row a) (b+1) = (F (n+1)).mul v (w.lift a) := by
      rw [(F (n+1)).row_recurrence,w.row_succ ha]
    rw [next] at low past
    have nz : v ≠ 0 := by
      intro eq
      rw [eq,(F _).zero_mul,Nat.mod_eq_of_lt (w.lift_lt _)] at past
      rcases Nat.eq_or_lt_of_le ay with e|l
      · rw [e] at past; omega
      · have := w.lift_mono ha l (Nat.le_of_lt hy)
        omega
    have bound : v < 2^(n+1) := (F _).mul_lt ..
    have grow := (F _).row_grows v (w.lift a) bound
    have vl : Low n v := by unfold Low at *; omega
    by_cases gt : w.lift y < v
    · exact ih vl gt
    have proj : v % 2^n = w.val ((F k).mul (a-1) b) := by
      dsimp [v]
      rw [(F _).projection (F n) (Nat.pow_dvd_pow 2 (Nat.le_succ _)),w.row_mod ha]
    obtain ⟨z,hz,ez⟩ := w.exists_lift vl proj
    have zy : z ≤ y := by
      by_cases le : z ≤ y
      · exact le
      have := w.lift_mono (by omega : 0 < y) (by omega : y < z) hz.2
      omega
    rw [ez] at low past
    exact w.cross (b := a) hz.1 zy hy low past

theorem first_on_suffix {a b : Nat} (ha : 0 < a)
    (old : (F n).mul (w.row a) b = 0) (hit : (F (n+1)).mul (w.row a) b ≠ 0)
    (y : Nat) (ay : a ≤ y) (hy : y < 2 ^ k) :
    w.R y 1 = w.lift (y+1) := by
  have p := (F (n+1)).projection (F n) (Nat.pow_dvd_pow 2 (Nat.le_succ n)) (w.row a) b
  rw [old] at p
  have exactHalf := (multiple_below_twice ((F (n+1)).mul_lt _ _) p).resolve_left hit
  apply w.R_one hy
  apply w.from_orbit ha ay hy b
  · rw [exactHalf]; exact ⟨Nat.two_pow_pos _,Nat.le_refl _⟩
  · rw [exactHalf,w.lift_small hy]; exact w.val_lt y

end Gamma11.Window
