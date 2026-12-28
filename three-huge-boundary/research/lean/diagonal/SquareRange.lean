import MixedCarry
/-! A full diagonal below the square, including one extra target
height at its last input. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

def DiagonalBound (n : Nat) := NativeBound (n^n) n (grow n)

theorem square_window {n : Nat} (np : 0<n) :
    n^(n*n-1) ≤ (n^n)^(n^n) := by
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right np (Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (power_self_ge np)))

theorem square_segments {n : Nat} (sq : SquareWidth n) (lower : DiagonalBound n)
    (upper : DiagonalBound (n^n)) : Segments n (n*n) (n^(n*n-1)+1) := by
  intro t _ limit old h hl per k kh fit r rp small
  have bridge := (dia_of_native sq lower).top sq
  have kn := Nat.lt_of_le_of_lt kh hl
  obtain ⟨c,mk⟩ := get_carry old sq.positive (Nat.le_of_lt kn) fit small
  have high := Nat.pow_le_pow_right (by decide : 0<2) kh
  have inside : r<2^h := by omega
  have nz := per.2.2 r rp inside
  rcases shifted_mixed_cut sq (Nat.lt_trans mk kn) c.odd with bonus|cut
  · have above : grow n ≤ grow (n^n) :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (power_self_ge sq.positive)) _
    have native : NativeBound ((n^n)^(n^n)) (n^n) (grow n) :=
      fun i lo hi => upper i lo (Nat.le_trans hi above)
    have degree := Nat.le_trans (Nat.le_of_lt_succ limit) (square_window sq.positive)
    exact c.transfer sq sq.positive sq.next bonus.1 bonus.2
      (protect_low degree native (Nat.pos_of_ne_zero nz) ((tables t).mul_lt ..))
  · exact c.usual sq (protect_child lower bridge per inside (zero_down tables hl cut))

theorem square_full {n : Nat} (sq : SquareWidth n) (lower : DiagonalBound n)
    (upper : DiagonalBound (n^n)) : PowerRow n (n*n) (n^(n*n-1)+1) := by
  have np := sq.positive
  have room : 4≤n*n := Nat.mul_le_mul sq.two sq.two
  have smaller : n ≤ n^(n*n-1) := by
    simpa using Nat.pow_le_pow_right np (by omega : 1≤n*n-1)
  exact (square_segments sq lower upper).propagate sq.two (by omega) (Nat.le_refl _)
    (Nat.le_trans smaller (Nat.le_succ _)) (Nat.le_refl _)

theorem square_reading {n : Nat} (sq : SquareWidth n) (lower : DiagonalBound n)
    (upper : DiagonalBound (n^n)) (i : Nat) (small : i<n*n) :
    Reading (grow n) i (n^i) :=
  (square_full sq lower upper).read sq.two small
    (Nat.lt_succ_of_le (Nat.pow_le_pow_right sq.positive (by omega)))

#print axioms square_reading
end Gamma11
