import EndpointAssembly

/-! Only the corner decompositions of the odd old columns need to be
    supplied. The even-column residues and additions, the absence of a
    wrap at the old degree, and positivity at the midpoint are derived. -/

set_option autoImplicit false
set_option exponentiation.threshold 2048
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

/-- Projection of the entire geometric row to degree N. -/
theorem geometric_parity (F : BinaryFamily) {N t : Nat} (two : 2 ≤ N) (within : N ≤ t) (r : Nat) :
    (F t).mul (2^N-3) r % 2^N = if r%2=0 then 0 else 2^N-2 := by
  let g := 2^N-3
  have big : 4 ≤ 2^N := Nat.pow_le_pow_right (by decide : 0 < 2) two
  have zero : (F N).mul g 2 = 0 := by
    have proj := (F (N+1)).projection (F N) (Nat.pow_dvd_pow 2 (Nat.le_succ N)) g 2
    change (F (N+1)).mul (2^N-3) 2 % 2^N = _ at proj
    rwa [row_minus_three_at_two F N two, Nat.mod_self, eq_comm] at proj
  change (F t).mul g r % 2^N = _
  rw [(F t).projection (F N) (Nat.pow_dvd_pow 2 within), (F N).reduce_period zero]
  by_cases even : r%2=0
  · rw [even, if_pos rfl, (F N).mul_zero]
  · have odd : r%2=1 := by omega
    rw [if_neg even, odd, (F N).mul_one, Nat.mod_eq_of_lt (by dsimp [g]; omega)]
    dsimp [g]; omega

private theorem aligned_room {q a cap : Nat} (divA : q ∣ a) (divCap : q ∣ cap)
    (below : a < cap) : a+q ≤ cap := by
  obtain ⟨i,rfl⟩ := divA
  obtain ⟨j,rfl⟩ := divCap
  have lt := Nat.lt_of_mul_lt_mul_left below
  simpa only [Nat.mul_succ] using Nat.mul_le_mul_left q (Nat.succ_le_of_lt lt)

/-- The data of two successive corners at the old degree, only for odd
    r; the midpoint itself need not occur in the inputs. -/
def OddCornersAt (t : Nat) : Prop := ∀ r, 1 ≤ r → r < midpointColumn → r%2=1 →
  ∀ i, 1 ≤ i → i ≤ geometricRow →
    ∃ c : SliceCorners t 256 (oldEntry t geometricRow r) i,
      c.p+c.w ≤ t ∧ ∃ m : Nat, 0 < m ∧ c.w=256^m

abbrev OddDiagonalCorners : Prop := OddCornersAt targetIndex


end Gamma11
