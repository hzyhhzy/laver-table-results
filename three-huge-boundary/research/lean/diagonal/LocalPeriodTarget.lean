import StretchComposition
import TailRestore
import WidePeriods

/-! Uniform finite bounds at widths 256^m. -/
set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem short_periods_from_restore (restore : RestoreBlockLaw) :
    ∀ m, 0<m → ∀ x, 1≤x → x≤2^(256^m)-2 → entry (256*256^m) x (2^(256^m))=0 := by
  have law : FiniteBlockLaw := finite_block_of_restore restore
  apply short_period_induction_with_last (auxiliary_stretches_from_blocks law)
    (mixed_periods_of_restore law restore)
  intro m mp
  let w := 256^m
  have ge : 256≤w := Nat.pow_le_pow_right (by decide : 0<256) mp
  have reached := (licensed_readings law m mp).2
  rw [← canonical_mul]
  exact zero_increase ge ((reached.zero_iff _).mpr (Nat.le_refl _))

#print axioms short_periods_from_restore
end Gamma11
