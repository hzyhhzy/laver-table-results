import SquareRange
import FiniteWide
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable
theorem diagonal_256 : DiagonalBound 256 := by
  intro i lo hi
  have h := appendix_E.native i lo (Nat.lt_of_le_of_lt hi (by decide : grow 256<2^256-2))
  rw [targetIndex_eq] at h
  rw [canonical_mul]; exact h

theorem thirteen_all (i : Nat) (small : i<16) : Reading 13 i (4^i) :=
  square_reading (n:=4) ⟨1,rfl⟩ native_four diagonal_256 i small

theorem thirteen_13 : FirstChange 13 13 67108864 := (thirteen_all 13 (by decide)).first
theorem thirteen_14 : FirstChange 13 14 268435456 := (thirteen_all 14 (by decide)).first
theorem thirteen_15 : FirstChange 13 15 1073741824 := (thirteen_all 15 (by decide)).first

theorem thirteen_32768 :
    (∀ d, d≤1073741824 → entry d 13 32768=0) ∧ entry 1073741825 13 32768≠0 :=
  thirteen_15

#print axioms square_reading
#print axioms thirteen_32768
end Gamma11
