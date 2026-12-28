import OldSlices
import EndpointNecessity

/-! Finite lifting of a complete arithmetic row through a carry. -/

set_option autoImplicit false
set_option exponentiation.threshold 2048
namespace Gamma11
open LaverLowerBounds

theorem lift_odd_row_at (boundary : BlockBoundary) (ones : OnesRowShift)
    {t g r N : Nat} (positive : 0 < oldEntry t g r) (small : oldEntry t g r + 1 < 2 ^ t)
    (order : ∀ i, 1 ≤ i → i ≤ g → (tables t).mul i (2^N) = 0)
    (slices : ∀ i, 1 ≤ i → i ≤ g → ∃ c : OldSlice t N (oldEntry t g r) i,
      Reading (2^c.w-2) N (N*c.w) ∧
      ∀ b, 1 ≤ b → b < 2 ^ c.w - 2 → (tables (N*c.w)).mul b (2^c.w) = 0) :
    (tables (t + 1)).mul (oldEntry t g r) (g + 1) = oldEntry t g (r + 1) := by
  let A := oldEntry t g r
  have pos (i : Nat) (lo : 1 ≤ i) (hi : i ≤ g) : 1 < oldEntry t A (i + 1) := by
    obtain ⟨c, _, _⟩ := slices i lo hi
    rw [c.finish]
    have hfour : 4 ≤ 2 ^ c.w := Nat.pow_le_pow_right (by decide : 0 < 2) c.width_two
    have hmul := Nat.mul_le_mul_right (2 ^ c.w - 1) (show 1 ≤ 2 ^ c.p from Nat.two_pow_pos _)
    rw [Nat.one_mul] at hmul
    omega
  have first : oldEntry t A 1 = A + 1 :=
    ((tables t).mul_one A).trans (Nat.mod_eq_of_lt small)
  obtain ⟨pp, hp⟩ := (tables t).exists_firstZero A
  have repA (b : Nat) : (tables t).mul A b = oldEntry t A b := rfl
  have interior : g + 1 < pp := by
    apply Nat.lt_of_not_ge
    intro h
    have zero := hp.2.1
    rw [repA] at zero
    by_cases eqone : pp = 1
    · rw [eqone, first] at zero; omega
    · have hpos := hp.1
      have high := pos (pp - 1) (by omega) (by omega)
      rw [show pp - 1 + 1 = pp by omega, zero] at high
      omega
  have base : oldEntry (t + 1) A 1 = oldEntry t A 1 := by
    rw [first, oldEntry, (tables (t + 1)).mul_one, Nat.mod_eq_of_lt (Nat.lt_trans small (Nat.pow_lt_pow_succ (by decide)))]
  have step (i : Nat) (lo : 1 ≤ i) (hi : i < g + 1) :
      (tables (t + 1)).mul (oldEntry t A i) (A + 1) = oldEntry t A (i + 1) := by
    obtain ⟨c, stretch, shortRows⟩ := slices i lo (by omega)
    have op := protect_from_numeral tables hp positive ((tables t).mul_lt g r)
      (Nat.lt_trans hi interior) (order i lo (by omega))
    exact lift_slice boundary ones c stretch shortRows op
  have right := lift_prefix base step (y := g + 1) (by omega) (Nat.le_refl _)
  exact right.trans ((tables t).row_recurrence g r).symm


abbrev geometricRow : Nat := 2 ^ 256 - 3
abbrev midpointColumn : Nat := 2 ^ 255
#print axioms lift_odd_row_at
end Gamma11
