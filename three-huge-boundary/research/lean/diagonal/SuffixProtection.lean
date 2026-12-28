import SuffixTransfer

/-! Finite replacements for transfer between critical points. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem zero_down (F : BinaryFamily) {n d a b : Nat} (nd : n ≤ d)
    (z : (F d).mul a b = 0) : (F n).mul a b = 0 := by
  rw [← (F d).projection (F n) (Nat.pow_dvd_pow 2 nd), z, Nat.zero_mod]

namespace Window
variable {F : BinaryFamily} {k n : Nat} (w : Window F k n)

theorem row_eq_comp {i : Nat} (hi : i < 2^k) : w.row (i+1) = (F n).comp w.D i := by
  have el : Low n (w.lift (i+1)) := w.lift_low ⟨by omega, hi⟩
  unfold row comp
  change w.lift (i+1)-1 = (w.val (i+1)+2^n-1)%2^n
  rcases Nat.eq_or_lt_of_le (show i+1≤2^k from hi) with eq|lt
  · rw [eq, w.lift_full, w.val_full, Nat.zero_add,
      Nat.mod_eq_of_lt (by have := Nat.two_pow_pos n; omega)]
  rw [w.lift_small lt] at el ⊢
  unfold Low at el
  rw [show w.val (i+1)+2^n-1 = (w.val (i+1)-1)+2^n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem old_comp {i : Nat} (hi : i < 2^k) (b : Nat) :
    (F n).mul ((F n).comp w.D i) b = 0 ↔ (F k).mul i b = 0 := by
  rw [← w.row_eq_comp hi, w.row_firstZero_iff (Nat.zero_lt_succ i), Nat.succ_sub_one]

theorem transfer_comp {i j x : Nat} (ij : i ≤ j) (jl : j < 2^k)
    (old : (F n).mul ((F n).comp w.D i) x = 0)
    (hit : (F (n+1)).mul ((F n).comp w.D i) x ≠ 0) (y : Nat) :
    (F (n+1)).mul ((F n).comp w.D j) y = 0 ↔ (F (k+1)).mul j y = 0 := by
  rw [← w.row_eq_comp (Nat.lt_of_le_of_lt ij jl)] at old hit
  rw [← w.row_eq_comp jl]
  exact w.suffix_zero_iff (Nat.zero_lt_succ i) old hit (Nat.succ_le_succ ij) jl y

theorem protect {i : Nat} (hi : i < 2^k) {x : Nat} (src : (F (k+1)).mul i x = 0) :
    (F (n+1)).mul ((F n).comp w.D i) x = 0 := by
  have old := (w.old_comp hi x).mpr (zero_down F (Nat.le_succ k) src)
  by_cases h : (F (n+1)).mul ((F n).comp w.D i) x = 0
  · exact h
  · exact (w.transfer_comp (Nat.le_refl _) hi old h x).mpr src

theorem protect_before {i j x y : Nat} (ij : i ≤ j) (jl : j < 2^k)
    (last : (F (n+1)).mul ((F n).comp w.D j) y = 0)
    (ord : ∀ r, r ≤ k+1 → (F r).mul j y = 0 → (F r).mul i x = 0) :
    (F (n+1)).mul ((F n).comp w.D i) x = 0 := by
  have z := (w.old_comp jl y).mp (zero_down F (Nat.le_succ n) last)
  have il := Nat.lt_of_le_of_lt ij jl
  have old := (w.old_comp il x).mpr (ord k (Nat.le_succ _) z)
  by_cases hit : (F (n+1)).mul ((F n).comp w.D i) x = 0
  · exact hit
  · exact w.protect il (ord (k+1) (Nat.le_refl _) ((w.transfer_comp ij jl old hit y).mp last))

theorem height (w : Window F k n) : k ≤ n := by
  obtain ⟨v,le,eq⟩ := period_is_power_two F n w.D _ w.period
  exact Nat.le_trans ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq eq)) le

theorem height_lt (positive : 0 < w.D) (small : w.D < 2^n) : k < n := by
  cases n with
  | zero => simp at small; omega
  | succ n =>
    have z := positive_half_zero F n _ positive small
    have h := (F (n+1)).firstZero_le_of_zero w.period (Nat.two_pow_pos _) z
    exact Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h)
end Window

theorem finite_protect (F : BinaryFamily) {n d p i j x y : Nat} (ij : i ≤ j)
    (period : (F n).FirstZero d p) (inside : j < p)
    (last : (F (n+1)).mul ((F n).comp d j) y = 0)
    (ord : ∀ r, r ≤ n+1 → (F r).mul j y = 0 → (F r).mul i x = 0) :
    (F (n+1)).mul ((F n).comp d i) x = 0 := by
  obtain ⟨k,le,rfl⟩ := period_is_power_two F n d _ period
  let w : Window F k n := ⟨d,period⟩
  exact w.protect_before ij inside last (fun r hr => ord r (by omega))

theorem protect_from_numeral (F : BinaryFamily) {n d p i x : Nat} (period : (F n).FirstZero d p)
    (hd : 0 < d) (small : d < 2^n) (hi : i < p) (src : (F n).mul i x = 0) :
    (F (n+1)).mul ((F n).comp d i) x = 0 := by
  obtain ⟨k,le,rfl⟩ := period_is_power_two F n d _ period
  let w : Window F k n := ⟨d,period⟩
  exact w.protect hi (zero_down F (w.height_lt hd small) src)

#print axioms finite_protect
#print axioms protect_from_numeral
end Gamma11
