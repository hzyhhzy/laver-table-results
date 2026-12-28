import SuffixProtection
import Gamma11Endpoint
import LaverLowerBounds.DyadicBasics
/-! Exact first hits and capped images. No divergence hypothesis.
A certificate `Reading a x r` includes all finite heights and asserts that
the first nonzero in the given row and column occurs at height r+1. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

def Reading (a x r : Nat) : Prop := ∀ d, act tables d a x = min d r

theorem act_crop {k m : Nat} (hk : k ≤ m) (a x : Nat) :
    act tables k a x = min k (act tables m a x) := by
  have hb := act_le tables k a x
  have test (r : Nat) (h : r ≤ k) : r ≤ act tables k a x ↔ r ≤ act tables m a x :=
    (le_act_iff tables k a x r h).trans (le_act_iff tables m a x r (Nat.le_trans h hk)).symm
  have h1 := (test _ hb).mp (Nat.le_refl _)
  have h2 := (test (min k (act tables m a x)) (Nat.min_le_left ..)).mpr (Nat.min_le_right ..)
  omega

theorem reading_of_visible {a x r d : Nat} (visible : r < d) (read : act tables d a x = r) :
    Reading a x r := by
  intro m
  rcases Nat.le_total m d with h|h
  · rw [act_crop h,read]
  · rw [act_crop h] at read
    omega

theorem reading_of_entry {a x r : Nat} (read : (tables (r+1)).mul a (2^x) = 2^r) :
    Reading a x r :=
  reading_of_visible (Nat.lt_succ_self _) (act_of_lower_entry tables (Nat.le_refl _) read)

namespace Reading
variable {a x r : Nat} (h : Reading a x r)
include h

theorem at_le {d : Nat} (hr : r ≤ d) : act tables d a x = r := by rw [h d,Nat.min_eq_right hr]

theorem zero_iff (d : Nat) : (tables d).mul a (2^x) = 0 ↔ d ≤ r := by
  rw [← le_act_iff tables d a x d (Nat.le_refl _), h d]; omega

theorem first : FirstChange a x r := by
  constructor
  · intro d hd; rw [← canonical_mul]; exact (h.zero_iff d).mpr hd
  · rw [← canonical_mul]; intro z; exact Nat.not_succ_le_self r ((h.zero_iff _).mp z)

theorem midpoint : (tables (r+1)).mul a (2^x) = 2^r := by
  rw [canonical_mul]; exact (exact_iff_firstChange tables a x r).mpr h.first

theorem before {j : Nat} (hj : j < x) : (tables r).mul a (2^j) ≠ 0 := by
  have ex : act tables (r+1) a x = r := h.at_le (Nat.le_succ _)
  have up := act_strict_below_cap tables (r+1) a j x hj (by omega)
  intro z
  have lo := (le_act_iff tables (r+1) a j r (Nat.le_succ r)).mpr z
  omega
end Reading

theorem zero_of_act {m a i : Nat} (e : act tables m a i = m) :
    (tables m).mul a (2^i) = 0 :=
  (le_act_iff tables m a i m (Nat.le_refl _)).mp (Nat.le_of_eq e.symm)

theorem cap_of_zero {m a i : Nat} (e : (tables m).mul a (2^i) = 0) :
    act tables m a i = m :=
  Nat.le_antisymm (act_le ..) ((le_act_iff tables m a i m (Nat.le_refl _)).mpr e)

theorem zero_increase {m a i j : Nat} (ij : i ≤ j) (e : (tables m).mul a (2^i) = 0) :
    (tables m).mul a (2^j) = 0 :=
  (le_act_iff tables m a j m (Nat.le_refl _)).mp
    (Nat.le_trans (Nat.le_of_eq (cap_of_zero e).symm) (act_mono tables m a ij))

theorem act_output_limit (m a : Nat) {i : Nat} (hi : m ≤ i) : act tables m a i = m :=
  Nat.le_antisymm (act_le ..) (Nat.le_trans (le_act tables m a m (Nat.le_refl _)) (act_mono tables m a hi))

theorem act_min (m a i : Nat) : act tables m a (min m i) = act tables m a i := by
  by_cases h : m ≤ i
  · rw [Nat.min_eq_left h,act_output_limit m a (Nat.le_refl _),act_output_limit m a h]
  · rw [Nat.min_eq_right (by omega)]

theorem comp_at_pos {m a i : Nat} (h : 0 < (tables m).mul a (i+1)) :
    (tables m).comp a i = (tables m).mul a (i+1)-1 := by
  let y := (tables m).mul a (i+1)
  have hy : y < 2^m := (tables m).mul_lt ..
  change 0 < y at h
  change (y + 2^m - 1) % 2^m = y-1
  rw [show y + 2^m - 1 = y-1 + 2^m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

#print axioms Reading.first
end Gamma11
