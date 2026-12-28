import EndpointMidpoint
/-!
Lifting an initial period map across one doubling.
All four tables are finite.  The row used as a generator need not lift.
-/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

structure Window (F : BinaryFamily) (k n : Nat) where
  D : Nat
  period : (F n).FirstZero D (2 ^ k)

namespace Window
variable {F : BinaryFamily} {k n : Nat} (w : Window F k n)

def val (x : Nat) := (F n).mul w.D x

def lift (x : Nat) :=
  if x = 0 then 0 else if x < 2 ^ k then w.val x else 2 ^ n + w.val x

def Low (n x : Nat) : Prop := 0 < x ∧ x ≤ 2 ^ n

theorem val_mod (x : Nat) : w.val (x % 2 ^ k) = w.val x :=
  ((F n).reduce_period w.period.2.1 x).symm

theorem val_eq_zero (x : Nat) : w.val x = 0 ↔ x % 2 ^ k = 0 :=
  (F n).firstZero_iff_mod w.period _

theorem val_lt (x : Nat) : w.val x < 2 ^ n := (F n).mul_lt _ _

theorem val_zero : w.val 0 = 0 := (F n).mul_zero _
theorem val_full : w.val (2 ^ k) = 0 := w.period.2.1

theorem val_pos {x : Nat} (hx : 0 < x) (h : x < 2 ^ k) : 0 < w.val x :=
  Nat.pos_of_ne_zero (w.period.2.2 _ hx h)

theorem hom (x y : Nat) :
    w.val ((F k).mul x y) = (F n).mul (w.val x) (w.val y) := by
  have h := (F n).reduce_period w.period.2.1 ((F n).mul x y)
  obtain ⟨_, hle, he⟩ := period_is_power_two F n w.D _ w.period
  have div : 2 ^ k ∣ 2 ^ n := by rw [he]; exact Nat.pow_dvd_pow _ hle
  rw [(F n).projection (F k) div] at h
  exact h.symm.trans ((F n).mul_distrib ..)

theorem mod_lift (x : Nat) : w.lift x % 2 ^ n = w.val x := by
  unfold lift
  split
  · subst x; simp [val_zero]
  · split
    · exact Nat.mod_eq_of_lt (w.val_lt x)
    · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (w.val_lt _)]

theorem lift_lt (x : Nat) : w.lift x < 2 ^ (n+1) := by
  have := w.val_lt x
  rw [Nat.pow_succ]
  unfold lift
  split
  · omega
  · split <;> omega

theorem lift_zero : w.lift 0 = 0 := by simp [lift]

theorem lift_full : w.lift (2^k) = 2^n := by
  simp [lift, val_full]

theorem lift_small {x : Nat} (hx : x < 2^k) : w.lift x = w.val x := by
  by_cases h : x = 0
  · subst x; rw [lift_zero, val_zero]
  · simp [lift,h,hx]

theorem lift_ne_zero {x : Nat} (hx : 0 < x) : 0 < w.lift x := by
  by_cases h : x < 2^k
  · rw [w.lift_small h]; exact w.val_pos hx h
  · simp only [lift, if_neg (Nat.ne_of_gt hx), if_neg h]
    have := Nat.two_pow_pos n
    omega

theorem lift_low {x : Nat} (hx : Low k x) : Low n (w.lift x) := by
  obtain ⟨h,h'⟩ := hx
  refine ⟨w.lift_ne_zero h,?_⟩
  rcases Nat.eq_or_lt_of_le h' with he | hl
  · rw [he, w.lift_full]; exact Nat.le_refl _
  · rw [w.lift_small hl]; exact Nat.le_of_lt (w.val_lt _)

theorem lift_high {x : Nat} (hx : 2^k < x) (ht : x < 2^(k+1)) :
    2^n < w.lift x := by
  have hv := w.val_pos (x := x-2^k) (by omega) (by rw [Nat.pow_succ] at ht; omega)
  have hs : w.val x = w.val (x-2^k) := by
    rw [← w.val_mod x, Nat.mod_eq_sub_mod (Nat.le_of_lt hx), w.val_mod]
  have h0 : 0 < x := by omega
  simp only [lift, if_neg (Nat.ne_of_gt h0), if_neg (Nat.not_lt_of_ge (Nat.le_of_lt hx)),hs]
  omega

theorem lift_mono {x y : Nat} (hx : 0 < x) (xy : x < y) (h : y ≤ 2 ^ k) :
    w.lift x < w.lift y := by
  rw [w.lift_small (Nat.lt_of_lt_of_le xy h)]
  rcases Nat.eq_or_lt_of_le h with e|l
  · rw [e,w.lift_full]; exact w.val_lt x
  · rw [w.lift_small l]; exact (F n).firstZero_strict w.period hx xy l

theorem low_inj {m u v : Nat} (hu : Low m u) (hv : Low m v)
    (he : u % 2^m = v % 2^m) : u = v := by
  unfold Low at hu hv
  rcases Nat.eq_or_lt_of_le hu.2 with h|h <;> rcases Nat.eq_or_lt_of_le hv.2 with g|g
  · omega
  · rw [h,Nat.mod_self,Nat.mod_eq_of_lt g] at he; omega
  · rw [g,Nat.mod_self,Nat.mod_eq_of_lt h] at he; omega
  · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt g] at he; omega

def R (x y : Nat) := (F (n+1)).mul (w.lift x) (w.lift y)

theorem R_mod (x y : Nat) : w.R x y % 2^n = w.val ((F k).mul x y) := by
  unfold R
  rw [(F _).projection (F n) (Nat.pow_dvd_pow _ (Nat.le_succ n)), w.hom,
    ← (F n).mul_mod_left (w.lift _), ← (F n).mul_mod_right _ (w.lift _),
    w.mod_lift,w.mod_lift]

theorem R_one {x : Nat} (h : x < 2^k) (low : Low n (w.R x 1)) :
    w.R x 1 = w.lift (x+1) := by
  apply low_inj low (w.lift_low ⟨by omega,by omega⟩)
  rw [w.R_mod, (F k).mul_one, w.val_mod, w.mod_lift]

theorem R_succ {x : Nat} (hx : 0 < x) (b : Nat) :
    w.R x (b+1) = (F (n+1)).mul (w.R x b) (w.R x 1) := by
  have z := positive_half_zero F n (w.lift x) (w.lift_ne_zero hx) (w.lift_lt x)
  change w.R x (b+1) = (F (n+1)).mul
    ((F (n+1)).mul (w.lift x) (w.lift b)) ((F (n+1)).mul (w.lift x) (w.lift 1))
  rw [← (F (n+1)).mul_distrib]
  change (F (n+1)).mul (w.lift x) (w.lift (b+1)) = (F (n+1)).mul (w.lift x) (w.R b 1)
  rw [(F _).reduce_period z (w.lift _), (F _).reduce_period z (w.R b 1), w.mod_lift,
    w.R_mod, (F k).mul_one, w.val_mod]

end Window
end Gamma11
