import SuffixOrbit
/-! The old period embedding, extended by one bit, intertwines complete
orbits in the suffix. This gives the simultaneous transfer of doubling. -/
set_option autoImplicit false
namespace Gamma11.Window
open LaverLowerBounds LaverLowerBounds.FiniteTable
variable {F : BinaryFamily} {k n : Nat} (w : Window F k n)

theorem val_add (x : Nat) : w.val (2^k + x) = w.val x := by
  rw [← w.val_mod (2^k+x),Nat.add_mod_left,w.val_mod]

theorem lift_upper (x : Nat) : w.lift (2^k + x) = 2^n + w.val x := by
  have h := Nat.two_pow_pos k
  rw [lift,if_neg (by omega),if_neg (by omega),w.val_add]

theorem upper (F : BinaryFamily) {m x : Nat} (hx : x < 2^m) (y : Nat) :
    (F (m+1)).mul (2^m + x) y = if (F m).mul x y = 0 then 0 else 2^m + (F m).mul x y :=
  upper_copy (n:=2^m) (F (m+1)) (F m) hx y

theorem R_upper {x : Nat} (h : x < 2^k) (y : Nat) :
    w.R (2^k+x) y = w.lift ((F (k+1)).mul (2^k+x) y) := by
  rw [R,w.lift_upper, upper F (w.val_lt x) (w.lift y),
    upper F h y,
    ← (F n).mul_mod_right _ (w.lift y),w.mod_lift,← w.hom]
  by_cases zero : (F k).mul x y = 0
  · rw [if_pos zero, w.lift_zero, zero,w.val_zero,if_pos rfl]
  · have nz := w.val_pos (Nat.pos_of_ne_zero zero) ((F k).mul_lt _ _)
    rw [if_neg zero,if_neg (Nat.ne_of_gt nz),w.lift_upper]

theorem R_zero {y : Nat} (h : y < 2^(k+1)) :
    w.R 0 y = w.lift ((F (k+1)).mul 0 y) := by
  rw [R,w.lift_zero,(F _).zero_mul,Nat.mod_eq_of_lt (w.lift_lt _),
    (F _).zero_mul,Nat.mod_eq_of_lt h]

theorem R_suffix {a : Nat} (ha : 0 < a)
    (first : ∀ x, a ≤ x → x < 2^k → w.R x 1 = w.lift (x+1))
    {x : Nat} (xa : a ≤ x) (hx : x < 2^(k+1)) (y : Nat) (hy : Low k y) :
    w.R x y = w.lift ((F (k+1)).mul x y) := by
  induction eq : 2^(k+1)-x using Nat.strongRecOn generalizing x y with
  | ind d ih =>
    by_cases small : x < 2^k
    · have hp : 0 < x := Nat.lt_of_lt_of_le ha xa
      induction y with
      | zero => have := hy.1; omega
      | succ y prev =>
        by_cases yz : y = 0
        · subst y
          rw [show 0+1=1 from rfl, first x xa small, (F _).mul_one,
            Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]
        have ylow : Low k y := by unfold Low at *; omega
        rw [w.R_succ hp,prev ylow,first x xa small,(F (k+1)).row_recurrence]
        let z := (F (k+1)).mul x y
        change w.R z (x+1) = w.lift ((F (k+1)).mul z (x+1))
        rcases (F (k+1)).row_grows x y hx with zero|gt
        · change z = 0 at zero
          rw [zero]
          exact w.R_zero (by rw [Nat.pow_succ]; omega)
        · have hz : z < 2^(k+1) := (F _).mul_lt ..
          change x < z at gt
          exact ih (2^(k+1)-z) (by omega) (by omega) hz _ ⟨by omega,by omega⟩ rfl
    · have lt : x - 2^k < 2^k := by rw [Nat.pow_succ] at hx; omega
      have h := w.R_upper lt y
      rw [Nat.add_sub_of_le (by omega : 2^k ≤ x)] at h
      exact h

/-- If an old zero lifts to the middle point, every generator to its right
intertwines every iterate in the two enlarged tables. -/
theorem lift_suffix {a b : Nat} (ha : 0 < a)
    (old : (F n).mul (w.row a) b = 0) (hit : (F (n+1)).mul (w.row a) b ≠ 0)
    {j : Nat} (aj : a ≤ j) (jl : j ≤ 2^k) (v : Nat) :
    (F (n+1)).mul (w.row j) v = w.lift ((F (k+1)).mul (j-1) v) := by
  have jp : 0 < j := by omega
  induction v with
  | zero => rw [(F _).mul_zero,(F _).mul_zero,w.lift_zero]
  | succ v ih =>
    rw [(F (n+1)).row_recurrence,ih,w.row_succ jp,(F (k+1)).row_recurrence,
      Nat.sub_add_cancel jp]
    let z := (F (k+1)).mul (j-1) v
    change w.R z j = w.lift ((F (k+1)).mul z j)
    have top : j < 2^(k+1) := by rw [Nat.pow_succ]; omega
    rcases (F (k+1)).row_grows (j-1) v (by omega) with h|h
    · change z = 0 at h
      rw [h]; exact w.R_zero top
    · change j-1 < z at h
      exact w.R_suffix ha (w.first_on_suffix ha old hit) (by omega)
        ((F _).mul_lt ..) j ⟨jp,jl⟩

theorem suffix_zero_iff {a b : Nat} (ha : 0 < a)
    (old : (F n).mul (w.row a) b = 0) (hit : (F (n+1)).mul (w.row a) b ≠ 0)
    {j : Nat} (aj : a ≤ j) (jl : j ≤ 2^k) (v : Nat) :
    (F (n+1)).mul (w.row j) v = 0 ↔ (F (k+1)).mul (j-1) v = 0 := by
  rw [w.lift_suffix ha old hit aj jl v]
  constructor
  · intro h
    by_cases e : (F (k+1)).mul (j-1) v = 0
    · exact e
    · have := w.lift_ne_zero (Nat.pos_of_ne_zero e); omega
  · intro e; rw [e,w.lift_zero]

#print axioms lift_suffix
#print axioms suffix_zero_iff
end Gamma11.Window
