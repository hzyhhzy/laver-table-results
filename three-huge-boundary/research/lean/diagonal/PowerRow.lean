import ScaleShort
import DiagonalDigits

/-! The finite diagonal row at an arbitrary height and an arbitrary
number of source bits. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

abbrev grow (n : Nat) := 2^n-3
def digitRun (n k a : Nat) := intervalWord (fun i => n^i) 0 k a
def PowerRow (n L t : Nat) : Prop :=
  ∀ y, (tables t).mul (grow n) y = digitRun n L y % 2^t

private theorem signature_run_mod {a b t : Nat} (low : a<t) (rises : a<b) :
    signature t ((2^b-2^a)%2^t)=a := by
  have pos := Nat.two_pow_pos a
  have growing := Nat.pow_lt_pow_right (by decide : 1<2) rises
  by_cases fits : b≤t
  · have up := Nat.pow_le_pow_right (by decide : 0<2) fits
    rw [Nat.mod_eq_of_lt (show 2^b-2^a<2^t by omega)]
    exact dyadic_tail_signature t b a rises fits
  · have aq := Nat.pow_lt_pow_right (by decide : 1<2) rises
    have cut := Nat.pow_lt_pow_right (by decide : 1<2) low
    have eqv := Backward.unique_inverse (d:=t) (x:=2^a) (y:=(2^b-2^a)%2^t)
      (Nat.mod_lt _ (Nat.two_pow_pos _)) (by
        rw [Nat.add_mod_mod,show 2^a+(2^b-2^a)=2^b by omega]
        exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega)))
    rw [eqv,Backward.neg_small pos cut]; exact dyadic_tail_signature t t a low (Nat.le_refl _)

namespace PowerRow
variable {n L t : Nat}

theorem initial (two : 2≤n) (lp : 0<L) : PowerRow n L n := by
  intro y
  have lim := (tables n).mul_lt (grow n) y
  have low := geometric_parity tables two (Nat.le_refl n) y
  change (tables n).mul (grow n) y % 2^n=_ at low
  rw [Nat.mod_eq_of_lt lim] at low
  cases L with
  | zero => omega
  | succ L =>
    have np : 0<n := by omega
    have tail := intervalWord_dvd (fun i => n^i) (fun _ _ => Nat.pow_le_pow_right np) 1 L (y/2)
    rw [Nat.pow_one] at tail
    rw [low,digitRun,intervalWord,Nat.add_mod,Nat.mod_eq_zero_of_dvd tail,
       Nat.add_zero,Nat.mod_mod]
    simp only [Nat.pow_one,Nat.pow_zero,Nat.zero_add]
    split
    · exact (Nat.zero_mod _).symm
    · exact (Nat.mod_eq_of_lt (by have := Nat.two_pow_pos n; omega)).symm

theorem up (np : 0<n) (old : PowerRow n L t) {k : Nat}
    (lift : RowLiftsAtBit tables t (grow n) k) (fits : k<L)
    (lower : n^k≤t) (upper : t<n^(k+1)) : PowerRow n L (t+1) := by
  intro y
  have bit := intervalWord_bit (f:=fun i : Nat => n^i) (fun _ _ => Nat.pow_le_pow_right np)
    0 L y k t fits (by simpa only [Nat.zero_add] using lower) (by simpa only [Nat.zero_add] using upper)
  change (digitRun n L y).testBit t=y.testBit k at bit
  rw [lift,old,next_bit_residue (digitRun n L y) t,bit]

theorem uncut (old : PowerRow n L t) (np : 0<n) {k y : Nat} (degree : n^k≤t)
    (kn : k≤L) (fit : y<2^k) : (tables t).mul (grow n) y=digitRun n k y := by
  have high := intervalWord_bound (f:=fun i : Nat => n^i) (fun _ _ => Nat.pow_le_pow_right np) 0 k y
  simp only [Nat.zero_add,Nat.pow_zero,Nat.pow_one] at high
  have big := Nat.pow_le_pow_right (by decide : 0<2) degree
  rw [old,digitRun,intervalWord_padding 0 k L y kn fit,
    Nat.mod_eq_of_lt (show intervalWord (fun i : Nat => n^i) 0 k y<2^t by omega)]
  rfl

theorem single (old : PowerRow n L t) {k : Nat} (fit : k<L) :
    (tables t).mul (grow n) (2^k) = (2^(n^(k+1))-2^(n^k))%2^t := by
  rw [old,digitRun, intervalWord_single _ _ _ _ fit, Nat.zero_add]

theorem read (old : PowerRow n L t) (two : 2≤n) {k : Nat}
    (fit : k<L) (visible : n^k<t) : Reading (grow n) k (n^k) := by
  apply reading_of_visible visible
  rw [act,old.single fit]
  exact signature_run_mod visible (Nat.pow_lt_pow_succ two)

theorem period (old : PowerRow n L t) (two : 2≤n) {k : Nat} (fit : k+1<L)
    (visible : n^k<t) (endAt : t≤n^(k+1)) :
    (tables t).FirstZero (grow n) (2^(k+1)) := by
  have idx := old.read two (by omega : k<L) visible
  apply first_zero_from_half tables
  · rw [old.single fit]
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (Nat.le_trans endAt (Nat.le_of_lt (Nat.pow_lt_pow_succ two))))
      (Nat.pow_dvd_pow 2 endAt)
  · intro zero
    exact Nat.not_le_of_gt visible ((idx.zero_iff _).mp zero)

end PowerRow

/-- The only product-specific input for lifting the current prefix. -/
def Segments (n L U : Nat) : Prop :=
  ∀ t, n≤t → t<U → PowerRow n L t →
  ∀ h, h<L → (tables t).FirstZero (grow n) (2^h) →
  ∀ k, k≤h → n^k≤t → ∀ r, 1≤r → r+1<2^k →
    (tables (t+1)).mul ((tables t).mul (grow n) r) (grow n+1) =
    (tables t).mul (grow n) (r+1)

#print axioms PowerRow.period
end Gamma11
