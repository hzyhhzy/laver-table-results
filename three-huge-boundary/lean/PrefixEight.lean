import SecondEleven
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

private theorem residue (hm : 17 ≤ m) {r x s : Nat} (hr : r ≤ 17)
    (hp : 0 < x) (hl : x < A17.N) (n : a % 2^r = x)
    (q : A17.entry x (2^s) % 2^r = 0) : r ≤ f a s := by
  rw [le_act_iff F m _ _ _ (hr.trans hm),←(F r).mul_mod_left a,n]
  have e : (F 17).mul x (2^s) = A17.entry x (2^s) := A17.correct _ A17.verified _ hp hl _
  rw [←(F 17).projection (F r) (Nat.pow_dvd_pow 2 hr), e]
  exact q

private theorem first (hm : 17 ≤ m) {s : Nat} (lo : f a 0 = s) (h : s < 17) :
    (a+1) % 2^s = 0 ∧ (a+1) % 2^(s+1) ≠ 0 := by
  have t := (le_act_iff F m a 0 s (by omega)).mp lo.ge
  have p := mt (le_act_iff F m a 0 (s+1) (by omega)).mpr (by omega)
  rw [pow_zero,(F s).mul_one] at t
  rw [pow_zero,(F (s+1)).mul_one] at p
  exact ⟨t,p⟩

theorem mod4 (hm : 17 ≤ m) (lo : f a 0 = 4) (hi : f a 3 = 7) :
    congruent m 8 a 15 := by
  obtain ⟨t,p⟩ := first hm lo (by decide)
  change (a+1)%16 = 0 at t
  change (a+1)%32 ≠ 0 at p
  unfold congruent
  rw [Nat.min_eq_left (by omega : 8 ≤ m)]
  change a % 256 = 15
  by_contra h
  have z : a % 256 = 47 ∨
      a % 256 = 79 ∨
      a % 256 = 111 ∨
      a % 256 = 143 ∨
      a % 256 = 175 ∨
      a % 256 = 207 ∨
      a % 256 = 239 := by omega
  have g : 8 ≤ f a 3 := by
    rcases z with l|l|l|l|l|l|l <;>
      exact residue hm (by decide) (by decide) (by decide) l (by decide +kernel)
  omega

theorem mod8 (hm : 17 ≤ m) (lo : f a 0 = 8) (hi : f a 3 = 11) :
    congruent m 12 a 255 := by
  obtain ⟨t,p⟩ := first hm lo (by decide)
  change (a+1)%256 = 0 at t
  change (a+1)%512 ≠ 0 at p
  unfold congruent
  rw [Nat.min_eq_left (by omega : 12 ≤ m)]
  change a % 4096 = 255
  by_contra h
  have z : a % 4096 = 767 ∨
      a % 4096 = 1279 ∨
      a % 4096 = 1791 ∨
      a % 4096 = 2303 ∨
      a % 4096 = 2815 ∨
      a % 4096 = 3327 ∨
      a % 4096 = 3839 := by omega
  have g : 12 ≤ f a 3 := by
    rcases z with l|l|l|l|l|l|l <;>
      exact residue hm (by decide) (by decide) (by decide) l (by decide +kernel)
  omega

#print axioms mod8
end Q5Bounds.FiniteTable.JWindow
