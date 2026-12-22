import IndexBarrier
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul


variable {n : Nat}

theorem stretchedPower (hm : 17 ≤ m) (live : j (2^(n+1)) < m) :
    (j (2^n))^(j (2^n)) ≤ j (2^(n+1)) := by
  have small : 2^(n+1) < m := by
    by_contra bad
    have := act_mono F m 1 (by omega : m ≤ 2^(n+1))
    have := le_act F m 1 m le_rfl
    omega
  let t := 2^n
  let L := 2^t-2
  obtain ⟨_,zero,next⟩ := standard_segment F m n small
  have t0 : 0 < t := Nat.two_pow_pos _
  have tM : t < m := (Nat.pow_lt_pow_succ (by decide : 1 < 2)).trans small
  have aux : (L ⋆ 1) = 2^t-1 := by
    have p : 2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) t0
    have q := Nat.pow_lt_pow_right (by decide : 1 < 2) tM
    rw [(F m).mul_one]
    dsimp [L];rw [Nat.mod_eq_of_lt (by omega)];omega
  have one : j 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have two : j 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have l0 : f L 0 = 0 := by
    change signature m (L ⋆ 1) = 0
    rw [aux]
    exact (LaverWA0.MoveExactCutoffAction.exactHit F t0 tM.le).1
  have l1 := act_application F m L 1 0
  have l2 := act_application F m L 1 1
  rw [aux,l0,one] at l1
  change f (2^t-1) 0 = t at zero
  rw [zero] at l1
  rw [aux,←l1,two] at l2
  have le : f L 2 = 2^(n+1) := l2.symm.trans next
  exact stretchedPair hm l0 l1.symm le live

theorem firstGapDouble (hm : 17 ≤ m) (hk : k+1 ≤ m) (live : j (k+1) < m) :
    2*j k ≤ j (k+1) := by
  have one : j 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have two : j 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨r,s⟩ := indexPair F 1 hk
  rw [one] at r
  rw [two] at s
  have z : f (1 ⋆ (2^k-1)) 0 = 0 := by
    apply fixes_below_signature
    rw [signature_mul]
    exact lt_of_lt_of_le (by omega : 0 < j 0) (act_mono F m 1 (Nat.zero_le _))
  have le := linearStretch z (s.trans_lt live)
  rw [r,s,Nat.mul_comm] at le
  exact le

/-- The short successor window is possible only when the preceding
live index itself is dyadic, and then the only possible value is exact. -/
theorem shortSuccessor (hm : 17 ≤ m) (hk : k+1 ≤ m) (live : j (k+1) < m)
    (p : 2^n ≤ j k+1) (u : j k+1 < 2^(n+1))
    (big : 2 < j k) (short : j (k+1) ≤ j k + 2^n) :
    j k = 2^n ∧ j (k+1) = 2*j k := by
  have d := firstGapDouble hm hk live
  rcases lt_or_eq_of_le (by omega : j k ≤ 2^n) with e | e
  · cases n with
    | zero => simp only [Nat.pow_zero] at e;omega
    | succ n =>
      rw [Nat.pow_succ] at p e short
      have lt : 2^n < j k := by omega
      have v : j k < 2^(n+1) := by rw [Nat.pow_succ];omega
      have := nonDyadicSuccessor hm hk lt v live
      omega
  · exact ⟨e,by omega⟩

#print axioms stretchedPower
#print axioms shortSuccessor

end Q5Bounds.FiniteTable.JWindow
