import OddStretch
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

variable {r w u t c s : Nat}

theorem dyadicStep {D : Nat} (dw : D = 2^k) (base : s < D) (entered : D ≤ f a (t*w)) (pw : w = 2^r) (nu : s = u * (2*w)) (big : 2*w < c)
    (at0 : f a 0 = c) (last : s+w = c) (hi : (t+1)*w ≤ c) (cap : 2*c < m)
    (live : f a ((t+1)*w) < m) :
    2*D ≤ f a ((t+1)*w) := by
  obtain ⟨H,z,b1,b2⟩ := blockFrame pw nu big at0 last hi cap live
  have wp := Nat.two_pow_pos r
  have W : 2^(r+1) = 2*w := by rw [Nat.pow_succ,Nat.mul_comm,pw]
  have bridge : f H w ≤ f H (2^(r+1)-1) := act_mono F m H (by omega)
  have hi' : f H (2^(r+1)) ≤ f a ((t+1)*w) := by rwa [W]
  have lo' : f H 0 < 2^k := by omega
  have mid : 2^k ≤ f H (2^(r+1)-1) := by omega
  rw [dw]
  exact (forceCross lo' mid (hi'.trans_lt live)).trans hi'

/-- Move through a dyadic boundary and double it at each subsequent stride. -/
theorem crossIterations {d n : Nat} (pw : w = 2^r) (nu : s = u * (2*w)) (big : 2*w < c)
    (at0 : f a 0 = c) (last : s+w = c) (cap : 2*c < m)
    (base : s < 2^k*w) (start : 2^k*w ≤ f a (d*w)) (hi : (d+n)*w ≤ c)
    (live : f a c < m) :
    2^(k+n)*w ≤ f a ((d+n)*w) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have e := ih ((Nat.mul_le_mul_right w (Nat.le_succ (d+n))).trans hi)
    have lb : s < 2^(k+n)*w := base.trans_le (Nat.mul_le_mul_right w
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    have dc : 2^(k+n)*w = 2^(k+n+r) := by rw [pw,Nat.pow_add (2 : Nat) (k+n) r]
    have step := dyadicStep dc lb e pw nu big at0 last hi cap
      ((act_mono F m a hi).trans_lt live)
    rw [Nat.add_succ k n,Nat.pow_succ,Nat.mul_comm (2^(k+n)) 2,Nat.mul_assoc]
    exact step

private theorem findPower (n : Nat) (hn : 0 < n) : ∃ d, 2^d ≤ n ∧ n < 2^(d+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · exact ⟨0,by omega,by omega⟩
    obtain ⟨d,p,q⟩ := ih (by omega)
    by_cases b : n+1 < 2^(d+1)
    · exact ⟨d,by omega,b⟩
    exact ⟨d+1,by omega,by have := Nat.pow_lt_pow_succ (n:=d+1) (by decide : 1 < 2);omega⟩

theorem nontrivialPart (pw : w = 2^r) (hu : c = (u*2+1)*w) (pos : 0 < u)
    (z : f a 0 = c) (live : f a c < m) :
    2^(u*2+1+1)*w ≤ f a c := by
  have wp : 0 < w := by rw [pw]; exact Nat.two_pow_pos r
  have d := act_distance F m a (Nat.zero_le _) live
  rw [z,Nat.sub_zero] at d
  have ge : 3*w ≤ c := (Nat.mul_le_mul_right w (show 3 ≤ u*2+1 by omega)).trans_eq hu.symm
  have last : (u*2)*w+w=c := by rw [hu,Nat.succ_mul (u*2) w]
  have aux : ∀ t, t*w ≤ c → (u*2)*w + 2^t*w ≤ f a (t*w) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.pow_zero,Nat.one_mul,Nat.zero_mul,z,last]
    | succ t ih =>
      intro cap
      have lt := (act_mono F m a cap).trans_lt live
      have e := lastBlockStep (u:=u) pw (Nat.mul_assoc u 2 w) (by omega) z last
        cap (by omega) lt
      rw [Nat.succ_mul t w] at cap e ⊢
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (2^t) 2, Nat.mul_assoc 2 (2^t) w]
      omega
  obtain ⟨k,lo,hi⟩ := findPower (u*2) (by omega)
  have kl : k ≤ u*2 := by have := Nat.lt_two_pow_self (n:=k); omega
  have kk : k*w ≤ c := (Nat.mul_le_mul_right w
    (show k ≤ u*2+1 by omega)).trans_eq hu.symm
  have base : (u*2)*w < 2^(k+1)*w := Nat.mul_lt_mul_of_pos_right hi wp
  have start : 2^(k+1)*w ≤ f a (k*w) := by
    have v := aux k kk
    have p := Nat.mul_le_mul_right w lo
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    omega
  let n := u*2+1-k
  have sum : k+n = u*2+1 := by unfold n;omega
  have toC : (k+n)*w = c := by rw [sum,←hu]
  have high := crossIterations pw (Nat.mul_assoc u 2 w) (by omega) z last (by omega)
    base start toC.le live
  rwa [toC,show k+1+n = u*2+1+1 by omega] at high

theorem oddBarrier (hm : 17 ≤ m) (hk : k+1 ≤ m)
    (pw : w = 2^r) (hu : j k = (u*2+1)*w) (pos : 0 < u) (live : j (k+1) < m) :
    2^(u*2+1+1)*w ≤ j (k+1) := by
  have j0 : j 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have j1 : j 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨p,q⟩ := indexPair F 1 hk
  rw [j0] at p
  rw [j1] at q
  let D := 1 ⋆ (2^k-1)
  have z : f D 0 = 0 := by
    apply fixes_below_signature
    unfold D
    rw [signature_mul]
    exact lt_of_lt_of_le (by omega : 0 < j 0) (act_mono F m 1 (Nat.zero_le _))
  change f D 1 = j k at p
  change f D 2 = j (k+1) at q
  have a0 := act_application F m D 1 0
  have a1 := act_application F m D 1 1
  rw [z,j0,p] at a0
  rw [p,j1,q] at a1
  have bound := nontrivialPart pw hu pos a0 (a1.trans_lt live)
  rwa [a1] at bound

#print axioms oddBarrier

end Q5Bounds.FiniteTable.JWindow
