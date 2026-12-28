import InnerStep
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

local notation "K" => (j 4)
local notation "D" => ((1:Nat) ⋆ 14)
local notation "G" => ((1:Nat) ⋆ 15)
local notation "Z" => (((1:Nat) ⋆ 15) ⋆ 1)

theorem innerOrder (hm : 17 ≤ m) (live : j 5 < m) :
    K < f 3 5 ∧ f 3 5 < f 2 5 ∧ f 2 5 < f 2 6 ∧
    f 2 6 < f 2 7 ∧ f 2 7 < j 5 := by
  obtain ⟨z,e⟩ := innerEnds (F:=F) hm
  obtain ⟨a,b,c,d⟩ := innerStep hm live
  have a13 : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have k : 8 < K := a13.symm.trans_lt
    (act_strict_below_cap F m 1 3 4 (by decide)
      ((act_mono F m 1 (by decide : 4 ≤ 5)).trans_lt live))
  have lt (x y : Nat) (h : x < y) (hy : y ≤ K) : f Z x < f Z y :=
    act_strict_below_cap F m _ x y h ((act_mono F m _ hy).trans_lt (e.trans_lt live))
  rw [←a,←b,←c,←d]
  exact ⟨z.symm.trans_lt (lt 0 1 (by decide) (by omega)),lt 1 2 (by decide) (by omega),
    lt 2 4 (by decide) (by omega),lt 4 6 (by decide) (by omega),
    (lt 6 K (by omega) le_rfl).trans_eq e⟩

theorem generalStride (li : f a i < m) :
    f a 0 + (f a 1 - f a 0) * i ≤ f a i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ih ((act_mono F m a (Nat.le_succ i)).trans_lt li)
    have hi : i+1 ≤ m := by
      by_contra bad
      have := act_mono F m a (by omega : m ≤ i+1)
      have := le_act F m a m le_rfl
      omega
    obtain ⟨r,s⟩ := indexPair F a hi
    have t := act_distance F m (a ⋆ (2^i-1)) (act_mono F m a (by decide : 0 ≤ 1))
      (s.trans_lt li)
    rw [r,s] at t
    rw [Nat.mul_succ]
    omega

theorem thirdRowCost (hm : 17 ≤ m) (live : j 5 < m) :
    K + (f 3 5 - K) * K ≤ j 5 := by
  obtain ⟨z,e⟩ := innerEnds (F:=F) hm
  have h := generalStride (e.trans_lt live)
  rw [z,(innerStep hm live).1,e] at h
  exact h

theorem beforeQuad {n : Nat} (dy : f a 0 = 2^n)
    (live : f a (2^n) < m) (bound : f a (2^n) < 4 * 2^n)
    (hi : i < 2^n) : f a i = 2^n + i := by
  have t := Nat.two_pow_pos n
  have early : f a (2^n-1) < 2^(n+1) := by
    by_contra bad
    have e := forceCross (r:=n+1) (n:=n)
      (dy.trans_lt (Nat.pow_lt_pow_succ (by decide : 1 < 2))) (Nat.le_of_not_gt bad) live
    rw [Nat.pow_succ] at e
    omega
  rw [Nat.pow_succ] at early
  have h := act_distance F m a (Nat.zero_le i)
    ((act_mono F m a hi.le).trans_lt live)
  have k := act_distance F m a (by omega : i ≤ 2^n-1)
    ((act_mono F m a (Nat.sub_le _ 1)).trans_lt live)
  omega

theorem fourSlots {n : Nat} (hm : 17 ≤ m) (live : j 5 < m)
    (dy : K = 2^n) (bound : j 5 < 4*K) :
    f 3 5 = K+1 ∧ f 2 5 = K+2 ∧ f 2 6 = K+4 ∧ f 2 7 = K+6 := by
  obtain ⟨z,e⟩ := innerEnds (F:=F) hm
  obtain ⟨a,b,c,d⟩ := innerStep hm live
  have a13 : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have k : 8 < K := a13.symm.trans_lt
    (act_strict_below_cap F m 1 3 4 (by decide)
      ((act_mono F m 1 (by decide : 4 ≤ 5)).trans_lt live))
  rw [←a,←b,←c,←d,dy]
  rw [dy] at e bound
  have t {i : Nat} (lt : i < 2^n) := beforeQuad (z.trans dy) (e.trans_lt live) (e.trans_lt bound) lt
  exact ⟨t (i:=1) (by omega),t (i:=2) (by omega),t (i:=4) (by omega),t (i:=6) (by omega)⟩

#print axioms innerOrder
#print axioms thirdRowCost
#print axioms fourSlots

end Q5Bounds.FiniteTable.JWindow
