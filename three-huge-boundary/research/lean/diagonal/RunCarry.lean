import PowerPropagation

/-! Keep track of the trailing ones and of any following empty block. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem run_skips {f : Nat → Nat} (mono : ∀ i j, i≤j → f i≤f j)
    (s k b u : Nat) (dv : 2^u ∣ b) : 2^(f (s+u)) ∣ intervalWord f s k b := by
  induction u generalizing s k b with
  | zero => exact intervalWord_dvd f mono s k b
  | succ u ih =>
    cases k with
    | zero => exact Nat.dvd_zero _
    | succ k =>
      obtain ⟨q,rfl⟩ := dv
      rw [Nat.pow_succ,Nat.mul_comm (2^u) 2,Nat.mul_assoc,intervalWord,
        if_pos (by omega : 2*(2^u*q)%2=0),Nat.zero_add,
        show 2*(2^u*q)/2=2^u*q by omega,show s+(u+1)=s+1+u by omega]
      exact ih (s+1) k (2^u*q) (Nat.dvd_mul_right ..)

theorem keep_tail {f : Nat → Nat} (mono : ∀ i j, i≤j → f i≤f j)
    {s k m r q : Nat} (fit : m<k) (odd : r+1=2^m*(2*q+1)) :
    ∃ D, (∀ u, 2^u ∣ 2*q → 2^(f (s+m+u)) ∣ D) ∧
      intervalWord f s k r = D+(2^(f (s+m))-2^(f s)) ∧
      intervalWord f s k (r+1) = D+(2^(f (s+m+1))-2^(f (s+m))) := by
  induction m generalizing s k r with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pow_zero,Nat.one_mul] at odd
      refine ⟨intervalWord f s (k+1) (2*q),run_skips mono _ _ _ ,?_,?_⟩
      · simp only [show r=2*q by omega,Nat.add_zero,Nat.sub_self]
      · simp only [Nat.add_zero]
        rw [odd,intervalWord,intervalWord,if_pos (by omega : 2*q%2=0),
          if_neg (by omega : (2*q+1)%2≠0),Nat.zero_add,show (2*q+1)/2=2*q/2 by omega,
          Nat.add_comm]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ,Nat.mul_comm (2^m) 2,Nat.mul_assoc] at odd
      have next : r/2+1=2^m*(2*q+1) := by omega
      obtain ⟨D,div,old,newVal⟩ := ih (s:=s+1) (by omega : m<k) next
      rw [show s+(m+1)=s+1+m by omega]
      refine ⟨D,div,?_,?_⟩
      · have le1 := Nat.pow_le_pow_right (by decide : 0<2) (mono s (s+1) (by omega))
        have le2 := Nat.pow_le_pow_right (by decide : 0<2) (mono (s+1) (s+1+m) (by omega))
        rw [intervalWord,if_neg (by omega : r%2≠0),old]; omega
      · rw [intervalWord,if_pos (by omega : (r+1)%2=0),Nat.zero_add,
          show (r+1)/2=r/2+1 by omega,newVal]

structure Carry (n t r : Nat) where
  m : Nat
  q : Nat
  D : Nat
  odd : r+1=2^m*(2*q+1)
  gap : ∀ u, 2^u∣2*q → 2^(n^m*n^u)∣D
  fits : n^(m+1)≤t
  before : (tables t).mul (grow n) r = D+(2^(n^m)-2)
  after : (tables t).mul (grow n) (r+1) = D+(2^(n^(m+1))-2^(n^m))

theorem get_carry {n t L k r : Nat} (old : PowerRow n L t) (np : 0<n)
    (kn : k≤L) (degree : n^k≤t) (fit : r+1<2^k) :
    ∃ c : Carry n t r, c.m<k := by
  obtain ⟨m,q,odd⟩ := odd_factor (Nat.zero_lt_succ r)
  have mk : m<k := by
    have h := Nat.le_mul_of_pos_right (2^m) (Nat.zero_lt_succ (2*q))
    rw [←odd] at h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt h fit)
  obtain ⟨D,div,lo,hi⟩ := keep_tail (f:=fun i => n^i)
    (fun _ _ => Nat.pow_le_pow_right np) (s:=0) mk odd
  simp only [Nat.zero_add,Nat.pow_zero,Nat.pow_one] at div lo hi
  have room := Nat.le_trans (Nat.pow_le_pow_right np (show m+1≤k from mk)) degree
  refine ⟨⟨m,q,D,odd,?_,room,
    (old.uncut np degree kn (by omega : r<2^k)).trans lo,
    (old.uncut np degree kn fit).trans hi⟩,mk⟩
  intro u dv
  rw [←Nat.pow_add]
  exact div u dv

#print axioms get_carry
end Gamma11
