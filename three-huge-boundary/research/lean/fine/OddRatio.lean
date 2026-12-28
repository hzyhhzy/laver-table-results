import OddBarrier
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul


theorem oddDecomposition (n : Nat) (hn : 0 < n) :
    ∃ u r : Nat, n = (u*2+1)*2^r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases k : n = n/2*2
    · obtain ⟨u,r,e⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨u,r+1,?_⟩
      rw [Nat.pow_succ,← Nat.mul_assoc,←e]
      exact k
    · exact ⟨n/2,0,by rw [Nat.pow_zero,Nat.mul_one];omega⟩

theorem ratioNat (n : Nat) (low : 3 ≤ n) : 16*n ≤ 3*2^(n+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=2
    · subst n; decide
    specialize ih (by omega)
    rw [Nat.pow_succ (2 : Nat) (n+1)]
    omega

/-- Every small adjacent pair has a power of two as its first index. -/
theorem ratioBarrier (hm : 17 ≤ m) (hk : k+1 ≤ m)
    (live : j (k+1) < m) (small : 3*j (k+1) < 16*j k) :
    ∃ r : Nat, j k = 2^r := by
  obtain ⟨u,r,e⟩ := oddDecomposition (j k) (by omega)
  by_cases pos : u = 0
  · refine ⟨r,?_⟩
    simpa only [pos,Nat.zero_mul,Nat.zero_add,Nat.one_mul] using e
  have h := oddBarrier (w:=2^r) (r:=r) hm hk rfl e (by omega) live
  have a := Nat.mul_le_mul_right (2^r) (ratioNat (u*2+1) (by omega))
  rw [Nat.mul_assoc,Nat.mul_assoc,←e] at a
  omega

theorem closePair (hm : 17 ≤ m) (hk : k+2 ≤ m)
    (live : j (k+2) < m) (small : j (k+1) < 4*j k)
    (next : 3*j (k+2) < 16*j (k+1)) :
    j (k+1) = 2*j k := by
  have li := (act_mono F m 1 (Nat.le_succ (k+1))).trans_lt live
  obtain ⟨r,e⟩ := ratioBarrier hm (by omega : k+1 ≤ m) li (by omega)
  obtain ⟨s,u⟩ := ratioBarrier hm hk live next
  have b := firstGapDouble hm (by omega : k+1 ≤ m) li
  have le (i h : Nat) (d : i ≤ h) : (2:Nat)^i ≤ 2^h :=
    Nat.pow_le_pow_right (by decide) d
  have rs : s = r+1 := by
    by_contra bad
    rcases lt_or_ge s (r+1) with p|p
    · have pp := le s r (by omega)
      omega
    have pp := le (r+2) s (by omega)
    rw [Nat.pow_succ,Nat.pow_succ] at pp
    omega
  rw [e,u,rs,Nat.pow_succ,Nat.mul_comm]

#print axioms ratioBarrier
#print axioms closePair

end Q5Bounds.FiniteTable.JWindow
