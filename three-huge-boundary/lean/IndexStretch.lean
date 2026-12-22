import InitialRun
import Two.Diagram
import Q5Bounds.Q5.Lower.AtlasDyadic
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

private theorem baseOne (hm : 1 ≤ m) : j 0 = 1 := by
  rw [act_zero]
  exact signature_pow m 1 hm

theorem indexPair (F : BinaryFamily) (a : Nat) (hi : i+1 ≤ m) :
    f (a ⋆ (2^i-1)) (f a 0) = f a i ∧
    f (a ⋆ (2^i-1)) (f a 1) = f a (i+1) := by
  constructor
  · rw [act_application,act_zero,Nat.sub_add_cancel (Nat.two_pow_pos i),
      signature_pow m i (by omega)]
  · rw [act_application,Q5.Lower.Two.boundary hi (baseOne (by omega))]

/-- If an actor fixes zero, its first stride is a lower bound for all
successive strides before the cap. -/
theorem minStride (z : f a 0 = 0) (li : f a (i+1) < m) :
    f a i + f a 1 ≤ f a (i+1) := by
  have hi : i+1 ≤ m := by
    by_contra h
    have top := act_mono F m a (by omega : m ≤ i+1)
    have := le_act F m a m le_rfl
    omega
  obtain ⟨r,s⟩ := indexPair F a hi
  rw [z] at r
  have t := act_distance F m (a ⋆ (2^i-1)) (Nat.zero_le _) (s.trans_lt li)
  rwa [r,s,Nat.sub_zero] at t

theorem linearStretch (z : f a 0 = 0) (li : f a i < m) :
    f a 1 * i ≤ f a i := by
  induction i with
  | zero => rw [Nat.mul_zero]; exact Nat.zero_le _
  | succ i ih =>
    have e := ih ((act_mono F m a (Nat.le_succ i)).trans_lt li)
    rw [Nat.mul_succ]
    exact (Nat.add_le_add_right e _).trans (minStride z li)

theorem minFactor (z : f a 0 = 1) (li : f a (i+1) < m) :
    f a i * f a 1 ≤ f a (i+1) := by
  have hi : i+1 ≤ m := by
    by_contra h
    have top := act_mono F m a (by omega : m ≤ i+1)
    have := le_act F m a m le_rfl
    omega
  obtain ⟨r,s⟩ := indexPair F a hi
  rw [z] at r
  have y : f (a ⋆ (2^i-1)) 0 = 0 := by
    apply fixes_below_signature
    rw [signature_mul]
    exact z.symm ▸ (lt_of_lt_of_le (by omega : 0 < f a 0)
      (act_mono F m a (Nat.zero_le _)))
  have t := linearStretch y (s.trans_lt li)
  rwa [r,s] at t

/-- The second live index of an actor taking 0 to 1 is a lower bound
for the multiplication factor at every further step. -/
theorem powerStretch (z : f a 0 = 1) (li : f a i < m) :
    (f a 1)^i ≤ f a i := by
  induction i with
  | zero => simp only [Nat.pow_zero,z,Nat.le_refl]
  | succ i ih =>
    have e := ih ((act_mono F m a (Nat.le_succ i)).trans_lt li)
    rw [Nat.pow_succ]
    exact (Nat.mul_le_mul_right _ e).trans (minFactor z li)

theorem stretchedPair (hm : 17 ≤ m) {r t : Nat}
    (x : f a 0 = 0) (u : f a 1 = r) (v : f a 2 = t) (live : j t < m) :
    (j r)^(j r) ≤ j t := by
  have j0 : j 0 = 1 := baseOne (by omega)
  have j1 : j 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have j2 : j 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  let P := 1 ⋆ a
  have p0 : f P 0 = 0 := by
    apply fixes_below_signature
    unfold P
    rw [signature_mul]
    exact lt_of_lt_of_le (by omega : 0 < j 0) (act_mono F m 1 (Nat.zero_le _))
  have p1 : f P 1 = 1 := by
    have h := act_application F m 1 a 0
    rw [j0,x,j0] at h
    exact h
  have p2 : f P 2 = j r := by rw [← j1,show P = 1 ⋆ a from rfl,act_application,u]
  have p4 : f P 4 = j t := by rw [← j2,show P = 1 ⋆ a from rfl,act_application,v]
  have z := act_application F m P 1 0
  have y := act_application F m P 1 1
  have l := act_application F m P 1 2
  rw [p0,j0,p1] at z
  rw [p1,j1,p2] at y
  rw [p2,j2,p4] at l
  have e := powerStretch z (l.trans_lt live)
  rwa [y,l] at e

theorem stretchedFourth (hm : 17 ≤ m) (live : j 8 < m) :
    (j 4)^(j 4) ≤ j 8 :=
  stretchedPair (a:=14) hm
    (aux17 hm (by decide) (by decide) (by decide +kernel) (by decide))
    (aux17 hm (by decide) (by decide) (by decide +kernel) (by decide))
    (aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)) live

theorem stretchedEighth (hm : 17 ≤ m) (live : j 16 < m) :
    (j 8)^(j 8) ≤ j 16 :=
  stretchedPair (a:=254) hm
    (aux17 hm (by decide) (by decide) (by decide +kernel) (by decide))
    (aux17 hm (by decide) (by decide) (by decide +kernel) (by decide))
    (aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)) live

#print axioms stretchedFourth
#print axioms stretchedEighth

end Q5Bounds.FiniteTable.JWindow
