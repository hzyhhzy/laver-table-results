import Two.SmallGate

/-! Endpoint comparisons, with a single small table evaluation separated
from the algebraic derivation. The evaluation is supplied by Two.A17. -/
set_option autoImplicit false
namespace Q5Bounds.Q5.Lower.Two.Small
open Q5Bounds.FiniteTable
variable (F : BinaryFamily) (m : Nat)
local notation "f" => act F m

/-- Strict unsaturation at any one order pins down the least order. -/
theorem threshold {a x : Nat} (live : f a x < m) :
    (F (f a x + 1)).mul a (2^x) ≠ 0 ∧
    ∀ i, i < f a x + 1 → (F i).mul a (2^x) = 0 := by
  constructor
  · exact (le_act_iff F m a x _ live).not.mp (Nat.not_succ_le_self _)
  · intro i hi
    exact (le_act_iff F m a x i (by omega)).mp (Nat.le_of_lt_succ hi)

variable (eval17 : (F 17).mul 13 4 = 65536)
include eval17

theorem act13 : f 13 2 = min m 16 := by
  let i := min m 16
  have il : i ≤ 16 := Nat.min_le_right ..
  have le : i ≤ m := Nat.min_le_left ..
  have p := (F 17).projection (F i) (Nat.pow_dvd_pow 2 (by omega)) 13 4
  rw [eval17,show 65536 % 2^i = 0 from Nat.mod_eq_zero_of_dvd
    (Nat.pow_dvd_pow 2 il : 2^i ∣ 2^16)] at p
  have low : i ≤ f 13 2 := (le_act_iff F m 13 2 i le).mpr p.symm
  have hm := act_le F m 13 2
  apply Nat.le_antisymm _ low
  refine le_min hm ?_
  by_contra high
  have v : 17 ≤ f 13 2 := by omega
  have q := (le_act_iff F m 13 2 17 (v.trans hm)).mp v
  rw [show (2:Nat)^2 = 4 by decide,eval17] at q
  contradiction

theorem thirteenChain (h : PeriodAtLeast32 (F m)) :
    Row13 F m ∧ bound F m < f 13 16 ∧ f 13 16 < f 11 4 ∧
    f 11 4 < f 1 4 ∧ f 1 4 < m := by
  obtain ⟨b,c,d,e⟩ := fromFirstRow F m h
  have l := le_act F m 13 _ (act_le F m 13 2)
  have t : f 13 2 < m := l.trans_lt (c.trans (d.trans e))
  have eq := act13 F m eval17
  have z : f 13 2 = 16 := by omega
  rw [z] at b c
  exact ⟨(row13_live F m).mpr (c.trans (d.trans e)), b,c,d,e⟩

theorem thirteenWindow (h : Row13 F m) :
    ∃ c, c < bound F m ∧ bound F m < f 13 16 ∧ f 13 16 < m ∧
      ∀ {n s}, n ≤ gridLimit → 2 ≤ s → s < n → Diagram F c n s := by
  have h17 := row13_size F m h
  have z : f 13 2 = 16 := (act13 F m eval17).trans (Nat.min_eq_right (by omega))
  have d := fromZero F m h z
  obtain ⟨c,lt,win⟩ := belowBound (F:=F) (m:=m) (by omega) (d.1.trans d.2)
  exact ⟨c,lt,d.1,d.2,win⟩

#print axioms thirteenChain
#print axioms thirteenWindow
end Q5Bounds.Q5.Lower.Two.Small
