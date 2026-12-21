import Two.SmallGrid

/-! All comparisons below are inside an ordinary finite Laver table.
No assertion that an endpoint exists is required. -/
set_option autoImplicit false
namespace Q5Bounds.Q5.Lower.Two.Small
open Q5Bounds.FiniteTable
variable (F : BinaryFamily) (m : Nat)
local notation "f" => act F m

/-- The double action at 2 is strictly below J₁₁(4) as soon as the latter
is visible. The image of 2 under J₁₂ is 4. Read J₁₂*(J₁∘J₁) only at 2,
on the safe side of the transported congruence. -/
theorem belowTheta (h9 : 9 ≤ m) (h : f 11 4 < m) :
    f 13 (f 13 2) < f 11 4 := by
  have d := getBase F m h9
  let C := (F m).mul 12 11
  have value : f C 4 = f 11 4 := by
    have a := act_application F m 12 11 2
    rw [d.a2,d.k2,d.am] at a
    exact a
  have small : f C 2 < f 11 4 := by
    rw [←value]
    exact act_strict_below_cap F m C _ _ (by decide) (by rw [value];exact h)
  have lift := congruent_transport F m d.eleven 12
  rw [d.am,(F m).mul_comp] at lift
  have s := congruent_read F m lift small
  have n : (F m).mul 12 1 = 13 := by
    have p : 512 ≤ 2^m := Nat.pow_le_pow_right (n:=2) (by decide) h9
    rw [(F m).mul_one, Nat.mod_eq_of_lt (by omega)]
  rw [n, act_composition] at s
  exact s.symm.trans_lt small

/-- Every order attaining period 32 supplies a strict chain of smaller
endpoints. With A₁₇(13,4) evaluated separately, the middle one is J₁₃(16). -/
theorem fromFirstRow (h : PeriodAtLeast32 (F m)) :
    bound F m < f 13 (f 13 2) ∧ f 13 (f 13 2) < f 11 4 ∧
    f 11 4 < f 1 4 ∧ f 1 4 < m := by
  have d := higherData F m h
  have h9 := (threshold_gt_nine F m h).le
  have lt := d.five_lt_six.trans (d.six_lt_seven.trans (d.seven_lt_eight.trans d.eight_lt_upper))
  have e := belowTheta F m h9 (lt.trans d.upper_below)
  exact ⟨lower F m h9 (e.trans (lt.trans d.upper_below)), e, lt, d.upper_below⟩

/-- Period at least 2^17 in the thirteenth row. -/
def Row13 : Prop := ∀ p, (F m).FirstZero 13 p → 2^17 ≤ p

theorem row13_iff : Row13 F m ↔ (F m).mul 13 65536 ≠ 0 := by
  constructor
  · intro h hz
    obtain ⟨p,hp⟩ := (F m).exists_firstZero 13
    have step := h p hp
    exact hp.2.2 65536 (by decide) (by omega) hz
  · intro nz p hp
    obtain ⟨k,_,hk⟩ := period_is_power_two F m 13 p hp
    rw [hk]
    by_cases le : 17 ≤ k
    · exact Nat.pow_le_pow_right (by decide) le
    have dv : 2^k ∣ 2^16 := Nat.pow_dvd_pow 2 (by omega)
    apply False.elim
    apply nz
    apply ((F m).firstZero_iff_mod hp 65536).mpr
    rw [hk]
    exact Nat.mod_eq_zero_of_dvd dv

theorem row13_live : Row13 F m ↔ f 13 16 < m := by
  rw [row13_iff, ← Nat.not_le, le_act_iff F m 13 16 m le_rfl]

theorem row13_size (h : Row13 F m) : 17 ≤ m := by
  obtain ⟨p,hp⟩ := (F m).exists_firstZero 13
  obtain ⟨k,km,hk⟩ := period_is_power_two F m 13 p hp
  have size := h p hp
  rw [hk] at size
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp size).trans km

theorem fromZero (h : Row13 F m) (e : f 13 2 = 16) :
    bound F m < f 13 16 ∧ f 13 16 < m := by
  have l := (row13_live F m).mp h
  have h9 := (show 9 ≤ 17 by decide).trans (row13_size F m h)
  rw [←e] at l ⊢
  exact ⟨lower F m h9 l, l⟩

#print axioms belowTheta
#print axioms fromFirstRow
end Q5Bounds.Q5.Lower.Two.Small
