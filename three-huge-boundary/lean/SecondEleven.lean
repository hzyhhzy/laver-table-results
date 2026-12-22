import SecondTwelve
import DoubleFloor
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

local notation "D" => ((1:Nat) ⋆ 240)

theorem low240 (hm : 17 ≤ m) : congruent m 16 (1 ⋆ 4) 240 := by
  have e := A17.correct (F 17) A17.verified 1 (by decide) (by decide) 4
  unfold congruent
  rw [Nat.min_eq_left (by omega : 16 ≤ m)]
  apply residue_agree_lower (r:=17) (b:=A17.entry 1 4) _ (by decide : 16 ≤ 17)
  rw [(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
  exact e.trans (Nat.mod_eq_of_lt (e ▸ (F 17).mul_lt 1 4)).symm

theorem B11 (hm : 17 ≤ m) (live : j 16 < m) (b : f 2 7 < j 5)
    (hi : j 15 < f 2 16) : f 2 11 < j 9 := by
  have c := low240 (F:=F) hm
  have x := congruent_transport F m c 1
  have y := congruent_transport F m c 2
  rw [(F m).mul_distrib 1 1 4,mul_next_small F m 1 (by omega) (by decide)] at x
  have q := congruent_trans (congruent_lower (congruent_symm x)
    (top17 live).2.2.2.2.2.2.le) y
  have t : f 240 5 = 9 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have z : f 240 7 = 11 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have l := act_application F m 1 240 5
  rw [t] at l
  have v := act_strict_below_cap F m D _ _ b
    (l.trans_lt ((act_mono F m 1 (by decide : 9 ≤ 16)).trans_lt live))
  have u := v.trans_eq l
  have p := congruent_read F m q (u.trans ((act_mono F m 1 (by decide : 9 ≤ 15)).trans_lt hi))
  rw [act_application,z] at p
  exact p.symm.trans_lt u

#print axioms B11
end Q5Bounds.FiniteTable.JWindow
