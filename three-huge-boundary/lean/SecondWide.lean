import SecondEleven
import SecondEight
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

theorem low255 (hm : 17 ≤ m) : congruent m 16 (240 ⋆ 15) 255 := by
  have e := A17.correct (F 17) A17.verified 240 (by decide) (by decide) 15
  unfold congruent
  rw [Nat.min_eq_left (by omega : 16 ≤ m)]
  apply residue_agree_lower (r:=17) (b:=A17.entry 240 15) _ (by decide : 16 ≤ 17)
  rw [(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
  exact e.trans (Nat.mod_eq_of_lt (e ▸ (F 17).mul_lt 240 15)).symm

theorem B255eight (hm : 17 ≤ m) (live : j 16 < m) (b : f (2 ⋆ 15) 8 < j 5)
    (hi : j 15 < f 2 16) : f (2 ⋆ 255) 8 < j 9 := by
  have c := low240 (F:=F) hm
  have x := congruent_transport F m c 1
  have y := congruent_transport F m c 2
  rw [(F m).mul_distrib 1 1 4,mul_next_small F m 1 (by omega) (by decide)] at x
  have q := congruent_trans (congruent_lower (congruent_symm x)
    (top17 live).2.2.2.2.2.2.le) y
  have t : f 240 5 = 9 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have l := act_application F m 1 240 5
  rw [t] at l
  have v := act_strict_below_cap F m D _ _ b
    (l.trans_lt ((act_mono F m 1 (by decide : 9 ≤ 16)).trans_lt live))
  have u := v.trans_eq l
  have above := (act_mono F m 1 (by decide : 9 ≤ 15)).trans_lt hi
  have r := (congruent_read F m q (u.trans above)).symm.trans_lt u
  have four : f 2 4 = j 4 := by
    have d : j 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    simpa only [d] using next_small F m 1 2 (by omega) (by decide)
  have floor : 8 < j 4 := by
    have e : j 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    exact e.symm.trans_lt (act_strict_below_cap F m 1 _ _ (by decide)
       ((act_mono F m 1 (by decide : 4 ≤ 16)).trans_lt live))
  have sc : 8 < signature m (2 ⋆ 240) := by
    have s : signature m 240 = 4 := by
      have z : 4 ≤ signature m 240 := (le_signature m 240 4 (by omega)).mpr (by decide)
      have a : ¬ 5 ≤ signature m 240 := mt (le_signature m 240 5 (by omega)).mp (by decide)
      omega
    rw [signature_mul,s,four]
    exact floor
  have eq := act_application F m (2 ⋆ 240) (2 ⋆ 15) 8
  rw [fixes_below_signature F m _ _ sc,←(F m).mul_distrib] at eq
  have a := congruent_transport F m (low255 (F:=F) hm) 2
  exact (congruent_read F m a (eq.trans_lt (r.trans above))).symm.trans_lt (eq.trans_lt r)

#print axioms B255eight
end Q5Bounds.FiniteTable.JWindow
