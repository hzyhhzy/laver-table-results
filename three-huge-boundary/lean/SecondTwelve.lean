import MiddleRows
import BlockClass
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

local notation "D" => ((1:Nat) ⋆ 14)

theorem lowR1 (hm : 17 ≤ m) : f (2 ⋆ 3) 1 = 5 := by
  have c : congruent m 8 (2 ⋆ 3) 15 := by
    have e := A17.correct (F 17) A17.verified 2 (by decide) (by decide) 3
    unfold congruent
    rw [Nat.min_eq_left (by omega : 8 ≤ m)]
    apply residue_agree_lower (r:=17) (b:=A17.entry 2 3) _ (by decide : 8 ≤ 17)
    rw [(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
    exact e.trans (Nat.mod_eq_of_lt (e ▸ (F 17).mul_lt 2 3)).symm
  have t : f 15 1 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  exact (congruent_read F m (congruent_symm c) (t.trans_lt (by decide : 5 < 8))).symm.trans t

theorem at14_3 (hm : 17 ≤ m) (live : j 16 < m) (r : f 3 5 < j 6) :
    f D 3 < j 6 ∧ f D 6 < j 10 := by
  have c := transport14 (F:=F) (i:=1) hm (by decide)
  change congruent m (j 16) D (2 ⋆ (1 ⋆ 3)) at c
  rw [(F m).mul_distrib 2 1 3,mul_next_small F m 2 (by omega) (by decide)] at c
  have t : f 3 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have eq := act_application F m 3 (2 ⋆ 3) 1
  rw [t,lowR1 hm] at eq
  have hi := act_strict_below_cap F m 1 _ _ (by decide : 6 < 16) live
  have l := eq.trans_lt r
  have v := (congruent_read F m (congruent_symm c) (l.trans hi)).symm.trans_lt l
  refine ⟨v,?_⟩
  have b : f 2 3 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have u : f 15 6 = 10 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have z : 14 ⋆ 1 = 15 := by
    have pow : 2^17 ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
    rw [(F m).mul_one,Nat.mod_eq_of_lt (by omega)]
  have w : D ⋆ 2 = 1 ⋆ 15 := by
    have q := (F m).mul_distrib 1 14 1
    rw [mul_next_small F m 1 (by omega) (by decide),z] at q
    exact q.symm
  have dl := act_application F m D 2 3
  rw [b,w] at dl
  have du := act_application F m 1 15 6
  rw [u] at du
  have cap := (act_mono F m 1 (by decide : 10 ≤ 16)).trans_lt live
  exact dl.symm.trans_lt ((act_strict_below_cap F m _ _ _ v (du.trans_lt cap)).trans_eq du)

theorem B12 (hm : 17 ≤ m) (live : j 16 < m) (r : f 3 5 < j 6)
    (hi : j 15 < f 2 16) : f 2 12 < j 10 := by
  have v := (at14_3 hm live r).2
  have t := transport14 (F:=F) (i:=2) hm (by decide)
  have c := transport14 (F:=F) (i:=1) hm (by decide)
  change congruent m (j 16) D (2 ⋆ (1 ⋆ 3)) at c
  rw [(F m).mul_distrib 2 1 3,mul_next_small F m 2 (by omega) (by decide)] at c
  have q := congruent_trans (congruent_lower c (top17 live).2.2.2.2.2.2.le) (congruent_symm t)
  have g := v.trans ((act_mono F m 1 (by decide : 10 ≤ 15)).trans_lt hi)
  have l := congruent_read F m q g
  have e : f 14 3 = 12 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a : f 2 3 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have h := act_application F m 2 14 3
  rw [e,a] at h
  exact h.symm.trans_lt (l.symm.trans_lt v)

#print axioms B12
end Q5Bounds.FiniteTable.JWindow
