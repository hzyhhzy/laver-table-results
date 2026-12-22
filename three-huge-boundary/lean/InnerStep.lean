import Flip14
import DyadicNext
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

private theorem small23 (hm : 17 ≤ m) : f (2 ⋆ 3) 1 = 5 := by
  have c : congruent m 8 (2 ⋆ 3) 15 := by
    have e := A17.correct (F 17) A17.verified 2 (by decide) (by decide) 3
    unfold congruent
    rw [Nat.min_eq_left (by omega : 8 ≤ m)]
    apply residue_agree_lower (r:=17) (b:=A17.entry 2 3) _ (by decide : 8 ≤ 17)
    rw [(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
    exact e.trans (Nat.mod_eq_of_lt (e ▸ (F 17).mul_lt 2 3)).symm
  have t : f 15 1 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  exact (congruent_read F m (congruent_symm c) (t.trans_lt (by decide : 5 < 8))).symm.trans t


private theorem innerCong (hm : 17 ≤ m) :
    congruent m (j 5) Z (D ⋆ 3) ∧
    congruent m (j 5) Z (2 ⋆ 15) ∧
    congruent m (j 5) D (3 ⋆ (2 ⋆ 3)) := by
  have a11 : f 1 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a13 : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a151 : f 15 1 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have t := next_small F m 1 3 (by omega) (by decide)
  rw [a13] at t
  have left : j 5 ≤ f 2 16 :=
    (act_mono F m 1 (by decide : 5 ≤ 8)).trans
      (t.symm.le.trans (act_mono F m 2 (by decide : 8 ≤ 16)))
  have mid := congruent_lower (transport14 (F:=F) (i:=1) hm (by decide))
    (act_mono F m 1 (by decide : 5 ≤ 16))
  change congruent m (j 5) D (2 ⋆ (1 ⋆ 3)) at mid
  have rel := congruent_trans mid
    (congruent_lower (congruent_transport F m (low14 hm).1 2) left)
  rw [(F m).mul_distrib 2 1 3,mul_next_small F m 2 (by omega) (by decide)] at mid
  have hd : congruent m 2 (D ⋆ 1) 1 := by
    have sd : 2 ≤ signature m D := by
      rw [signature_mul]
      have e : signature m 14 = 1 := by
        apply le_antisymm
        · by_contra bad
          have := (le_signature m 14 2 (by omega)).mp (by omega)
          revert this; decide
        · exact (le_signature m 14 1 (by omega)).mpr (by decide)
      rw [e,a11]
    have dv : congruent m 2 D 0 := by
      unfold congruent
      rw [Nat.min_eq_left (by omega : 2 ≤ m),Nat.zero_mod]
      exact (le_signature m D 2 (by omega)).mp sd
    have e := congruent_mul F m dv (congruent_refl m 2 1)
    rwa [mul_next_small F m 0 (by omega) (by decide)] at e
  have step : 14 ⋆ 1 = 15 := by
    have pow : 2^17 ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
    rw [(F m).mul_one,Nat.mod_eq_of_lt (by omega)]
  have e : D ⋆ 2 = G := by
    have q := (F m).mul_distrib 1 14 1
    rw [mul_next_small F m 1 (by omega) (by decide),step] at q
    exact q.symm
  have m2 : f G 2 = j 5 := by
    simpa only [a11,a151] using act_application F m 1 15 1
  have b := congruent_transport F m (congruent_symm hd) G
  rw [m2] at b
  have d : D ⋆ 3 = G ⋆ (D ⋆ 1) := by
    have q := (F m).mul_distrib D 2 1
    rwa [mul_next_small F m 2 (by omega) (by decide),e] at q
  rw [←d] at b
  refine ⟨b,congruent_trans b ?_,mid⟩
  have ht := congruent_mul F m rel (congruent_refl m (j 5) 3)
  have z := (F m).mul_distrib 2 14 1
  rw [step,mul_next_small F m 2 (by omega) (by decide)] at z
  rwa [z]

theorem innerEnds (hm : 17 ≤ m) :
    f Z 0 = K ∧ f Z K = j 5 := by
  have a10 : f 1 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a11 : f 1 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a150 : f 15 0 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a151 : f 15 1 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a : f G 0 = 0 := by
    have h : 0 < signature m G := by
      rw [signature_mul]
      exact a10.symm.le.trans (act_mono F m 1 (Nat.zero_le _))
    exact fixes_below_signature F m G 0 h
  have b : f G 1 = K := by
    simpa only [a10,a150] using act_application F m 1 15 0
  have c : f G 2 = j 5 := by
    simpa only [a11,a151] using act_application F m 1 15 1
  constructor
  · simpa only [a,a10,b] using act_application F m G 1 0
  · simpa only [b,a11,c] using act_application F m G 1 1

theorem innerStep (hm : 17 ≤ m) (live : j 5 < m) :
    f Z 1 = f 3 5 ∧ f Z 2 = f 2 5 ∧ f Z 4 = f 2 6 ∧ f Z 6 = f 2 7 := by
  have a10 : f 1 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a13 : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a21 : f 2 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a22 : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a23 : f 2 3 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a31 : f 3 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a151 : f 15 1 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a152 : f 15 2 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a153 : f 15 3 = 7 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have cap := (innerEnds (F:=F) hm).2
  have k : 8 < K := a13.symm.trans_lt
    (act_strict_below_cap F m 1 3 4 (by decide)
      ((act_mono F m 1 (by decide : 4 ≤ 5)).trans_lt live))
  have lt (i : Nat) (hi : i ≤ 6) : f Z i < j 5 :=
    (act_strict_below_cap F m Z i K (by omega) (cap.trans_lt live)).trans_eq cap
  obtain ⟨p,q,r⟩ := innerCong (F:=F) hm
  have d : f D 1 = 1 := by
    have e : f 14 0 = 0 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    simpa only [e,a10] using act_application F m 1 14 0
  constructor
  · have k1 := congruent_read F m p (lt 1 (by decide))
    have eq := act_application F m D 3 1
    rw [d,a31] at eq
    have md := congruent_read F m r ((k1.trans eq).symm.trans_lt (lt 1 (by decide)))
    have v := act_application F m 3 (2 ⋆ 3) 1
    rw [a31,small23 hm] at v
    exact k1.trans (eq.trans (md.trans v))
  refine ⟨?_,?_,?_⟩
  · rw [congruent_read F m q (lt 2 (by decide))]
    simpa only [a21,a151] using act_application F m 2 15 1
  · rw [congruent_read F m q (lt 4 (by decide))]
    simpa only [a22,a152] using act_application F m 2 15 2
  · rw [congruent_read F m q (lt 6 (by decide))]
    simpa only [a23,a153] using act_application F m 2 15 3

#print axioms innerStep

end Q5Bounds.FiniteTable.JWindow
