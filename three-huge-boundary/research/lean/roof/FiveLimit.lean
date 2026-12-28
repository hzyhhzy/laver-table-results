import FiveEntry
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k z : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
local notation "K" => j 4
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
private theorem small237 (hm : 17 ≤ m) : f (2 ⋆ 3) 3 = 7 := by
  have c : congruent m 8 (2 ⋆ 3) 15 := by
    have e := A17.correct (F 17) A17.verified 2 (by decide) (by decide) 3
    unfold congruent
    rw [Nat.min_eq_left (by omega : 8 ≤ m)]
    apply residue_agree_lower (r:=17) (b:=A17.entry 2 3) _ (by decide : 8 ≤ 17)
    rw [(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
    exact e.trans (Nat.mod_eq_of_lt (e ▸ (F 17).mul_lt 2 3)).symm
  have t : f 15 3 = 7 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  exact (congruent_read F m (congruent_symm c) (t.trans_lt (by decide : 7 < 8))).symm.trans t



theorem sixteenPastSeven (hm : 17 ≤ m) (live : j 7 < m) :
    j 7 < f (1 ⋆ 2) 16 := by
  have a13 : j 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a12 : j 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a22 : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a144 : f 14 4 = 16 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have vv := (act_mono F m 1 (by decide : 4 ≤ 7)).trans_lt live
  have h : f (1 ⋆ 2) 4 = K := by rw [←a12,act_application,a22,a12]
  have hi : 8 < K := a13.symm.trans_lt (act_strict_below_cap F m 1 3 4 (by decide) vv)
  by_contra! no
  have u : f ((1 ⋆ 2) ⋆ 14) K = f (1 ⋆ 2) 16 := by
    rw [←h,act_application,a144]
  have v := (act_strict_below_cap F m ((1 ⋆ 2) ⋆ 14) _ _ hi
    (u.trans_lt (no.trans_lt live))).trans_eq u
  have w := congruent_transport F m (congruent_symm (low14 (F:=F) hm).1) (1 ⋆ 2)
  have r := congruent_read F m w v
  rw [←(F m).mul_distrib, ←a13, act_application, small237 hm] at r
  rw [a13] at r
  exact (not_lt_of_ge no) (r.symm.trans_lt v)

theorem threeSkip (hm : 17 ≤ m) (sig : σ b = 3) : 16 ≤ f b 4 := by
  by_contra! no
  have h := classify (by omega : 16 ≤ m) no
  rw [fixes_below_signature F m b 0 (by omega)] at h
  have a := act_gt_input F m b 3 sig.le (by omega)
  omega

theorem fiveFixedLeft (hm : 17 ≤ m) (live : j 7 < m) (sig : σ b = 3) :
    j 7 < f ((1 ⋆ 2) ⋆ b) K := by
  have a12 : j 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a22 : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have h : f (1 ⋆ 2) 4 = K := by rw [←a12,act_application,a22,a12]
  rw [←h,act_application]
  exact (sixteenPastSeven hm live).trans_le (act_mono F m _ (threeSkip hm sig))

#print axioms fiveFixedLeft
end Q5Bounds.FiniteTable.JWindow
