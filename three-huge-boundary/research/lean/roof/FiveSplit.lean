import FiveLimit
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

theorem splitTwoAtFive (hm : 17 ≤ m) (hz : z%16=2 ∨ z%16=10) :
    ∃ d, (4 ≤ σ d ∨ σ d = 3) ∧ congruent m 16 z (d ⋆ 2) := by
  let a := z % 65536
  let d := 4*(a/4)
  have le : a < 65536 := Nat.mod_lt z (by decide)
  have e : a%16=2 ∨ a%16=10 := by unfold a; omega
  have low : d < 65536 := by unfold d; omega
  have sig : 3 ≤ σ d := (le_signature _ _ 3 (by omega : 3 ≤ m)).2 (by unfold d; omega)
  refine ⟨d,by omega,?_⟩
  unfold congruent
  rw [Nat.min_eq_left (by omega : 16 ≤ m),(F m).projection (F 16)
    (Nat.pow_dvd_pow 2 (show 16 ≤ m by omega))]
  have c : (F 16).mul d 2 = d+2 :=
    wallAddCell (i:=a/4) (k:=2) (b:=2) (by unfold WCase; decide) low
  rw [c]
  change a=d+2
  unfold d
  omega

theorem splitEightAtFive (hm : 17 ≤ m) (hb : σ b = 3) :
    ∃ d, 4 ≤ σ d ∧ congruent m 16 b (d ⋆ 8) := by
  have e := residue_at_signature (by omega : 3 < m) hb
  have r7 : (b-1)%2^4 = 7 := by omega
  obtain ⟨d,sd,h⟩ := wallDecompose (F:=F) (by omega : 16 ≤ m)
    (by unfold WCase;decide : WCase 4 7) r7
  refine ⟨d,sd,?_⟩
  have t := congruent_mul F m h (congruent_refl m 16 1)
  rw [(F m).mul_one, Nat.sub_add_cancel (show 1≤b by omega)] at t
  have a70 : f 7 0 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have low : f (d ⋆ 7) 0 = 3 := by
    have p := act_application F m d 7 0
    rwa [fixes_below_signature F m d _ (by omega : 0 < σ d), a70,
      fixes_below_signature F m d _ (by omega : 3 < σ d)] at p
  have skip : 16 ≤ f (d ⋆ 7) 4 := by
    by_contra! u
    have v := (classify (by omega : 16 ≤ m) u).1
    omega
  have p := congruent_transport F m (congruent_lower (app_critical F m d 1) sd) (d ⋆ 7)
  rw [←(F m).mul_distrib, mul_next_small F m 7 (by omega) (by decide)] at p
  have q := congruent_trans t (congruent_symm (congruent_lower p skip))
  unfold congruent at q ⊢
  rw [Nat.min_eq_left (show 16 ≤ m by omega)]
  rwa [Nat.min_eq_left (show 16 ≤ m by omega),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2
    (show 16 ≤ m by omega))] at q

theorem highTenAtFive (hm : 17 ≤ m) {d : Nat} (sd : σ d = 3)
    (h : congruent m 16 z (d ⋆ 2)) (hb : σ b = 3) (entry : f (1 ⋆ z) 3 = 5) :
    j 16 ≤ f ((1 ⋆ z) ⋆ b) 5 := by
  have t := threeSkip (F:=F) hm sd
  have a22 : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have e := act_application F m d 2 2
  rw [fixes_below_signature _ _ _ _ (by omega : 2 < σ d),a22] at e
  have k := congruent_action_ge F m (congruent_symm h) (t.trans_eq e.symm)
  have j2 : j 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have eq : f (1 ⋆ z) 4 = j (f z 2) := by rw [←j2,act_application]
  have l4 := (act_mono F m 1 k).trans_eq eq.symm
  have b3 : 4 ≤ f b 3 := by
    by_contra! no
    have := act_gt_input F m b 3 hb.le (by omega)
    omega
  have t3 := l4.trans (act_mono F m _ b3)
  rw [←act_application] at t3
  rwa [entry] at t3
end Q5Bounds.FiniteTable.JWindow
