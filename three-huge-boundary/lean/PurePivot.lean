import Flip14
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

local notation "T" => ((1 : Nat) ⋆ 2)
local notation "K" => (j 4)
local notation "μ" => (f 7 2)

theorem firstFifth (hm : 17 ≤ m) : f (1 ⋆ 5) 3 = 10 := by
  have c : congruent m 17 (1 ⋆ 5) 65778 := by
    unfold congruent
    rw [Nat.min_eq_left hm,(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
    exact (A17.correct (F 17) A17.verified 1 (by decide) (by decide) 5).trans (by decide +kernel)
  have e : f 65778 3 = 10 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  exact (congruent_read F m (congruent_symm c) (e.trans_lt (by decide))).symm.trans e

theorem paylow (hm : 17 ≤ m) (cap : K < m) :
    f 6 4 < K ∧ f 7 μ < f 6 3 := by
  have a31 : f 3 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a51 : f 5 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a61 : f 6 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a71 : f 7 1 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a11 : f 1 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have hb : f 5 3 = K := (commonK hm).2.2
  have hc : f 6 3 = f 5 2 := by simpa only [a51,a11] using next_small F m 5 1 (by omega) (by decide)
  have hd : f 7 3 = f 6 2 := by simpa only [a61,a11] using next_small F m 6 1 (by omega) (by decide)
  have h6 : f 6 3 < m := hc.trans_lt ((act_mono F m 5 (by decide : 2 ≤ 3)).trans_lt (hb.trans_lt cap))
  have u : 4 ≤ f 6 2 := (a71.symm.trans_le (act_mono F m 7 (by decide : 1 ≤ 3))).trans_eq hd
  have d := guarded_double F m 5 2 (low_square F m (by omega)) a31 (hb.trans_lt cap) (by rw [a51];decide)
  have e := guarded_double F m 6 2 (low_square F m (by omega)) a31 h6 (by rw [a61];decide)
  rw [mul_next_small F m 5 (by omega) (by decide),hb] at d
  rw [mul_next_small F m 6 (by omega) (by decide)] at e
  exact ⟨(act_mono F m 6 u).trans_lt d,e⟩

theorem ge17 (hm : 17 ≤ m) : 17 ≤ μ := by
  apply (le_act_iff F m 7 2 17 hm).2
  exact (A17.correct (F 17) A17.verified 7 (by decide) (by decide) 4).trans (by decide +kernel)

/-- The second square of row 5 is not used. Its first square is 4*2, which
    sends 4 to the row-4 image of 6. The low value (1*5)(3) is just 10. -/
theorem pay6 (hm : 17 ≤ m) (cap : f 5 μ < m) :
    f 6 (j 8) < f 5 10 ∧ f 5 10 < f 5 μ := by
  have a43 : f 4 3 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a23 : f 2 3 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a33 : f 3 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a13 : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have n := ge17 (F:=F) hm
  have vk := (commonK (F:=F) hm).2.2
  have t10 := act_strict_below_cap F m 5 10 _ (by omega) cap
  have k : K < m := vk.symm.trans_lt ((act_mono F m 5 (by omega : 3 ≤ μ)).trans_lt cap)
  have two : f 2 8 = j 8 := by simpa only [a13] using next_small F m 1 3 (by omega) (by decide)
  have three : f 3 6 = j 8 := by simpa only [a23,a13,two] using next_small F m 2 3 (by omega) (by decide)
  have four : f 4 5 = f 3 8 := by simpa only [a33,a13] using next_small F m 3 3 (by omega) (by decide)
  have comp : (5 ⋆ 5) = (4 ⋆ 2) := by
    have a := (F m).mul_distrib 4 1 1
    rw [mul_next_small F m 4 (by omega) (by decide),mul_next_small F m 1 (by omega) (by decide)] at a
    exact a.symm
  have hit : f (5 ⋆ 5) 4 = f 4 6 := by
    rw [comp]
    have a := act_application F m 4 2 3
    rwa [a43,a23] at a
  have low : j 8 ≤ f (5 ⋆ 5) 4 := by
    rw [hit,← three]
    exact (act_mono F m 3 (by decide : 6 ≤ 8)).trans
      (four.symm.trans_le (act_mono F m 4 (by decide : 5 ≤ 6)))
  have top : f (5 ⋆ (1 ⋆ 5)) K = f 5 10 := by
    have g := act_application F m 5 (1 ⋆ 5) 3
    rwa [vk,firstFifth hm] at g
  have g := act_strict_below_cap F m _ _ _ (paylow hm k).1 (top.trans_lt (t10.trans cap))
  rw [top,(F m).mul_distrib 5 1 5,mul_next_small F m 5 (by omega) (by decide),
      act_application] at g
  exact ⟨(act_mono F m 6 low).trans_lt g,t10⟩

theorem triple_pay {x : Nat} (hm : 17 ≤ m) (l : f 7 x < f 6 3)
    (live : f 6 (j 8) < m) : f 7 (f 7 (f 7 x)) < f 6 (j 8) := by
  have a : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have r : f 7 (f 6 3) = f 6 8 := by
    simpa only [a] using next_small F m 6 3 (by omega) (by decide)
  have t : f 7 (f 6 8) = f 6 (j 8) := next_small F m 6 8 (by omega) (by decide)
  have t' := t.trans_lt live
  have p := act_strict_below_cap F m 7 _ _ l (r.trans_lt ((le_act F m 7 _ (act_le ..)).trans_lt t'))
  exact (act_strict_below_cap F m 7 _ _ (p.trans_eq r) t').trans_eq t

theorem top17 (live : j 16 < m) :
    f 7 (f 7 (f 7 μ)) < f 6 (j 8) ∧
    f 6 (j 8) < f 5 10 ∧ f 5 10 < f 5 μ ∧ f 5 μ < f 4 16 ∧
    f 4 16 < f 3 16 ∧ f 3 16 < f 2 16 ∧ f 2 16 < j 16 := by
  have hm : 17 ≤ m := by
    apply Nat.le_of_not_gt
    intro h
    have l := le_act F m 1 m le_rfl
    exact live.not_ge (l.trans (act_mono F m 1 (by omega)))
  obtain ⟨t,b⟩ := descent16 hm live
  have c3 := t.trans (b.trans live)
  have d := descent4 hm c3
  have c4 := d.trans c3
  have e := descent5 hm c4
  have c5 := e.trans c4
  obtain ⟨x,y⟩ := pay6 hm c5
  have c6 := x.trans (y.trans c5)
  have k := (act_mono F m 1 (by decide : 4 ≤ 16)).trans_lt live
  exact ⟨triple_pay hm (paylow hm k).2 c6,x,y,e,d,t,b⟩

#print axioms top17

end Q5Bounds.FiniteTable.JWindow
