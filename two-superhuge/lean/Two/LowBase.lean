import Two.Diagram

/-! Guarded low congruences for a single table, allowing *all* higher
points including theta to be saturated. Adapted from HigherConstants.lean. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Q5Bounds.Q5.Lower.Two.Small
open Q5Bounds.FiniteTable Q5Bounds.FiniteTable.LowProducts

theorem step (F : BinaryFamily) (m n x : Nat) (hm : 9 ≤ m) (hn : n ≤ 15) :
    act F m (n+1) (act F m n x) = act F m n (act F m 1 x) := by
  have hp : 512 ≤ 2 ^ m := Nat.pow_le_pow_right (n:=2) (by decide) hm
  have en : (F m).mul n 1 = n+1 := by rw [(F m).mul_one,Nat.mod_eq_of_lt (by omega)]
  rw [←en]; exact act_application F m n 1 x

open private Q5Bounds.FiniteTable.LowProducts.correct from Q5Bounds.Q5.Lower.AtlasProducts

theorem v14_2 (T : FiniteTable 512) : T.mul 14 2 = 240 := Q5Bounds.FiniteTable.LowProducts.correct T 14 (by decide) 2
theorem v3_8 (T : FiniteTable 512) : T.mul 3 8 = 480 := Q5Bounds.FiniteTable.LowProducts.correct T 3 (by decide) 8
theorem v7_1 (T : FiniteTable 512) : T.mul 7 1 = 8 := Q5Bounds.FiniteTable.LowProducts.correct T 7 (by decide) 1
theorem v2_2 (T : FiniteTable 512) : T.mul 2 2 = 12 := Q5Bounds.FiniteTable.LowProducts.correct T 2 (by decide) 2
theorem v3_1 (T : FiniteTable 512) : T.mul 3 1 = 4 := Q5Bounds.FiniteTable.LowProducts.correct T 3 (by decide) 1
theorem v15_1 (T : FiniteTable 512) : T.mul 15 1 = 16 := Q5Bounds.FiniteTable.LowProducts.correct T 15 (by decide) 1
theorem v15_4 (T : FiniteTable 512) : T.mul 15 4 = 64 := Q5Bounds.FiniteTable.LowProducts.correct T 15 (by decide) 4

theorem lowThree (F : BinaryFamily) (m : Nat) (h : 9 ≤ m) :
    act F m 3 3 = 5 :=
  act_from_low F m 3 3 480 5 h (v3_8 (F 9)) (by decide) (by decide)

structure Base (F : BinaryFamily) (m : Nat) : Prop where
  mu : 9 ≤ act F m 7 2
  k0 : act F m 11 0 = 2
  k1 : act F m 11 1 = 4
  k2 : act F m 11 2 = act F m 7 2
  a2 : act F m 12 2 = 4
  a4 : act F m 12 4 = act F m 7 2
  am : act F m 12 (act F m 7 2) = act F m 11 4
  b0 : act F m 13 0 = 1
  b1 : act F m 13 1 = 4
  b4 : act F m 13 4 = act F m 7 2
  eight : congruent m (act F m 7 2) 8 ((F m).mul 3 2)
  ten : congruent m (act F m 7 2) 10 ((F m).mul 8 2)
  eleven : congruent m (act F m 7 2) 11 ((F m).comp 1 1)

theorem getBase (family : BinaryFamily) (m : Nat) (h9 : 9 ≤ m) : Base family m := by
  have next := mul_next_small family m
  have n1 := next 1 h9 (by decide)
  have n2 := next 2 h9 (by decide)
  have n3 := next 3 h9 (by decide)
  have n4 := next 4 h9 (by decide)
  have n5 := next 5 h9 (by decide)
  have n6 := next 6 h9 (by decide)
  have n7 := next 7 h9 (by decide)
  have n8 := next 8 h9 (by decide)
  have n9 := next 9 h9 (by decide)
  have n10 := next 10 h9 (by decide)
  have p11 := act_from_low family m 1 1 12 2 h9 (LowProducts.v1_2 (family 9)) (by decide) (by decide)
  have p12 := act_from_low family m 1 2 240 4 h9 (LowProducts.v1_4 (family 9)) (by decide) (by decide)
  have p31 := act_from_low family m 3 1 8 3 h9 (LowProducts.v3_2 (family 9)) (by decide) (by decide)
  have p51 := act_from_low family m 5 1 504 3 h9 (LowProducts.v5_2 (family 9)) (by decide) (by decide)
  have p61 := act_from_low family m 6 1 504 3 h9 (LowProducts.v6_2 (family 9)) (by decide) (by decide)
  have p71 := act_from_low family m 7 1 496 4 h9 (LowProducts.v7_2 (family 9)) (by decide) (by decide)
  have p82 := act_from_low family m 8 2 12 2 h9 (LowProducts.v8_4 (family 9)) (by decide) (by decide)
  have p91 := act_from_low family m 9 1 508 2 h9 (LowProducts.v9_2 (family 9)) (by decide) (by decide)
  have p101 := act_from_low family m 10 1 508 2 h9 (LowProducts.v10_2 (family 9)) (by decide) (by decide)
  have k0 := act_from_low family m 11 0 12 2 h9 (LowProducts.v11_1 (family 9)) (by decide) (by decide)
  have k1 := act_from_low family m 11 1 496 4 h9 (LowProducts.v11_2 (family 9)) (by decide) (by decide)
  have sig2 : signature m 2 = 1 := signature_from_nine m 2 1 h9 (by decide) (by decide)
  have sig4 : signature m 4 = 2 := signature_from_nine m 4 2 h9 (by decide) (by decide)
  have sig8 : signature m 8 = 3 := signature_from_nine m 8 3 h9 (by decide) (by decide)
  let mu := act family m 7 2
  have hmu : 9 ≤ mu := low_mu family m h9
  have p63 : act family m 6 3 = act family m 5 2 := by
    simpa only [p51, p11] using next_small family m 5 1 h9 (by decide)
  have hmu_cap : mu ≤ m := act_le family m 7 2
  have hmu52 : mu ≤ act family m 5 2 := by
    by_cases he : act family m 6 3 < m
    · have h77 := guarded_double family m 6 2 (low_square family m h9) p31 he
        (by rw [p61]; decide)
      rw [n6, p63] at h77
      change act family m 7 mu < act family m 5 2 at h77
      have he' := le_act family m 7 mu hmu_cap
      omega
    · omega
  have p62 : act family m 6 2 = act family m 7 3 := by
    symm
    simpa only [p61, p11] using next_small family m 6 1 h9 (by decide)
  have hmu62 : mu ≤ act family m 6 2 := by
    rw [p62]
    exact act_mono family m 7 (by decide : 2 ≤ 3)
  have p84 : act family m 8 4 = mu := by
    simpa only [p71, p11] using next_small family m 7 1 h9 (by decide)
  have p92 : act family m 9 2 = mu := by
    simpa only [p82, p12, p84] using next_small family m 8 2 h9 (by decide)
  have p102 : act family m 10 2 = mu := by
    simpa only [p91, p11, p92] using next_small family m 9 1 h9 (by decide)
  have k2 : act family m 11 2 = mu := by
    simpa only [p101, p11, p102] using next_small family m 10 1 h9 (by decide)
  have p124 : act family m 12 4 = mu := by
    simpa only [k1, p11, k2] using next_small family m 11 1 h9 (by decide)
  have p12mu : act family m 12 mu = act family m 11 4 := by
    simpa only [k2, p12] using next_small family m 11 2 h9 (by decide)
  have c10 : congruent m mu 10 ((family m).mul 8 2) := by
    have he := flatten_step family m (r := mu) (a := 8) (word := 9) (tail := 1) (c := 1)
      (by rw [n8]; rfl) (by rw [sig8]; have := act_mono family m 9 (show 2 ≤ 3 by decide); omega)
    simpa only [n9, n1] using he
  have c11 : congruent m mu 11 ((family m).mul 8 3) := by
    have he := flatten_step family m (c := 1) c10
      (by rw [sig8]; have := act_mono family m 10 (show 2 ≤ 3 by decide); omega)
    simpa only [n10, n2] using he
  have c6 : congruent m mu 6 ((family m).mul 4 2) := by
    have he := flatten_step family m (r := mu) (a := 4) (word := 5) (tail := 1) (c := 1)
      (by rw [n4]; rfl) (by simpa only [sig4] using hmu52)
    simpa only [n5, n1] using he
  have c7 : congruent m mu 7 ((family m).mul 4 3) := by
    have he := flatten_step family m (c := 1) c6 (by simpa only [sig4] using hmu62)
    simpa only [n6, n2] using he
  have c8 : congruent m mu 8 ((family m).mul 4 4) := by
    have he := flatten_step family m (c := 1) c7 (by rw [sig4])
    simpa only [n7, n3] using he
  have ueq : (family m).mul 4 4 = (family m).mul 3 2 := by
    have he := (family m).mul_distrib 3 1 1
    rw [n1, n3] at he
    exact he.symm
  rw [ueq] at c8
  let U := (family m).mul 3 2
  let V := (family m).mul U 3
  have cv : congruent m mu 11 V :=
    congruent_trans c11 (congruent_mul family m c8 (congruent_refl m mu 3))
  have sigU : signature m U = 3 := by dsimp [U]; rw [signature_mul, sig2, p31]
  have hvcut : mu ≤ act family m V (signature m U) := by
    rw [sigU]
    exact Nat.le_trans (congruent_action_ge family m cv (Nat.le_of_eq k2.symm))
      (act_mono family m V (by decide : 2 ≤ 3))
  have cc := congruent_lower (app_comp_congruent family m U 3) hvcut
  have e1 : (family m).comp U 3 = (family m).comp 3 2 := ((family m).comp_swap 3 2).symm
  have e2 : (family m).comp 3 2 = (family m).comp 2 1 := by
    simpa only [n2] using ((family m).comp_swap 2 1).symm
  have e3 : (family m).comp 2 1 = (family m).comp 1 1 := by
    simpa only [n1] using ((family m).comp_swap 1 1).symm
  rw [e1, e2, e3] at cc
  have ksquare : congruent m mu 11 ((family m).comp 1 1) := congruent_trans cv cc
  have a2 : act family m 12 2 = 4 := by
    simpa only [k0, k1, show act family m 1 0 = 1 from act_from_low family m 1 0 2 1 h9
      (LowProducts.v1_1 (family 9)) (by decide) (by decide)] using step family m 11 0 h9 (by decide)
  have b0 : act family m 13 0 = 1 := by
    have p10 := act_from_low family m 1 0 2 1 h9 (LowProducts.v1_1 (family 9)) (by decide) (by decide)
    have sa := signature_from_nine m 12 2 h9 (by decide) (by decide)
    have a0 := fixes_below_signature family m 12 0 (by omega)
    have a1 := fixes_below_signature family m 12 1 (by omega)
    simpa only [p10,a0,a1] using step family m 12 0 h9 (by decide)
  have b1 : act family m 13 1 = 4 := by
    have sa := signature_from_nine m 12 2 h9 (by decide) (by decide)
    have a1 := fixes_below_signature family m 12 1 (by omega)
    simpa only [p11,a1,a2] using step family m 12 1 h9 (by decide)
  have b4 : act family m 13 4 = mu := by
    simpa only [p12,a2,p124] using step family m 12 2 h9 (by decide)
  exact ⟨hmu,k0,k1,k2,a2,p124,p12mu,b0,b1,b4,c8,c10,ksquare⟩


variable (F : BinaryFamily) (m : Nat)
theorem strictLeft (P x y : Nat) (h : x < y) (hx : act F m P x < m) :
    act F m P x < act F m P y := by
  by_cases hy : act F m P y < m
  · exact act_strict_below_cap F m P x y h hy
  · omega

end Q5Bounds.Q5.Lower.Two.Small
