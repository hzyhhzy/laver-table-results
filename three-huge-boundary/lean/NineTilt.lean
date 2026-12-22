import PureFive
import NinePay
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

open Q5.Lower Q5.Lower.Two Q5.Lower.Two.Small Q5.Lower.Third
local infixl:65 " ⊚ " => (F m).comp
local notation "S" => ((3:Nat) ⋆ 2)
local notation "P" => (S ⋆ 3)
local notation "C" => (P ⋆ 1)
local notation "K" => (j 4)
local notation "A" => (f 7 2)
local notation "X" => (8 ⋆ 8)
local notation "D" => (f C A)
local notation "B" => ((C ⊚ 7) ⋆ (2^A-1))
local notation "M" => ((C ⊚ 7) ⊚ 11)
local notation "G" => ((C ⊚ X) ⋆ 8)
local notation "Y" => (7 ⋆ (8 ⋆ 3))
local notation "Z" => (Y ⋆ 9)
local notation "R" => (B ⋆ Z)

/-- A finite interpolation. Transport 3 ≡ 1 ∘ 1 at height 3,
    then apply both representatives to 4. -/
theorem shortEighth (hm : 17 ≤ m) (paid : PeriodAtLeast32 (F m)) :
    f 8 5 < f 7 3 := by
  have a30 : f 3 0 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a31 : f 3 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a43 : f 4 3 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a61 : f 6 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a70 : f 7 0 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a71 : f 7 1 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a83 : f 8 3 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a11 : f 1 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have d := higherData F m paid
  have am := ge17 (F:=F) hm
  have a73 : f 7 3 = f 6 2 := by simpa only [a61,a11] using next_small F m 6 1 (by omega) (by decide)
  have live : f 7 3 < m := a73.trans_lt ((act_mono F m 6 (by decide : 2 ≤ 4)).trans_lt
    ((paylow (F:=F) hm d.upper_below).1.trans d.upper_below))
  let Q := 7 ⋆ 3
  have q3 : f Q 3 = A := by
    simpa only [Q,a30,a70] using act_application F m 7 3 0
  have q4 : f Q 4 = f 7 3 := by
    simpa only [Q,a31,a71] using act_application F m 7 3 1
  have qa : f (Q ⋆ 4) A = f 7 3 := by
    simpa only [q3,q4,a43] using act_application F m Q 4 3
  have low := (act_strict_below_cap F m (Q ⋆ 4) 4 A (by omega) (qa.trans_lt live)).trans_eq qa
  have a : congruent m (f 7 3) Q (8 ⊚ 8) := by
    have u := congruent_transport F m (low_square F m (by omega)) 7
    rw [(F m).mul_comp,mul_next_small F m 7 (by omega) (by decide)] at u
    exact u
  have b := congruent_read F m (congruent_mul F m a (congruent_refl m _ 4)) low
  have l : congruent m 17 (8 ⋆ 4) 12 := by
    unfold congruent
    rw [Nat.min_eq_left hm,(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
    exact (A17.correct (F 17) A17.verified 8 (by decide) (by decide) 4).trans (by decide +kernel)
  have u : f 12 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have v := (congruent_read F m (congruent_symm l) (u.trans_lt (by decide))).symm.trans u
  have w : f ((8 ⊚ 8) ⋆ 4) 4 = f 8 5 := by
    rw [(F m).comp_mul]
    simpa only [a83,v] using act_application F m 8 (8 ⋆ 4) 3
  exact (b.trans w).symm.trans_lt low

/-- An auxiliary row sends 3 high enough to cover 5, and sends 9(3) below K. -/
theorem tiltNine (hm : 17 ≤ m) (paid : PeriodAtLeast32 (F m)) :
    f Z 0 = 1 ∧ f Z 1 = 2 ∧ 5 < f Z 2 ∧ f Z 5 < K := by
  have a30 : f 3 0 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a33 : f 3 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a70 : f 7 0 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a80 : f 8 0 = 0 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a82 : f 8 2 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a83 : f 8 3 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a90 : f 9 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a91 : f 9 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a11 : f 1 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a12 : f 1 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a13 : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a61 : f 6 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have d := higherData F m paid
  have a92 : f 9 2 = A := by simpa only [a82,a12,d.p84] using next_small F m 8 2 (by omega) (by decide)
  have a94 : f 9 4 = f 8 8 := by simpa only [a83,a13] using next_small F m 8 3 (by omega) (by decide)
  have a8m : f 8 A = f 7 4 := by simpa only [a12] using next_small F m 7 2 (by omega) (by decide)
  have a73 : f 7 3 = f 6 2 := by simpa only [a61,a11] using next_small F m 6 1 (by omega) (by decide)
  have a76 : f 7 (f 6 2) = f 6 4 := by simpa only [a12] using next_small F m 6 2 (by omega) (by decide)
  have e0 : f (8 ⋆ 3) 0 = 2 := by simpa only [a80,a30,a82] using act_application F m 8 3 0
  have e4 : f (8 ⋆ 3) 4 = f 8 5 := by simpa only [a83,a33] using act_application F m 8 3 3
  have h3 : f Y 3 = A := by simpa only [a70,e0] using act_application F m 7 (8 ⋆ 3) 0
  have h7 : f Y (f 7 4) = f 7 (f 8 5) := by rw [act_application,e4]
  have al := d.mu_lower
  have lo := (act_mono F m 9 (show 3 ≤ 4 by decide)).trans (a94.trans_le
    ((act_mono F m 8 (by omega : 8 ≤ A)).trans_eq a8m))
  have high := ((act_mono F m Y lo).trans_eq h7).trans
    ((act_mono F m 7 (shortEighth hm paid).le).trans_eq ((congrArg (f 7) a73).trans a76))
  have sy : signature m Y = 3 := by
    rw [signature_mul,signature_mul,signature_from_nine m 3 0 (by omega) (by decide) (by decide),a80,a70]
  have fix (i : Nat) (h : i < 3) : f Y i = i := fixes_below_signature F m Y i (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · exact (application_at F m Y 9 (fix 0 (by decide)) a90).trans (fix 1 (by decide))
  · exact (application_at F m Y 9 (fix 1 (by decide)) a91).trans (fix 2 (by decide))
  · rw [application_at F m Y 9 (fix 2 (by decide)) a92]
    exact (by omega : 5 < A).trans_le (le_act F m Y A (act_le ..))
  · have u : f Z A = f Y (f 9 3) := by simpa only [h3] using act_application F m Y 9 3
    exact ((act_mono F m Z (by omega : 5 ≤ A)).trans_eq u).trans_lt
      (high.trans_lt (paylow (F:=F) hm d.upper_below).1)

#print axioms shortEighth
#print axioms tiltNine
end Q5Bounds.FiniteTable.JWindow
