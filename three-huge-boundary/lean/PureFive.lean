import FiveBridge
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
local notation "R" => (B ⋆ 9)


/-- P agrees after left-application with the double action below P(3). -/
theorem doubleNear (hm : 17 ≤ m) (b : Nat) :
    congruent m (f P 3) (P ⋆ b) (1 ⋆ (1 ⋆ b)) := by
  have d := nearHinge (F:=F) hm b
  have a := mul_next_small F m 1 (by omega) (by decide)
  have t := mul_next_small F m 2 (by omega) (by decide)
  rw [←(F m).mul_distrib 3 2 b] at d
  have e := (F m).mul_distrib 2 1 b
  rw [t] at e
  have v := (F m).mul_distrib 1 1 b
  rw [a] at v
  rw [←e,←v] at d
  exact d

theorem hingeHighPure (hm : 17 ≤ m) (live : j 8 < m) :
    j 7 < f P 3 := by
  have a13 : j 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a22 : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a153 : f 15 3 = 7 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a11 : 1 ⋆ 1 = 2 := mul_next_small F m 1 (by omega) (by decide)
  obtain ⟨_,q2,q4,_⟩ := crossRows (F:=F) hm
  let Q := P ⋆ 3
  have b : f P 3 < j 8 := (act_strict_below_cap F m P 3 4 (by decide)
    ((stepFour hm).2.2.2.trans_lt live)).trans_eq (stepFour hm).2.2.2
  have q : f (Q ⋆ 2) K = f P 3 := by
    simpa only [Q,q2,q4,a22] using act_application F m Q 2 2
  have k : 8 < K := a13.symm.trans_lt (act_strict_below_cap F m 1 3 4 (by decide)
    ((act_mono F m 1 (by decide : 4 ≤ 8)).trans_lt live))
  have lo := (act_strict_below_cap F m (Q ⋆ 2) 8 K k
    (q.trans_lt (b.trans live))).trans_eq q
  have d := congruent_mul F m (doubleNear (F:=F) hm 3) (congruent_refl m _ 2)
  have c := congruent_transport F m (low14 (F:=F) hm).1 1
  have w := congruent_mul F m (congruent_lower c
    (b.le.trans (act_mono F m 1 (by decide : 8 ≤ 16)))) (congruent_refl m _ 2)
  have z := congruent_read F m (congruent_trans d w) lo
  have e : (1 ⋆ 14) ⋆ 2 = 1 ⋆ 15 := by
    have u : 14 ⋆ 1 = 15 := by
      rw [(F m).mul_one,Nat.mod_eq_of_lt (show 14+1 < 2^m from
        lt_of_lt_of_le (by decide : 15 < 2^17) (Nat.pow_le_pow_right (by decide) hm))]
    have eq := (F m).mul_distrib 1 14 1
    rw [u,a11] at eq
    exact eq.symm
  rw [e,← a13,act_application,a153,a13] at z
  exact z.symm.trans_lt lo

theorem hitFivePure (hm : 17 ≤ m) (live : j 8 < m) :
    j 5 ≤ D := by
  have a13 : j 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a23 : f 2 3 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have c := doubleNear (F:=F) hm 1
  rw [mul_next_small F m 1 (by omega) (by decide)] at c
  have e : f (1 ⋆ 2) 8 = j 6 := by rw [←a13,act_application,a23]
  have q := (act_mono F m 1 (show 6 ≤ 7 by decide)).trans_lt (hingeHighPure hm live)
  have a := congruent_read F m (congruent_symm c) (e.trans_lt q)
  exact ((act_mono F m 1 (show 5 ≤ 6 by decide)).trans_eq (e.symm.trans a)).trans
    (act_mono F m C ((by decide : 8 ≤ 17).trans (ge17 hm)))

open Q5.Lower.Third

theorem reserveFivePure (paid : PeriodAtLeast32 (F m)) (hm : 17 ≤ m) :
    f 7 (A+1) < K := by
  have a61 : f 6 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a11 : f 1 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a12 : f 1 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a73 : f 7 3 = f 6 2 := by simpa only [a61,a11] using next_small F m 6 1 (by omega) (by decide)
  have b := (paylow (F:=F) hm (threshold_unsaturated F m paid)).1
  have c : A < f 6 2 := (act_strict_below_cap F m 7 2 3 (by decide) (a73.trans_lt
    ((act_mono F m 6 (by decide : 2 ≤ 4)).trans_lt (b.trans (threshold_unsaturated F m paid))))).trans_eq a73
  have k : f 7 (f 6 2) = f 6 4 := by
    simpa only [a12] using next_small F m 6 2 (by omega) (by decide)
  exact (act_mono F m 7 c).trans_lt (k.trans_lt b)

#print axioms hingeHighPure
#print axioms hitFivePure
#print axioms reserveFivePure
end Q5Bounds.FiniteTable.JWindow
