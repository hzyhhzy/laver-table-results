import Hinge
import InnerStep
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local notation "S" => ((3 : Nat) ⋆ 2)
local notation "P" => (S ⋆ 3)
local notation "W" => (P ⋆ 2)
local notation "K" => j 4
local notation "Q" => (P ⋆ 3)
local notation "T" => ((1:Nat) ⋆ 2)
local notation "Y" => (Q ⋆ 1)
local notation "D" => ((1:Nat) ⋆ 14)

open private small23 from InnerStep

theorem nearHinge (hm : 17 ≤ m) (b : Nat) :
    congruent m (f P 3) (P ⋆ b) (S ⋆ (3 ⋆ b)) := by
  have s := app_critical F m S b
  rw [(pivotFour (F:=F) hm).1] at s
  rw [(F m).mul_distrib S 3 b]
  exact congruent_transport F m (congruent_symm s) P

theorem hingeCong (hm : 17 ≤ m) :
    congruent m (f P 3) W (1 ⋆ T) ∧ congruent m (f P 3) Q (3 ⋆ (2 ⋆ 3)) := by
  have e : T = 2 ⋆ 2 := by
    have b : 1 ⋆ 1 = 2 := mul_next_small F m 1 (by omega) (by decide)
    have d := (F m).mul_distrib 1 1 1
    rwa [b] at d
  constructor
  · have d := nearHinge (F:=F) hm 2
    rw [← (F m).mul_distrib 3 2 2, ← e, ←(shared hm).2] at d
    exact d
  · have d := nearHinge (F:=F) hm 3
    rw [← (F m).mul_distrib 3 2 3] at d
    exact d

theorem hingeT3 (hm : 17 ≤ m) : f T 3 = 5 := by
  have eq : congruent m 17 T 12 := by
    unfold congruent
    rw [Nat.min_eq_left hm,(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
    exact (A17.correct (F 17) A17.verified 1 (by decide) (by decide) 2).trans (by decide +kernel)
  have a123 : f 12 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  exact (congruent_read F m (congruent_symm eq) (a123.trans_lt (by decide))).symm.trans a123

theorem hingeRows (hm : 17 ≤ m) (gap : j 5 < f P 3) :
    f W 5 = f 3 5 ∧ f W 6 = f 2 5 ∧ f W 8 = j 5 ∧ f Q 3 = f 3 5 := by
  have a13 : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a23 : f 2 3 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a31 : f 3 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a33 : f 3 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have live := gap.trans_le (act_le ..)
  have t3 := hingeT3 (F:=F) hm
  have t := act_application F m 1 T 3
  have b := act_application F m 2 T 3
  have r := act_application F m 3 T 3
  rw [a13,t3] at t
  rw [a23,t3,←(shared hm).1] at b
  rw [a33,t3,←(shared hm).2] at r
  have s := act_application F m 3 (2 ⋆ 3) 1
  rw [a31,small23 hm] at s
  have c := (hingeCong (F:=F) hm)
  have l : f 3 5 < f P 3 := by
    rw [← r]
    exact ((act_mono F m (1 ⋆ T) (by decide : 5 ≤ 8)).trans_eq t).trans_lt gap
  have u : f 2 5 < f P 3 := by
    rw [← b]
    exact ((act_mono F m (1 ⋆ T) (by decide : 6 ≤ 8)).trans_eq t).trans_lt gap
  exact ⟨(congruent_read F m (congruent_symm c.1) (r.trans_lt l)).symm.trans r,
    (congruent_read F m (congruent_symm c.1) (b.trans_lt u)).symm.trans b,
    (congruent_read F m (congruent_symm c.1) (t.trans_lt gap)).symm.trans t,
    (congruent_read F m (congruent_symm c.2) (s.trans_lt l)).symm.trans s⟩

theorem crossRows (hm : 17 ≤ m) :
    signature m Q = 2 ∧ f Q 2 = K ∧ f Q 4 = f P 3 ∧
    f Q K = j 8 ∧ f Q (f P 3) = f P 5 ∧
    f Y 0 = 1 ∧ f Y 1 = K ∧ f Y K = f P 3 ∧ f Y (f P 3) = j 8 := by
  have a30 : f 3 0 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a31 : f 3 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a32 : f 3 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a33 : f 3 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a10 : f 1 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a11 : f 1 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a12 : f 1 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨p0,p1,p2,p4⟩ := stepFour (F:=F) hm
  have sq : signature m Q = 2 := by
    rw [signature_mul,signature_from_nine m 3 0 (by omega) (by decide) (by decide), p0]
  have q0 : f Q 0 = 0 := fixes_below_signature F m Q 0 (by omega)
  have q1 : f Q 1 = 1 := fixes_below_signature F m Q 1 (by omega)
  have q2 : f Q 2 = K := by simpa only [p0,p2,a30] using act_application F m P 3 0
  have q4 : f Q 4 = f P 3 := by simpa only [p1,a31] using act_application F m P 3 1
  have qk : f Q K = j 8 := by simpa only [p2,a32,p4] using act_application F m P 3 2
  refine ⟨sq,q2,q4,qk,?_,?_,?_,?_,?_⟩
  · simpa only [a33] using act_application F m P 3 3
  · simpa only [a10,q0,q1] using act_application F m Q 1 0
  · simpa only [a11,q1,q2] using act_application F m Q 1 1
  · simpa only [a12,q2,q4] using act_application F m Q 1 2
  · simpa only [q4,qk] using act_application F m Q 1 4

#print axioms hingeRows
#print axioms crossRows

end Q5Bounds.FiniteTable.JWindow
