import HingeRows
import Flexible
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


theorem fiveHead (hm : 17 ≤ m) :
    f C 3 = 5 ∧ f C 4 = K ∧ f C K = j 8 := by
  have l1 : congruent m 17 S 8 := by
    unfold congruent
    rw [Nat.min_eq_left hm,(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
    exact (A17.correct (F 17) A17.verified 3 (by decide) (by decide) 2).trans (by decide +kernel)
  have l2 : congruent m 17 (8 ⋆ 3) 11 := by
    unfold congruent
    rw [Nat.min_eq_left hm,(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
    exact (A17.correct (F 17) A17.verified 8 (by decide) (by decide) 3).trans (by decide +kernel)
  have l3 : congruent m 17 (11 ⋆ 1) 12 := by
    rw [mul_next_small F m 11 (by omega) (by decide)]
    exact congruent_refl .. 
  have l4 := congruent_trans (congruent_mul F m l1 (congruent_refl m 17 3)) l2
  have l5 := congruent_trans (congruent_mul F m l4 (congruent_refl m 17 1)) l3
  have a123 : f 12 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a11 : f 1 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a12 : f 1 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨_,h1,h2,h4⟩ := stepFour (F:=F) hm
  refine ⟨(congruent_read F m (congruent_symm l5) (a123.trans_lt (by decide))).symm.trans a123,?_,?_⟩
  · simpa only [h1,a11,h2] using act_application F m P 1 1
  · simpa only [h2,a12,h4] using act_application F m P 1 2

theorem fiveMoves (hm : PeriodAtLeast32 (F m)) (h17 : 17 ≤ m) :
    signature m G = 5 ∧ f G 5 = D ∧ f M 0 = D ∧ f G D = f M 1 ∧ f M 2 = f C (f 7 A) := by
  have data := higherData F m hm
  have hm : 17 ≤ m := h17
  have a83 : f 8 3 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a12 : f 1 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a110 : f 11 0 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a111 : f 11 1 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have s8 : signature m 8 = 3 := signature_from_nine m 8 3 (by omega) (by decide) (by decide)
  have sx : signature m X = 4 := by rw [signature_mul,s8,a83]
  have x3 := fixes_below_signature F m X 3 (by omega)
  have x4 : f X 4 = A := by
    simpa only [a83,data.p84] using act_application F m 8 8 3
  have xA : f X A = f 7 4 := by
    have e : f 8 A = f 7 4 := by simpa only [a12] using Two.Small.step F m 7 2 (by omega) (by decide)
    simpa only [data.p84,e] using act_application F m 8 8 4
  have c3 := (fiveHead (F:=F) hm).1
  have k3 : f (C ⊚ X) 3 = 5 := by rw [act_composition,x3,c3]
  have k4 : f (C ⊚ X) 4 = D := by rw [act_composition,x4]
  refine ⟨by rw [signature_mul,s8,k3],?_,?_,?_,?_⟩
  · simpa only [k3,a83,k4] using act_application F m (C ⊚ X) 8 3
  · rw [act_composition,a110,act_composition]
  · have z := act_application F m (C ⊚ X) 8 4
    rw [k4,data.p84,act_composition,xA] at z
    rw [z,act_composition,a111,act_composition]
  · rw [act_composition,data.k2,act_composition]

#print axioms fiveMoves

end Q5Bounds.FiniteTable.JWindow
