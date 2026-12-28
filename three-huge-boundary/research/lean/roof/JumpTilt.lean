import JumpWindow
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
open Q5Bounds.Q5.Lower.Hierarchy
namespace Reserve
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


theorem shiftWindow (hm : 17 ≤ m) (paid : PeriodAtLeast32 (F m)) :
    signature m Y = 3 ∧ theta F m 7 ≤ f Y (theta F m 6) ∧ f Y (theta F m 7) < K := by
  have a33 : f 3 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a70 : f 7 0 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a80 : f 8 0 = 0 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a83 : f 8 3 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a11 : f 1 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a12 : f 1 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a13 : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a61 : f 6 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have d := higherData F m paid
  have a94 : f 9 4 = f 8 8 := by simpa only [a83,a13] using next_small F m 8 3 (by omega) (by decide)
  have a8m : f 8 A = f 7 4 := by simpa only [a12] using next_small F m 7 2 (by omega) (by decide)
  have a73 : f 7 3 = f 6 2 := by simpa only [a61,a11] using next_small F m 6 1 (by omega) (by decide)
  have a76 : f 7 (f 6 2) = f 6 4 := by simpa only [a12] using next_small F m 6 2 (by omega) (by decide)
  have e4 : f (8 ⋆ 3) 4 = f 8 5 := by simpa only [a83,a33] using act_application F m 8 3 3
  have h7 : f Y (f 7 4) = f 7 (f 8 5) := by rw [act_application,e4]
  have al := d.mu_lower
  have lo := a94.trans_le ((act_mono F m 8 (by omega : 8 ≤ A)).trans_eq a8m)
  have high := ((act_mono F m Y lo).trans_eq h7).trans
    ((act_mono F m 7 (shortEighth hm paid).le).trans_eq ((congrArg (f 7) a73).trans a76))
  have sy : signature m Y = 3 := by
    rw [signature_mul,signature_mul,signature_from_nine m 3 0 (by omega) (by decide) (by decide),a80,a70]

  have a71 : f 7 1 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a81 : f 8 1 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a31 : f 3 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have e1 : f (8 ⋆ 3) 1 = 4 := by simpa only [a81,a31,a83] using act_application F m 8 3 1
  have y4 : f Y 4 = f 7 4 := application_at F m 7 (8 ⋆ 3) a71 e1
  have q : 4 ≤ f 10 4 := le_act F m 10 4 (by omega)
  exact ⟨sy, d.seven_lt_eight.le.trans ((lo.trans_eq y4.symm).trans (act_mono F m Y q)),
      (act_mono F m Y d.seven_lt_eight.le).trans_lt (high.trans_lt (paylow (F:=F) hm d.upper_below).1)⟩

theorem mix {a b : Nat} (asig : 3 ≤ signature m a) (bsig : 3 ≤ signature m b) :
    3 ≤ signature m (a ⊚ b) := by
  by_contra! h
  have t := signature_lt_act F m (a ⊚ b) (h.trans_le (asig.trans (signature_le m a)))
  rw [act_composition,fixes_below_signature F m b _ (h.trans_le bsig),
    fixes_below_signature F m a _ (h.trans_le asig)] at t
  exact t.false
#print axioms shiftWindow

end Reserve
end Q5Bounds.FiniteTable.JWindow
