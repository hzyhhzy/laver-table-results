import R7Relay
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

theorem pivotFour (hm : 17 ≤ m) :
    signature m S = 3 ∧ f S 3 = 4 ∧ f S 4 = K ∧ f S 5 = j 8 := by
  have a31 : f 3 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a32 : f 3 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a33 : f 3 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a21 : f 2 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a22 : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a23 : f 2 3 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a12 : f 1 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have six := (Q5.Lower.Third.sixThroughThree (F:=F) hm).1
  refine ⟨?_,?_,?_,?_⟩
  · rw [signature_mul,signature_from_nine m 2 1 (by omega) (by decide) (by decide),a31]
  · simpa only [a31,a21,a32] using act_application F m 3 2 1
  · simpa only [a32,a22,(commonK (F:=F) hm).1] using act_application F m 3 2 2
  · simpa only [a33,a23,six] using act_application F m 3 2 3

theorem stepFour (hm : 17 ≤ m) :
    f P 0 = 2 ∧ f P 1 = 4 ∧ f P 2 = K ∧ f P 4 = j 8 := by
  have a30 : f 3 0 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a31 : f 3 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a32 : f 3 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a33 : f 3 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨c,h,l,w⟩ := pivotFour (F:=F) hm
  have lo (k : Nat) (e : k < 3) : f S k = k :=
    fixes_below_signature F m S k (by rwa [c])
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [lo 0 (by decide),a30,lo 2 (by decide)] using act_application F m S 3 0
  · simpa only [lo 1 (by decide),a31,h] using act_application F m S 3 1
  · simpa only [lo 2 (by decide),a32,l] using act_application F m S 3 2
  · simpa only [h,a33,w] using act_application F m S 3 3

theorem hinge (hm : 17 ≤ m) :
    signature m W = 4 ∧ f W 4 = K ∧ f W K = j 8 := by
  have a21 : f 2 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a22 : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨_,u,v,w⟩ := stepFour (F:=F) hm
  refine ⟨?_,?_,?_⟩
  · rw [signature_mul,signature_from_nine m 2 1 (by omega) (by decide) (by decide),u]
  · simpa only [u,a21,v] using act_application F m P 2 1
  · simpa only [v,a22,w] using act_application F m P 2 2

#print axioms hinge

end Q5Bounds.FiniteTable.JWindow
