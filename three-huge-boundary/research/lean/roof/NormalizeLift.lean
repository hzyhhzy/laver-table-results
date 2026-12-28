import WideBand
import PurePivot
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

open Q5.Lower Q5.Lower.Two Q5.Lower.Two.Small Q5.Lower.Third
local infixl:65 " ⊚ " => (F m).comp
open Q5Bounds.Q5.Lower.Hierarchy
namespace WideReserve

variable {C G r D h : Nat}
local notation "Z" => (G ⊚ C)
local notation "Y" => (C ⋆ 1)
local notation "A" => (f 7 2)

local notation "B" => (f 9 3)

theorem lowLift (hm : 17 ≤ m) (paid : PeriodAtLeast32 (F m)) :
    ∃ U, σ U = 5 ∧ f U 5 = B ∧ f U B < K := by
  have d := higherData F m paid
  have w := upperWindowData F m paid
  have l := liftRows paid
  have q : f 12 4 = A := by
    simpa only [d.k1,l.j1,d.k2] using Two.Small.step F m 11 1 l.large (by decide)
  have r : f 12 A = f 11 4 := by
    simpa only [d.k2,l.j2] using Two.Small.step F m 11 2 l.large (by decide)
  have a123 : f 12 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a83 : f 8 3 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a82 : f 8 2 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a42 : f 4 2 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a43 : f 4 3 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a92 : f 9 2 = A := by simpa only [a82,l.j2,d.p84] using next_small F m 8 2 (by omega) (by decide)
  let L := 12 ⋆ 8
  have sl : σ L = 5 := by
    unfold L
    rw [signature_mul,signature_from_nine m 8 3 l.large (by decide) (by decide),a123]
  have l5 : f L 5 = A := (application_at F m 12 8 a123 a83).trans q
  have la : f L A = f 11 4 := (application_at F m 12 8 q d.p84).trans r
  let W := 9 ⋆ 4
  have sw : σ W = A := by
    unfold W
    rw [signature_mul,signature_from_nine m 4 2 l.large (by decide) (by decide),a92]
  have w5 := fixes_below_signature F m W 5 ((show 5 < 9 by decide).trans_le (d.mu_lower.trans_eq sw.symm))
  have wa : f W A = B := application_at F m 9 4 a92 a42
  have wb : f W B = f 9 4 := by simpa only [a43] using act_application F m 9 4 3
  refine ⟨W ⋆ L,by rw [signature_mul,sl,w5],(application_at F m W L w5 l5).trans wa,?_⟩
  rw [← wa,act_application,la]
  have le : f 11 4 ≤ B := (d.five_lt_six.trans (d.six_lt_seven.trans w.c_nu)).le
  exact (act_mono F m W le).trans_lt (wb.trans_lt d.eight_lt_upper)

theorem fromFour (hm : 17 ≤ m) (paid : PeriodAtLeast32 (F m)) {t : Nat} (small : t ≤ 4) :
    ∃ T, σ T = t ∧ 8 ≤ f T t ∧ f T 8 < K := by
  by_cases e : t ≤ 2
  · exact firstBand hm paid e
  have d := higherData F m paid
  have le8 := (by decide : 8 ≤ 9).trans d.mu_lower
  rcases (show t = 3 ∨ t = 4 by omega) with rfl|rfl
  · obtain ⟨sig,_,y⟩ := Reserve.shiftWindow hm paid
    have a70 : f 7 0 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    have a80 : f 8 0 = 0 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    have a82 : f 8 2 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    have a30 : f 3 0 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    have lo : f (8 ⋆ 3) 0 = 2 := (application_at F m 8 3 a80 a30).trans a82
    have le : 8 ≤ theta F m 7 := le8.trans (d.mu_lt_five.trans (d.five_lt_six.trans d.six_lt_seven)).le
    exact ⟨_,sig,le8.trans_eq (application_at F m 7 _ a70 lo).symm,
      (act_mono F m _ le).trans_lt y⟩
  · have a : f 240 4 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    have b : f 240 8 = 16 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    have lt : A < K := d.mu_lt_five.trans (d.five_lt_six.trans (d.six_lt_seven.trans
      (d.seven_lt_eight.trans d.eight_lt_upper)))
    exact ⟨240,signature_from_nine m 240 4 (by omega) (by decide) (by decide),a.ge,
      b.trans_lt (((by decide : 16 < 17).trans_le (ge17 hm)).trans lt)⟩

end WideReserve
end Q5Bounds.FiniteTable.JWindow
