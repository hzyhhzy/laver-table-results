import NProject

set_option autoImplicit false
set_option maxHeartbeats 5300000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two Two.Small Q5Bounds.FiniteTable.LowProducts
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

/-- Use 12*12 to interpolate a row landing strictly before the third input
    of 7.  The only extra order comparison is the displayed local gap. -/
theorem warp7 (hm : PeriodAtLeast32 (F m)) (gap : f 11 4 < f 7 3) :
    ∃ V, f V 0 = f 7 0 ∧ f V 1 = f 7 2 ∧ f V 2 < f 7 3 := by
  have l := liftRows hm
  have d := higherData F m hm
  have a := act_from_low F m 7 0 8 3 l.large (v7_1 (F 9)) (by decide) (by decide)
  have b := act_from_low F m 7 1 496 4 l.large (v7_2 (F 9)) (by decide) (by decide)
  have p : f 12 2 = 4 := by
    simpa only [d.k0,l.j0,d.k1] using Two.Small.step F m 11 0 l.large (by decide)
  have q : f 12 4 = f 7 2 := by
    simpa only [d.k1,l.j1,d.k2] using Two.Small.step F m 11 1 l.large (by decide)
  have r : f 12 (f 7 2) = f 11 4 := by
    simpa only [d.k2,l.j2] using Two.Small.step F m 11 2 l.large (by decide)
  let D := 12 ⋆ 12
  have sig : σ D = 4 := by
    unfold D
    rw [signature_mul,signature_from_nine m 12 2 l.large (by decide) (by decide),p]
  have low (x : Nat) (h : x < 4) : f D x = x :=
    fixes_below_signature F m D x (by omega)
  have d4 : f D 4 = f 7 2 := (application_at F m 12 12 p p).trans q
  have dd : f D (f 7 2) = f 11 4 := (application_at F m 12 12 q q).trans r
  refine ⟨D ⋆ 7,?_,?_,?_⟩
  · exact (application_at F m D 7 (low 0 (by decide)) rfl).trans (low _ (by omega))
  · exact (application_at F m D 7 (low 1 (by decide)) b).trans d4
  · exact ((application_at F m D 7 (low 2 (by decide)) rfl).trans dd).trans_lt gap

/-- A smaller finite test. This value is strictly below the old pivot
    whenever the pivot is live. -/
def reduced (F : BinaryFamily) (m : Nat) : Nat :=
  triple F m (act F m 14 (act F m 15 6))

open private Q5Bounds.FiniteTable.LowProducts.correct from Q5Bounds.Q5.Lower.AtlasProducts

theorem next15 (hm : PeriodAtLeast32 (F m)) :
    f 15 0 = 4 ∧ f 15 2 = 6 ∧ f 15 4 = 8 ∧ f 15 8 = f 13 2 := by
  have l := liftRows hm
  have a := act_from_low F m 14 2 256 8 l.large
    (by exact Q5Bounds.FiniteTable.LowProducts.correct (F 9) 14 (by decide) 4)
    (by decide) (by decide)
  have b := act_from_low F m 15 4 256 8 l.large
    (by exact Q5Bounds.FiniteTable.LowProducts.correct (F 9) 15 (by decide) 16)
    (by decide) (by decide)
  have c := Two.Small.step F m 14 2 l.large (by decide)
  rw [a,l.j2,(concrete hm).t4] at c
  exact ⟨act_from_low F m 15 0 16 4 l.large (v15_1 (F 9)) (by decide) (by decide),
    act_from_low F m 15 2 64 6 l.large (v15_4 (F 9)) (by decide) (by decide),b,c⟩

theorem triLT {x y : Nat} (lt : x < y) (cap : triple F m y < m) :
    triple F m x < triple F m y := by
  unfold triple at *
  have a := (le_act F m 7 _ (act_le F m 7 _)).trans_lt cap
  have b := (le_act F m 7 _ (act_le F m 7 _)).trans_lt a
  exact act_strict_below_cap F m 7 _ _ (act_strict_below_cap F m 7 _ _
    (act_strict_below_cap F m 7 _ _ lt b) a) cap

theorem triLE {x y : Nat} (F : BinaryFamily) (m : Nat) (le : x ≤ y) :
    triple F m x ≤ triple F m y :=
  act_mono F m 7 (act_mono F m 7 (act_mono F m 7 le))

theorem smallPay (hm : PeriodAtLeast32 (F m)) (pv : pivot F m < m) :
    reduced F m < pivot F m := by
  have l := concrete hm
  obtain ⟨_,_,_,high⟩ := next15 hm
  have fin := l.μν.trans l.mν
  have a := act_strict_below_cap F m 15 6 8 (by decide)
    (high.trans_lt ((show f 13 2 < f 7 2 by have := l.μ17;omega).trans fin))
  have b := act_strict_below_cap F m 14 _ _ (a.trans_eq high) (l.t16.trans_lt fin)
  exact triLT (b.trans_eq l.t16) pv

#print axioms warp7
#print axioms smallPay

end Q5Bounds.Q5.Lower.Third
