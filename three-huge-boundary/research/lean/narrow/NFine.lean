import NWarpPay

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
theorem warpExact (hm : PeriodAtLeast32 (F m)) :
    ∃ V, f V 0 = f 7 0 ∧ f V 1 = f 7 2 ∧ f V 2 = f 11 4 := by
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
  · exact (application_at F m D 7 (low 2 (by decide)) rfl).trans dd


def fineRow (F : BinaryFamily) (m : Nat) : Nat :=
  (F m).comp 7 ((F m).comp 7 ((F m).comp ((F m).mul 7 14) 8))

def fine (F : BinaryFamily) (m : Nat) := act F m (fineRow F m) (act F m 11 6)

theorem threePrice (hm : PeriodAtLeast32 (F m)) :
    f 9 3 < f 1 4 ∧ f 1 4 ≤ triple F m 3 := by
  have l := liftRows hm
  have h := concrete hm
  have d := higherData F m hm
  have u := upperWindowData F m hm
  have lo : f 9 3 < f 1 4 := u.nu_eight.trans d.eight_lt_upper
  have c : f 6 1 = 3 := act_from_low F m 6 1 504 3 l.large (v6_2 (F 9)) (by decide) (by decide)
  have y (x : Nat) : f 7 (f 6 x) = f 6 (f 1 x) := Two.Small.step F m 6 x l.large (by decide)
  have mid : triple F m 3 = f 6 (f 1 4) := by
    unfold triple
    rw [←l.j2,←l.j1,←y,←y,←y,c]
  exact ⟨lo,(le_act F m 6 _ (act_le ..)).trans_eq mid.symm⟩

theorem along7 (hm : PeriodAtLeast32 (F m)) (x : Nat) :
    f (fineRow F m) (f 7 x) = triple F m (f 14 (f 1 x)) := by
  have h : f 8 (f 7 x) = f 7 (f 1 x) := Two.Small.step F m 7 x (liftRows hm).large (by decide)
  unfold fineRow triple
  simp only [act_composition,h,act_application]

theorem fineLow (hm : PeriodAtLeast32 (F m)) :
    f (fineRow F m) 3 = triple F m 4 ∧
    f (fineRow F m) (f 7 2) = triple F m (f 14 4) := by
  have h := concrete hm
  have l := liftRows hm
  have y := act_from_low F m 7 0 8 3 l.large (v7_1 (F 9)) (by decide) (by decide)
  have a := along7 hm 0
  have b := along7 hm 2
  rw [y,l.j0,h.t1] at a
  rw [l.j2] at b
  exact ⟨a,b⟩

theorem finePrices (hm : PeriodAtLeast32 (F m)) (live : fine F m < m) :
    f 9 3 < f 1 4 ∧ f 1 4 ≤ triple F m 3 ∧ triple F m 3 < triple F m 4 ∧
    triple F m 4 < triple F m (f 14 4) ∧
    triple F m (f 14 4) < f (fineRow F m) (f 11 4) ∧
    f (fineRow F m) (f 11 4) < fine F m := by
  have d := higherData F m hm
  obtain ⟨a,b⟩ := threePrice hm
  obtain ⟨c,e⟩ := fineLow hm
  have t : f 11 6 < m := (le_act F m (fineRow F m) _ (act_le ..)).trans_lt live
  have x := act_strict_below_cap F m 11 4 6 (by decide) t
  have y := act_strict_below_cap F m (fineRow F m) _ _ x live
  have z := e.symm.trans_lt (act_strict_below_cap F m (fineRow F m) _ _
    d.mu_lt_five (y.trans live))
  have k : 3 < f 7 2 := by have := (liftRows hm).lower;omega
  have v := c.symm.trans_lt ((act_strict_below_cap F m (fineRow F m) _ _ k
    (e.trans_lt (z.trans (y.trans live)))).trans_eq e)
  exact ⟨a,b,triLT (by decide) (v.trans (z.trans (y.trans live))),v,z,y⟩

#print axioms finePrices

end Q5Bounds.Q5.Lower.Third
