import Flexible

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

open private Q5Bounds.Q5.Lower.pay from Q5Bounds.Q5.Lower.Epsilon

theorem getSeed {n : Nat} (hm : PeriodAtLeast32 (F m)) (hn : n ≤ gridLimit) :
    ∃ u, GridSeed F m (n+4) u ∧ u (n+4) ≤ f 9 3 := by
  obtain ⟨x,g,hx,small⟩ := before_six hm
  have paid := Q5Bounds.Q5.Lower.pay g small
  obtain ⟨t,z,line,room,cap⟩ := g.lowLine (by decide : 2 < 515) (by decide)
  have liv := cap.trans ((g.mono (by decide) le_rfl).trans hx.le)
  obtain ⟨y,gg,hy⟩ := liftLowLine hm line liv
  have gap : x 509 + 4 ≤ x 515 := by
    have h₁ := g.strict (by decide : 509 < 510) (by decide)
    have h₂ := g.strict (by decide : 510 < 511) (by decide)
    have h₃ := g.strict (by decide : 511 < 512) (by decide)
    have h₄ := g.strict (by decide : 512 < 515) (by decide)
    omega
  have fit : n+4 ≤ t :=
    (Nat.add_le_add_right (hn.trans paid) 4).trans (gap.trans room.le)
  exact ⟨_,gg.trim fit,(gg.mono fit le_rfl).trans hy.le⟩


open private Q5Bounds.FiniteTable.LowProducts.correct from Q5Bounds.Q5.Lower.AtlasProducts

def reduced (F : BinaryFamily) (m : Nat) : Nat :=
  triple F m (act F m 14 (act F m 15 6))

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

def middle (F : BinaryFamily) (m : Nat) := triple F m (act F m 14 8)

theorem price (hm : PeriodAtLeast32 (F m)) (live : reduced F m < m) :
    f 9 3 < f 1 4 ∧ f 1 4 ≤ triple F m 3 ∧
    triple F m 3 < triple F m 4 ∧ triple F m 4 < middle F m ∧
    middle F m < reduced F m := by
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
  have p := next15 hm
  have fit : f 14 (f 15 6) < m :=
    ((le_act F m 7 _ (act_le ..)).trans
     ((le_act F m 7 _ (act_le ..)).trans (le_act F m 7 _ (act_le ..)))).trans_lt live
  have six : 8 < f 15 6 := p.2.2.1.symm.trans_lt (act_strict_below_cap F m 15 _ _ (by decide)
    ((le_act F m 14 _ (act_le ..)).trans_lt fit))
  have i : f 14 8 < f 14 (f 15 6) := act_strict_below_cap F m 14 _ _ six fit
  have a := triLT i live
  have b := triLT (show 4 < f 14 8 by
    have := le_act F m 14 8 (by have := l.large; omega)
    omega) (a.trans live)
  exact ⟨lo,(le_act F m 6 _ (act_le ..)).trans_eq mid.symm,triLT (by decide) (b.trans (a.trans live)),b,a⟩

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
