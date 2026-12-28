import SlopePay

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

theorem belowSix (hm : PeriodAtLeast32 (F m)) (live : triple F m 6 < m)
    (gap : f 9 4 < f 7 3) : slope F m < triple F m 6 := by
  have l := liftRows hm
  have h := l.large
  have d := higherData F m hm
  have g3 := act_from_low F m 1 3 256 8 h (v1_8 (F 9)) (by decide) (by decide)
  have g2 := act_from_low F m 2 3 448 6 h (v2_8 (F 9)) (by decide) (by decide)
  have e := act_from_low F m 8 3 496 4 h (v8_8 (F 9)) (by decide) (by decide)
  have y : f 9 4 = f 8 8 := by
    simpa only [g3,e] using Two.Small.step F m 8 3 h (by decide)
  have law : 7 ⋆ 2 = 8 ⋆ 8 := by
    have a : 1 ⋆ 1 = 2 := mul_next_small F m 1 h (by decide)
    have b : 7 ⋆ 1 = 8 := mul_next_small F m 7 h (by decide)
    simpa only [a,b] using (F m).mul_distrib 7 1 1
  have upper : f 10 6 < f 9 4 := by
    have p : f 9 2 = f 7 2 := by
      have a := act_from_low F m 8 2 12 2 h (v8_4 (F 9)) (by decide) (by decide)
      have w := Two.Small.step F m 8 2 h (by decide)
      rwa [a,l.j2,d.p84] at w
    have a : f 10 (f 7 2) = f 9 4 := by
      simpa only [p,l.j2] using Two.Small.step F m 9 2 h (by decide)
    have room := d.eight_lt_upper.trans d.upper_below
    exact (act_strict_below_cap F m 10 _ _ (show 6 < f 7 2 by have := l.lower;omega)
      (a.trans_lt room)).trans_eq a
  have yy : f 8 (f 9 4) = f (7 ⋆ 2) (f 9 4) := by
    rw [law,y,act_application]
  have zz : f (7 ⋆ 2) (f 7 3) = f 7 6 := by rw [act_application,g2]
  unfold triple at live
  have paid1 := (le_act F m 7 _ (act_le F m 7 _)).trans_lt live
  have paid2 := (le_act F m 7 _ (act_le F m 7 _)).trans_lt paid1
  have a := ((act_mono F m 8 upper.le).trans_eq yy).trans_lt
    ((act_strict_below_cap F m (7 ⋆ 2) _ _ gap (zz.trans_lt paid2)).trans_eq zz)
  unfold slope slopeRow triple
  rw [act_composition,act_composition]
  exact act_strict_below_cap F m 7 _ _ (act_strict_below_cap F m 7 _ _ a paid1) live

end Q5Bounds.Q5.Lower.Third

namespace Q5Bounds.ThirdBarrier
open Q5.Lower FiniteTable Q5.Lower.Third Q5.Lower.Two Q5.Lower.Two.Small
universe u

theorem slopeChain (h : ThreeHuge.H4.{u}) :
    ∃ m, act tables m 1 15 < triple tables m 3 ∧
    triple tables m 3 < triple tables m 4 ∧
    triple tables m 4 < slope tables m ∧
    slope tables m < triple tables m 6 ∧
    triple tables m 6 < fine tables m ∧
    fine tables m < pivot tables m ∧ pivot tables m < Q5.Lower.Third.cut tables m ∧
    Q5.Lower.Third.cut tables m < act tables m 1 16 ∧ act tables m 1 16 < m := by
  obtain ⟨m,hm,a,g,p,t,v⟩ := fineSetting h
  have cutLive := t.trans v
  have pivLive := p.trans cutLive
  have c := smallPay hm pivLive
  have s := c.trans pivLive
  have b := (price hm s).2.2.2.2
  have six := rise6 hm (b.trans s)
  have low := (under6 hm (six.trans (b.trans s)) g).trans (six.trans (b.trans c))
  have live := low.trans pivLive
  obtain ⟨_,_,d,_,u,w⟩ := finePrices hm live
  have prev := u.trans w
  have lt6 : 6 < act tables m 14 4 := by
    have k := next15 hm
    have z := le_act tables m 15 8 (by have := (concrete hm).m17;omega)
    exact (show 6 < 8 by decide).trans_le
      ((z.trans_eq k.2.2.2).trans_eq (concrete hm).t4.symm)
  have l := (triLT lt6 (prev.trans live)).trans prev
  have bf := belowSix hm (l.trans live) g
  obtain ⟨_,_,_,i,j,k⟩ := slopePrices hm (bf.trans (l.trans live))
  exact ⟨m,a,d,i.trans (j.trans k),bf,l,low,p,t,v⟩

#print axioms slopeChain
end Q5Bounds.ThirdBarrier
