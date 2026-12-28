import SlopeFive
import SlopeResult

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

theorem belowFive (hm : PeriodAtLeast32 (F m)) (live : triple F m 5 < m)
    (gap : f 8 (f 9 4) < f 7 5) : slope F m < triple F m 5 := by
  have l := liftRows hm
  have h := l.large
  have d := higherData F m hm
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
  unfold triple at live
  have paid1 := (le_act F m 7 _ (act_le F m 7 _)).trans_lt live
  have a := (act_mono F m 8 upper.le).trans_lt gap
  unfold slope slopeRow triple
  rw [act_composition,act_composition]
  exact act_strict_below_cap F m 7 _ _ (act_strict_below_cap F m 7 _ _ a paid1) live

end Q5Bounds.Q5.Lower.Third

namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower FiniteTable Q5Bounds.Membership Q5.Lower.Third Q5.Lower.Two Q5.Lower.Two.Small
universe u

theorem closeSetting (h : ThreeHuge.H4.{u}) :
    ∃ m, PeriodAtLeast32 (tables m) ∧
    act tables m 1 15 < triple tables m 3 ∧
    act tables m 8 (act tables m 9 4) < act tables m 7 5 ∧
    pivot tables m < Q5.Lower.Third.cut tables m ∧
    Q5.Lower.Third.cut tables m < act tables m 1 16 ∧ act tables m 1 16 < m := by
  apply h.suffices
  intro O i j k l a r
  let g : ThreeHuge.Tree.State O := ⟨a,r.valid⟩
  obtain ⟨m,e⟩ := (ThreeHuge.Tree.algebra O).orderAt g
  let c : ThreeHuge.Tree.Chart O := ⟨g,m,e,r⟩
  exact ⟨m,c.pays,c.lowerBeforePivot,c.slopeAtFive,c.locate.2⟩

theorem slopeInterval (h : ThreeHuge.H4.{u}) :
    ∃ a b c d e f g m,
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      FirstAt 1 (2^16) c ∧ IsLeast {i | slopeWord i ≠ 0} d ∧
      e = triple tables m 4 + 1 ∧ f = triple tables m 5 + 1 ∧
      FirstAt 1 (2^17) g ∧ c < e ∧ e < d ∧ d < f ∧ f < g ∧
      a < d ∧ b < d := by
  obtain ⟨m,hm,lo,g,p,t,v⟩ := closeSetting h
  have aux : 5 < act tables m 7 2 := by have := (liftRows hm).lower; omega
  have high := p.trans t
  have prev := triLT aux (high.trans v)
  have room := prev.trans (high.trans v)
  have top := belowFive hm room g
  have sm := top.trans room
  obtain ⟨_,_,l,i,j,k⟩ := slopePrices hm sm
  have under := i.trans (j.trans k)
  have bot := lo.trans l
  have test := slopeFirst sm
  obtain ⟨a,b,u,w,sa,sb⟩ := shortBelowSlope (show slopeWord (slope tables m + 1) ≠ 0 from test.1)
  exact ⟨a,b,_,_,_,_,_,m,u,w,cross_action (bot.trans (under.trans sm)),test,rfl,rfl,
    cross_action v,Nat.succ_lt_succ bot,Nat.succ_lt_succ under,Nat.succ_lt_succ top,
    Nat.succ_lt_succ (prev.trans high),sa,sb⟩

#print axioms slopeInterval
end Q5Bounds.ThirdBarrier
