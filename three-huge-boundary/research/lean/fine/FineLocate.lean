import FinePay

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

def shiftSix (F : BinaryFamily) (m : Nat) := triple F m (act F m 14 6)

theorem rise6 (_hm : PeriodAtLeast32 (F m)) (live : middle F m < m) :
    shiftSix F m < middle F m := by
  unfold middle triple at live
  have b := (le_act F m 7 _ (act_le F m 7 _)).trans_lt live
  have c := (le_act F m 7 _ (act_le F m 7 _)).trans_lt b
  have d := (le_act F m 7 _ (act_le F m 14 _)).trans_lt c
  exact triLT (act_strict_below_cap F m 14 _ _ (by decide : 6 < 8) d) live

theorem under6 (hm : PeriodAtLeast32 (F m)) (live : shiftSix F m < m)
    (gap : f 9 4 < f 7 3) : fine F m < shiftSix F m := by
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
  have upper : f 11 6 < f 9 4 := by
    have l1 := act_mono F m 11 (show 6 ≤ f 7 2 by have := l.lower;omega)
    rw [d.k_mu] at l1
    exact l1.trans_lt (d.six_lt_seven.trans d.seven_lt_eight)
  have yy : f 8 (f 9 4) = f (7 ⋆ 2) (f 9 4) := by
    rw [law,y,act_application]
  have zz : f (7 ⋆ 2) (f 7 3) = f 7 6 := by rw [act_application,g2]
  have q : f (7 ⋆ 14) (f 7 6) = f 7 (f 14 6) := act_application ..
  unfold shiftSix triple at live
  have paid1 := (le_act F m 7 _ (act_le F m 7 _)).trans_lt live
  have paid2 := (le_act F m 7 _ (act_le F m 7 _)).trans_lt paid1
  have paid3 := (le_act F m (7 ⋆ 14) _ (act_le F m 7 _)).trans_lt (q.trans_lt paid2)
  have small := ((act_mono F m 8 upper.le).trans_eq yy).trans_lt
    ((act_strict_below_cap F m (7 ⋆ 2) _ _ gap (zz.trans_lt paid3)).trans_eq zz)
  have a := (act_strict_below_cap F m (7 ⋆ 14) _ _ small (q.trans_lt paid2)).trans_eq q
  unfold fine fineRow shiftSix triple
  simp only [act_composition]
  exact act_strict_below_cap F m 7 _ _ (act_strict_below_cap F m 7 _ _ a paid1) live

end Q5Bounds.Q5.Lower.Third

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

open Q5Bounds.FiniteTable
namespace Chart
variable (C : Chart O)
local notation "J" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m
local notation "δ" => C.pt
local notation "F" => C.row

set_option quotPrecheck false

local notation "j" => (F 1).act
local notation "B" => (F 2).act
local notation "R" => (F 3).act
local notation "U" => (F 4).act
local notation "V" => (F 5).act
local notation "P" => (F 6).act
local notation "Y" => (F 7).act
local notation "A" => δ C.mu
local notation "L" => δ C.K

open Q5Bounds.Q5.Lower


theorem lowerBeforePivot : J 1 15 < Third.triple Q5Bounds.tables C.m 3 := by
  have lt : j (δ 15) < Y (Y (Y (δ 3))) := by
    calc
      j (δ 15) < j (j C.w) := C.move 1 C.jw15 C.jjwLive
      _ ≤ V (j C.s) := C.jjw
      _ ≤ V (δ 8) := (C.good 5).mon (C.js4.trans (C.cmp (by decide) (by decide))).le
      _ = V (j (δ 3)) := congrArg V C.v1_3.symm
      _ = P (V (δ 3)) := (C.next 5 _).symm
      _ = P (j (j (j (δ 1)))) := by rw [C.v5_3,C.v1_1,C.v1_2,C.v1_4]
      _ = Y (Y (Y (P (δ 1)))) := by
        rw [C.next 6 (δ 1),C.next 6 (j (δ 1)),C.next 6 (j (j (δ 1)))]
      _ = Y (Y (Y (δ 3))) := by rw [C.v6_1]
  simp only [C.read] at lt
  exact C.LT (act_le ..) lt

theorem gapNine : J 9 4 < J 7 3 := by
  have h := C.bt 7 C.YsLive (C.before 7 C.u3 (C.v73K.trans C.ptK))
  have u := (C.cmp (by decide) (by decide) : δ 8 < δ 16).trans C.Ys16
  have a : (F 8).act (δ 8) ≤ Y C.u := ((bar_sup _ _).bound _ u).trans_eq h
  have b := C.next 8 (δ 3)
  rw [C.v8_3,C.v1_3] at b
  have lt := b.trans_lt (a.trans_lt (C.move 7 C.u3 (C.v73K.trans C.ptK)))
  simp only [C.read] at lt
  exact C.LT (act_le ..) lt

end Chart
end ThreeHuge.Tree

namespace Q5Bounds.ThirdBarrier
open Q5.Lower FiniteTable
universe u

theorem fineSetting (h : ThreeHuge.H4.{u}) :
    ∃ m, PeriodAtLeast32 (tables m) ∧
    act tables m 1 15 < Third.triple tables m 3 ∧
    act tables m 9 4 < act tables m 7 3 ∧
    Third.pivot tables m < Third.cut tables m ∧
    Third.cut tables m < act tables m 1 16 ∧ act tables m 1 16 < m := by
  apply h.suffices
  intro O i j k l a r
  let g : ThreeHuge.Tree.State O := ⟨a,r.valid⟩
  obtain ⟨m,e⟩ := (ThreeHuge.Tree.algebra O).orderAt g
  let c : ThreeHuge.Tree.Chart O := ⟨g,m,e,r⟩
  exact ⟨m,c.pays,c.lowerBeforePivot,c.gapNine,c.locate.2⟩


open Q5.Lower.Third
theorem fineChain (h : ThreeHuge.H4.{u}) :
    ∃ m, act tables m 1 15 < triple tables m 3 ∧
    triple tables m 3 < triple tables m 4 ∧
    triple tables m 4 < triple tables m (act tables m 14 4) ∧
    triple tables m (act tables m 14 4) < fine tables m ∧
    fine tables m < shiftSix tables m ∧ shiftSix tables m < middle tables m ∧
    middle tables m < reduced tables m ∧ reduced tables m < pivot tables m ∧
    pivot tables m < Q5.Lower.Third.cut tables m ∧
    Q5.Lower.Third.cut tables m < act tables m 1 16 ∧ act tables m 1 16 < m := by
  obtain ⟨m,hm,a,g,p,t,v⟩ := fineSetting h
  have cutLive := t.trans v
  have pivLive := p.trans cutLive
  have c := smallPay hm pivLive
  have s := c.trans pivLive
  have b := (price hm s).2.2.2.2
  have six := rise6 hm (b.trans s)
  have low := under6 hm (six.trans (b.trans s)) g
  obtain ⟨_,_,d,e,u,w⟩ := finePrices hm (low.trans (six.trans (b.trans s)))
  exact ⟨m,a,d,e,u.trans w,low,six,b,c,p,t,v⟩

#print axioms fineChain

end Q5Bounds.ThirdBarrier
