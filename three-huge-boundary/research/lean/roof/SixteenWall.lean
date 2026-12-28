import HingeGap
import HingeRows
import StripExclude
set_option maxHeartbeats 3400000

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


open Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul

/-- j*w is the cut immediately below 16 in the following sense. -/
theorem jwAt16 : j C.w ≤ δ 16 := by
  have e := C.transfer 1 3 (C.v1_2.trans_lt (C.below _ (by decide)))
    (by rw [C.barR]; exact C.jwLive)
  rw [C.barR,C.v1_2] at e
  rw [←e]
  apply bar_le
  intro i lt
  have t := (C.move 14 lt (C.v14_4.trans_lt (C.below _ (by decide)))).trans_eq C.v14_4
  exact (dom_comp ((C.good _).prod (C.good _)) (C.good _) C.p1_3 t).trans_le t.le

theorem innerRush : j (δ 15) < j (R C.w) := by
  have k : δ 16 < R C.w := C.d16.trans_eq (C.Rb C.s).symm
  exact (C.move 1 (C.cmp (by decide) (by decide)) (C.smallJ (by decide))).trans_le
    ((C.good 1).mon k.le)

theorem E16High : J 1 15 < J (1 ⋆ 3) 16 := by
  have s := C.innerRush.trans_eq ((C.good 1).op_act (C.good 3) C.w).symm
  have t := s.trans_le (((C.good 1).prod (C.good 3)).mon C.jwAt16)
  rw [C.mul,C.read,C.read] at t
  exact C.LT (act_le ..) t

theorem F16High : J 1 15 < J (1 ⋆ 4) 16 := by
  have k : j (δ 15) < j (U C.v) := C.innerRush.trans_le ((C.good 1).mon
    (((C.good 3).mon C.wjs.le).trans_eq (C.next 3 C.s).symm))
  have s := k.trans_eq ((C.good 1).op_act (C.good 4) C.v).symm
  have t := s.trans_le (((C.good 1).prod (C.good 4)).mon
    (((C.good 1).mon C.vw.le).trans C.jwAt16))
  rw [C.mul,C.read,C.read] at t
  exact C.LT (act_le ..) t

theorem F15Low : J (1 ⋆ 4) 15 < J 1 5 := by
  have e := (C.move 3 C.u3 (C.v3_3.trans_lt (C.below _ (by decide)))).trans_eq C.v3_3
  have b := C.bt 3 (C.vw.trans C.wLive : R C.s < ⊤) (e.trans (C.below _ (by decide)))
  have l := C.move 1 e (C.smallJ (by decide))
  have q : bar (F 4) C.v = R C.u := b
  have h := C.transfer 1 4 (C.before 1 C.vw C.jwLive) (by rw [q]; exact l.trans (C.smallJ (by decide)))
  rw [q] at h
  have t := (((bar_sup _ _).bound _ C.jv15).trans_eq h).trans_lt l
  rw [C.mul,C.read,C.read] at t
  exact C.LT (act_le ..) t

end Chart
end ThreeHuge.Tree
