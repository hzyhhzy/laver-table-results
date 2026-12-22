import SecondGap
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


theorem s14ju : (F 14).act C.s < j C.u := by
  have v := C.transfer 1 3 (C.v1_1.trans_lt (C.below _ (by decide)))
    (by rw [C.uR]; exact C.juLive)
  rw [C.v1_1,C.uR] at v
  have e : bar ((F 1).op (F 3)) (δ 2) = bar (F 14) (δ 2) := by
    apply bar_eq
    intro i l
    have t := (C.move 14 l (C.v14_2.trans_lt (C.below _ (by decide)))).trans_eq C.v14_2
    exact dom_comp ((C.good 1).prod (C.good 3)) (C.good 14) C.p1_3
      (t.trans (C.cmp (by decide) (by decide)))
  rw [e] at v
  exact ((C.good 14).lt_bar C.ord2 C.sHigh
    (C.v14_2.trans_lt (C.below _ (by decide)))).trans_eq v

theorem s15ju : (F 15).act (j C.s) < j C.u := by
  have l := C.bt 14 (C.v14_1.trans_lt (C.below _ (by decide)))
    (C.s14ju.trans C.juLive)
  rw [C.v14_1] at l
  exact ((bar_sup _ _).bound _ C.js4).trans_lt (l.trans_lt C.s14ju)

theorem B15eight : J ((Q5Bounds.tables C.m).mul 2 15) 8 < J 1 5 := by
  have l := C.move 1 C.barju5 (C.smallJ (by decide))
  have m := C.bt 1 C.juLive (l.trans (C.smallJ (by decide)))
  have h : B ((F 15).act (j C.s)) < j (δ 5) :=
    ((bar_sup _ _).bound _ C.s15ju).trans_lt (m.trans_lt l)
  have u : δ 8 < B (j C.s) :=
    ((C.cmp (by decide) (by decide) : δ 8 < δ 16).trans C.d16).trans_eq (C.Bj _).symm
  have t := (((C.good 2).prod (C.good 15)).mon u.le).trans_lt
    (((C.good 2).op_act (C.good 15) (j C.s)).trans_lt h)
  rw [C.mul,C.read,C.read] at t
  exact C.LT (act_le ..) t

#print axioms B15eight

end Chart
end ThreeHuge.Tree
