import TwoMiddle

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
namespace LowChart
variable (C : LowChart O)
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


theorem barBU : bar (F 2) C.s = C.u := by
  have r := (C.good 1).bars (C.good 1) C.ord1 (C.smallJ (by decide)) (C.smallJ (by decide))
  rw [C.plus] at r
  exact r

theorem barBuTop : bar (F 2) C.u = C.stage5 := by
  have r := (C.good 1).bars (C.good 1) C.ordS C.jsLive C.jsLive
  rw [C.plus] at r
  exact r

theorem barRuTop : bar (F 3) C.u = C.stage5 := by
  have r := (C.good 2).bars (C.good 1) C.ordS C.wLive C.jsLive
  rw [C.plus,C.barBU] at r
  exact r.trans C.barBuTop

theorem firstGap :
    C.stage5 < bar (F 3) (δ 3) ∧ bar (F 3) (δ 3) < δ 5 := by
  have live := C.v3_3.trans_lt (C.below _ (by decide))
  constructor
  · rw [←C.barRuTop]
    apply lt_of_le_of_lt _ ((C.good 3).lt_bar C.ord3 C.u3 live)
    exact bar_le fun _ l => (C.good 3).mon l.le
  · have d := (C.rich 3).gap (C.good 3) (C.rich 8) (C.good 8) C.c8.symm
      ((C.cmp (by decide) (by decide)).trans_eq C.v3_3.symm)
      (by rw [C.v8_3]; exact C.v3_4.trans_lt C.ptK)
    exact d.trans_eq C.v3_3

#print axioms firstGap

end LowChart
end ThreeHuge.Tree
