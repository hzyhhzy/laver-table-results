import StripWide
import PurePivot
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


/-- The third row has already gone beyond j(15) at input 8. -/
theorem jvEq : j C.v = (F 14).act (j C.s) := by
  have t := C.move 14 C.js4 (C.v14_4.trans_lt (C.below _ (by decide)))
  have u := dom_comp ((C.good 1).prod (C.good 3)) (C.good 14) C.p1_3 (t.trans_eq C.v14_4)
  exact ((C.good 1).op_act (C.good 3) C.s).symm.trans u

theorem jv15 : δ 15 < j C.v := by
  have v := C.before 14 C.js4 (C.v14_4.trans_lt (C.below _ (by decide)))
  exact C.f14w.trans ((C.move 14 C.wjs v).trans_eq C.jvEq.symm)

theorem Bv8 : B C.v < δ 8 := by
  have p : cut (δ 8) ((F 2).op (F 3)) = cut (δ 8) (F 15) :=
    C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
  have t := (C.move 15 C.w4 (C.v15_4.trans_lt (C.below _ (by decide)))).trans_eq C.v15_4
  have u := dom_comp ((C.good 2).prod (C.good 3)) (C.good 15) p t
  exact ((C.good 2).op_act (C.good 3) C.s).symm.trans_lt (u.trans_lt t)

theorem R8 : J 1 15 < J 3 8 := by
  have t : j (j C.v) < ⊤ := C.before 1 (C.move 1 C.vw C.jwLive) C.jjwLive
  have r := (C.move 1 C.jv15 t).trans_eq (C.Rb C.v).symm
  have e := r.trans_le ((C.good 3).mon C.Bv8.le)
  rw [C.read,C.read] at e
  exact C.LT (act_le ..) e

theorem fourth5 : J 1 15 < J 4 5 := by
  have r : (F 4).act (δ 5) = R (δ 8) := by
    simpa only [C.v3_3, C.v1_3] using C.next 3 (δ 3)
  have h : J 4 5 = J 3 8 := by
    rw [C.read,C.read] at r
    exact le_antisymm
      (le_of_not_gt fun t => (C.strict t (act_le ..)).ne r.symm)
      (le_of_not_gt fun t => (C.strict t (act_le ..)).ne r)
  exact C.R8.trans_eq h.symm

open Q5Bounds.FiniteTable.JWindow
theorem R5 : J 3 5 < J 1 6 := by
  have l : J 3 3 = 5 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have b : J 2 3 = 6 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have t : J 1 3 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have g := act_application Q5Bounds.tables C.m 3 3 3
  rw [step3 C.h17.le,l] at g
  have e := act_application Q5Bounds.tables C.m 1 2 3
  rw [b,t] at e
  have hi := (act_mono Q5Bounds.tables C.m 1 (show 6 ≤ 15 by decide)).trans_lt C.belowH
  exact g.symm.trans_lt ((act_strict_below_cap Q5Bounds.tables C.m _ _ _
    (by decide : 5 < 8) (e.trans_lt hi)).trans_eq e)

#print axioms R8
#print axioms R5

end Chart
end ThreeHuge.Tree
