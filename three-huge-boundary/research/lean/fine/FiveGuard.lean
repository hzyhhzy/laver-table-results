import StripCells
import HingeGap
import HingeRows
import Two.Diagram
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


local notation "S" => ((F 3).op (F 2))
local notation "H" => ((S).op (F 3))
local notation "p" => ((3 ⋆ 2) ⋆ 3)

/-- The free low cutoff at 5.  D is the first jump of the guard. -/
theorem guardLower : J 1 7 < J (p ⋆ 1) C.mu := by
  have sig : (S).crit = δ 3 := by rw [(C.good _).op_crit (C.good _), C.c2, C.v3_1]
  have h := ((C.good 3).prod (C.good 2)).fix_below
    (C.sHigh.trans ((C.cmp (by decide) (by decide)).trans_eq sig.symm))
  have a : (H).act C.s = j (j C.s) := by
    have e := ((C.good 3).prod (C.good 2)).op_act (C.good 3) C.s
    rw [h] at e
    exact e.trans (((C.good 3).op_act (C.good 2) C.s).trans (C.Rb C.s))
  have t := ((C.good 3).prod (C.good 2)).prod (C.good 3)
  have goal : (H).act (δ 3) ≤ ((H).op (F 1)).act A :=
    ((t.mon (C.threeW.trans C.wjs).le).trans_eq (t.op_act (C.good 1) C.s).symm).trans
      ((t.prod (C.good 1)).mon (a.trans_lt C.dMu).le)
  rw [C.mul,C.mul,C.mul,C.read,C.read] at goal
  exact C.LT (act_le ..) ((C.strict C.hingeThree (act_le ..)).trans_le goal)

theorem gridFive : J 9 5 < C.K := by
  have a : δ 5 < j (δ 3) := (C.cmp (by decide) (by decide)).trans_eq C.v1_3.symm
  have b : j (δ 3) ≤ bar (F 1) C.s2 :=
    (bar_sup _ _).bound _ (C.threeW.trans (C.wjs.trans C.jsHigh))
  have h := C.core9.low _ (a.trans_le (b.trans C.cell8.1.le))
  rw [C.read] at h
  exact C.LT (act_le ..) h

theorem gridCeil : J 7 (C.mu+1) < C.K := by
  have h := C.core6.low _ (C.fourA.trans C.vsA)
  have t : J 7 (J 6 2) < C.K := by
    have l := (C.next 6 (δ 2)).trans_lt (C.v1_2 ▸ h : P (j (δ 2)) < L)
    rw [C.read,C.read] at l
    exact C.LT (act_le ..) l
  have b : C.mu < J 6 2 := by
    have u := C.mu62
    rw [C.read] at u
    exact C.LT (act_le ..) u
  exact (act_mono Q5Bounds.tables C.m 7 b).trans_lt t

#print axioms guardLower
#print axioms gridFive
#print axioms gridCeil

end Chart
end ThreeHuge.Tree
