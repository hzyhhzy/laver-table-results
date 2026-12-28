import FirstBand
import Hinge
import FirstSupport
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
local notation "D" => ((S).op (F 3))
local notation "p" => ((3 ⋆ 2) ⋆ 3)

theorem juu15 : δ 15 < j (U C.u) := by
  have c : cut (δ 16) ((F 1).op (F 4)) = cut (δ 16) ((F 14).op (F 2)) := by
    have c1 : cut (δ 16) ((F 1).op (F 4)) = cut (δ 16) (F 240) :=
      C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
    have c2 : cut (δ 16) ((F 14).op (F 2)) = cut (δ 16) (F 240) :=
      C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
    exact c1.trans c2.symm
  have r := (C.good 14).op_act (C.good 2) C.s
  have q := dom_comp ((C.good 1).prod (C.good 4)) ((C.good 14).prod (C.good 2)) c
    (r.trans_lt C.w14)
  exact ((C.f14w.trans_eq r.symm).trans_eq q.symm).trans_le
    ((((C.good 1).prod (C.good 4)).mon C.s14ju.le).trans_eq
      ((C.good 1).op_act (C.good 4) C.u))

theorem hingeBU : bar (F 2) C.s = C.u := by
  have r := (C.good 1).bars (C.good 1) C.ord1 (C.smallJ (by decide)) (C.smallJ (by decide))
  rw [C.plus] at r
  exact r

theorem suu5 : (S).act (U C.u) < δ 5 := by
  have b := C.bt 3 (C.v3_1.trans_lt (C.below _ (by decide)))
    (C.vw.trans C.wLive : R (bar (F 1) (δ 1)) < ⊤)
  rw [C.v3_1] at b
  have h := ((C.good 4).lt_bar C.ord3 C.u3
    (C.v4_3.trans_lt (C.below _ (by decide)))).trans_eq b
  have e := (C.move 3 C.u3 (C.v3_3.trans_lt (C.below _ (by decide)))).trans_eq C.v3_3
  have t := C.transfer 3 2 (C.vw.trans C.wLive : R C.s < ⊤)
    (by rw [C.hingeBU]; exact e.trans (C.below _ (by decide)))
  rw [C.hingeBU] at t
  exact ((bar_sup _ _).bound _ h).trans_lt (t.trans_lt e)

theorem hingeThree : J 1 7 < J p 3 := by
  have sig : (S).crit = δ 3 := by rw [(C.good _).op_crit (C.good _), C.c2, C.v3_1]
  have h := ((C.good 3).prod (C.good 2)).fix_below (C.u3.trans_eq sig.symm)
  have ht : j (j C.u) < ⊤ :=
    C.before 1 ((C.move 1 C.u3 (C.smallJ (by decide))).trans_eq C.v1_3) (C.smallJ (by decide))
  have g : j (δ 7) < (D).act (δ 3) :=
    (((C.move 1 C.ju7 ht).trans_eq (C.Rb C.u).symm).trans_eq
      ((C.good 3).op_act (C.good 2) C.u).symm).trans_le
        ((((C.good 3).prod (C.good 2)).op_act (C.good 3) C.u).symm.trans_le
          ((((C.good 3).prod (C.good 2)).prod (C.good 3)).mon (h.trans_lt C.u3).le))
  rw [C.mul,C.mul,C.read,C.read] at g
  exact C.LT (act_le ..) g

theorem hingeFive : J 1 15 < J p 5 := by
  have h : j (δ 15) < j (j (U C.u)) := by
    rcases lt_or_eq_of_le (le_top : j (j (U C.u)) ≤ ⊤) with h|h
    · exact C.move 1 C.juu15 h
    · exact (C.smallJ (by decide)).trans_eq h.symm
  have g : j (δ 15) < (D).act (δ 5) :=
    (((h.trans_eq (C.Rb _).symm).trans_eq
      ((C.good 3).op_act (C.good 2) (U C.u)).symm).trans_eq
        (((C.good 3).prod (C.good 2)).op_act (C.good 3) (U C.u)).symm).trans_le
          ((((C.good 3).prod (C.good 2)).prod (C.good 3)).mon C.suu5.le)
  rw [C.mul,C.mul,C.read,C.read] at g
  exact C.LT (act_le ..) g

#print axioms hingeThree
#print axioms hingeFive
end Chart
end ThreeHuge.Tree
