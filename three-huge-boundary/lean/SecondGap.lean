import MiddleRows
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


theorem v15_3 : (F 15).act (δ 3) = δ 7 := by
  rw [C.read,C.low17 (i:=15) (k:=3) (y:=7) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v15_1 : (F 15).act (δ 1) = δ 5 := by
  rw [C.read,C.low17 (i:=15) (k:=1) (y:=5) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v14_1 : (F 14).act (δ 1) = δ 4 := by
  rw [C.read,C.low17 (i:=14) (k:=1) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]

theorem ju7 : δ 7 < j C.u := by
  have p : cut (δ 8) ((F 2).op (F 3)) = cut (δ 8) (F 15) :=
    C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
  have t := (C.move 15 C.w4 (C.v15_4.trans_lt (C.below _ (by decide)))).trans_eq C.v15_4
  have u := dom_comp ((C.good 2).prod (C.good 3)) (C.good 15) p t
  have l := C.v15_3.symm.trans_lt
    (C.move 15 C.threeW (t.trans (C.below _ (by decide))))
  have g := C.bt 1 C.jsLive (C.juLive : j (bar (F 1) C.s) < ⊤)
  exact ((l.trans_eq u.symm).trans_eq ((C.good 2).op_act (C.good 3) C.s)).trans_le
    (((bar_sup _ _).bound _ (C.vw.trans C.wjs)).trans_eq g)

theorem barju5 : bar (F 1) C.u < δ 5 := by
  have eq := (C.good 1).bars (C.good 3) C.ord1
    (C.v1_1.trans_lt (C.below _ (by decide))) (C.v3_1.trans_lt (C.below _ (by decide)))
  rw [C.uR] at eq
  have p : bar ((F 1).op (F 3)) C.s = bar (F 14) C.s := by
    apply bar_eq
    intro i li
    have cut := C.sHigh.trans (C.cmp (by decide) (by decide) : δ 2 < δ 4)
    have t := (C.move 14 (li.trans cut) (C.v14_4.trans_lt (C.below _ (by decide)))).trans_eq C.v14_4
    exact dom_comp ((C.good 1).prod (C.good 3)) (C.good 14) C.p1_3 t
  have e : bar (F 14) (δ 1) = δ 1 := by
    have y : bar (F 14) (δ 1) = bar (F 2) (δ 1) := by
      apply bar_eq
      intro i hi
      rw [(C.good 14).fix_below (hi.trans_eq C.c14.symm),
        (C.good 2).fix_below (hi.trans_eq C.c2.symm)]
    exact y.trans C.barB1
  have v := (C.good 14).bars (C.good 1) C.ord1
    (C.v14_1.trans_lt (C.below _ (by decide))) (C.v1_1.trans_lt (C.below _ (by decide)))
  rw [C.plus,e] at v
  have d := (C.rich 15).gap (C.good 15) (C.rich 2) (C.good 2) C.c2.symm
    ((C.cmp (by decide) (by decide)).trans_eq C.v15_1.symm)
    (by rw [C.v2_1]; exact C.before 15 (C.cmp (by decide) (by decide)) (C.v15_4.trans_lt (C.below _ (by decide))))
  exact eq.symm.trans_lt (p.trans_lt (v.symm.trans_lt (d.trans_eq C.v15_1)))

theorem B7 : J 2 7 < J 1 5 := by
  have l := C.move 1 C.barju5 (C.smallJ (by decide))
  have m := C.bt 1 C.juLive (l.trans (C.smallJ (by decide)))
  have s := ((bar_sup _ _).bound _ C.ju7).trans_lt (m.trans_lt l)
  rw [C.read,C.read] at s
  exact C.LT (act_le ..) s

#print axioms B7

end Chart
end ThreeHuge.Tree
