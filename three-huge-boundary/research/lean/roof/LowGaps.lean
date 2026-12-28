import LowPoints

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

theorem id13 {i : O} (e : i < δ 2) : (F 13).act i = j (B i) := by
  have g := C.next 12 i
  rw [(C.good 12).fix_below (e.trans_eq C.c12.symm)] at g
  have r := C.move 13 e (C.v13_2.trans_lt (C.below _ (by decide)))
  have l : (F 12).act (j i) < δ 16 := g.symm.trans_lt (r.trans_eq C.v13_2)
  rw [g,← dom_comp ((C.good 1).prod (C.good 2)) (C.good 12) C.p1_2 l]
  exact (C.good 1).op_act (C.good 2) i

theorem ordJS : Limit (j C.s) := C.ordS.map (C.rich 1) (C.good 1) C.jsLive

theorem barJS : bar (F 1) (j C.s) < δ 16 := by
  have e := bar_comp (C.good 1) (C.good 2) C.ord2
    (C.v2_2.trans_lt (C.below _ (by decide))) (c:=F 13) (fun _ => C.id13)
  rw [C.barB] at e
  have h := (C.rich 13).gap (C.good 13) (C.rich 4) (C.good 4) C.c4.symm
    ((C.cmp (by decide) (by decide)).trans_eq C.v13_2.symm)
    (by rw [C.v4_2]; exact C.before 13 (C.cmp (by decide) (by decide)) (C.v13_4.trans_lt C.muLive))
  exact e.symm.trans_lt (h.trans_eq C.v13_2)

theorem w14 : (F 14).act C.w < δ 16 :=
  (C.move 14 C.w4 (C.v14_4.trans_lt (C.below _ (by decide)))).trans_eq C.v14_4

theorem f14w : δ 15 < (F 14).act C.w := by
  have v := C.transfer 14 3 (C.v14_2.trans_lt (C.below _ (by decide)))
    (by rw [C.barR]; exact C.w14.trans (C.below _ (by decide)))
  rw [C.barR,C.v14_2] at v
  have ex : ((F 14).op (F 3)).act (δ 7) = δ 15 :=
    (dom_comp ((C.good _).prod (C.good _)) (C.good _) C.p14_3
      (C.v255_7.trans_lt (C.cmp (by decide) (by decide)))).trans C.v255_7
  have endpt : ((F 14).op (F 3)).act (δ 8) < ⊤ := by
    rw [← C.v14_2,(C.good _).op_act (C.good _),C.v3_2,C.v14_4]
    exact C.below _ (by decide)
  exact ex.symm.trans_lt ((((C.good _).prod (C.good _)).lt_bar C.ord8
    (C.cmp (by decide) (by decide)) endpt).trans_eq v)

theorem jvEq : j C.v = (F 14).act (j C.s) := by
  have t := C.move 14 C.js4 (C.v14_4.trans_lt (C.below _ (by decide)))
  have u := dom_comp ((C.good 1).prod (C.good 3)) (C.good 14) C.p1_3 (t.trans_eq C.v14_4)
  exact ((C.good 1).op_act (C.good 3) C.s).symm.trans u

theorem jv15 : δ 15 < j C.v := by
  have v := C.before 14 C.js4 (C.v14_4.trans_lt (C.below _ (by decide)))
  exact C.f14w.trans ((C.move 14 C.wjs v).trans_eq C.jvEq.symm)


theorem juLive : j C.u < ⊤ := C.before 1 C.u3 (C.smallJ (by decide))
theorem v15_4 : (F 15).act (δ 4) = δ 8 := by
  rw [C.read,C.low17 (i:=15) (k:=4) (y:=8) (by decide)
    (by decide) (by decide +kernel) (by decide)]
theorem v15_3 : (F 15).act (δ 3) = δ 7 := by
  rw [C.read,C.low17 (i:=15) (k:=3) (y:=7) (by decide) (by decide) (by decide +kernel) (by decide)]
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


theorem ju8 : j C.u < δ 8 :=
  (C.move 1 C.u3 (C.smallJ (by decide))).trans_eq C.v1_3

theorem bar15 : δ 15 < bar (F 1) (j C.s) :=
  C.jv15.trans_le ((bar_sup _ _).bound _ (C.vw.trans C.wjs))

end LowChart

end ThreeHuge.Tree
