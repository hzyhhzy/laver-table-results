import Rich.Chain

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

theorem jw15 : δ 15 < j C.w := by
  have e := C.transfer 1 3 (C.v1_2.trans_lt (C.below _ (by decide)))
    (by rw [C.barR]; exact C.jwLive)
  rw [C.barR,C.v1_2] at e
  have k := dom_comp ((C.good _).prod (C.good _)) (C.good _) C.p1_3 C.w14
  exact C.f14w.trans_le (k.symm.trans_le (((bar_sup _ _).bound _ C.w4).trans_eq e))

theorem YYA : j (δ 15) < Y (Y (Y A)) := by
  have e : P (δ 1) ≤ A := C.v6_1.trans_le (C.sm (by decide)).le
  calc
    j (δ 15) < j (j C.w) := C.move 1 C.jw15 C.jjwLive
    _ ≤ V (j C.s) := C.jjw
    _ ≤ V (δ 8) := (C.good 5).mon (C.js4.trans (C.cmp (by decide) (by decide))).le
    _ = V (j (δ 3)) := congrArg V C.v1_3.symm
    _ = P (V (δ 3)) := (C.next 5 _).symm
    _ = P (j (j (j (δ 1)))) := by rw [C.v5_3,C.v1_1,C.v1_2,C.v1_4]
    _ = Y (Y (Y (P (δ 1)))) := by
      rw [C.next 6 (δ 1),C.next 6 (j (δ 1)),C.next 6 (j (j (δ 1)))]
    _ ≤ Y (Y (Y A)) := (C.good 7).mon ((C.good 7).mon ((C.good 7).mon e))

theorem YYYstrict : Y (Y (Y A)) < Y (Y (Y ((F 8).act (δ 6)))) := by
  have top := C.YYYZ.trans (C.smallJ (by decide))
  have t1 := (C.good 7).liveUnder top
  exact C.move 7 (C.move 7 (C.move 7 C.AZ ((C.good 7).liveUnder t1)) t1) top
end Chart

end ThreeHuge.Tree
