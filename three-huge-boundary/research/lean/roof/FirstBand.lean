import DeepCuts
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

theorem B15j9 : J 2 15 < J 1 9 := by
  let D := ((F 2).op (F 14))
  have l := C.move 1 C.barju5 (C.smallJ (by decide))
  have m := C.bt 1 C.juLive (l.trans (C.smallJ (by decide)))
  have low : D.act C.w < j (δ 5) :=
    ((C.good 2).op_act (C.good 14) C.s).trans_lt
      (((bar_sup _ _).bound _ C.s14ju).trans_lt (m.trans_lt l))
  have t := transport14 («F»:=Q5Bounds.tables) (i:=2) C.h17.le (by decide)
  have c := transport14 («F»:=Q5Bounds.tables) (i:=1) C.h17.le (by decide)
  change congruent C.m (J 1 16) (1 ⋆ 14) (2 ⋆ (1 ⋆ 3)) at c
  rw [(Q5Bounds.tables C.m).mul_distrib 2 1 3,mul_next_small Q5Bounds.tables C.m 2 C.h9 (by decide)] at c
  have q := congruent_trans (congruent_lower c (top17 C.locate.2.2.2).2.2.2.2.2.2.le)
    (congruent_symm t)
  have u : 14 ⋆ 1 = 15 := by
    have pow : 2^17 ≤ 2^C.m := Nat.pow_le_pow_right (by decide) C.h17.le
    rw [(Q5Bounds.tables C.m).mul_one,Nat.mod_eq_of_lt (by omega)]
  have g : (1 ⋆ 14) ⋆ 2 = 1 ⋆ 15 := by
    have y := (Q5Bounds.tables C.m).mul_distrib 1 14 1
    rw [mul_next_small Q5Bounds.tables C.m 1 C.h9 (by decide),u] at y
    exact y.symm
  have i : J 15 5 = 9 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have h := congruent_mul Q5Bounds.tables C.m q
    (show congruent C.m (J 2 16) 2 2 from rfl)
  have a := act_application Q5Bounds.tables C.m 1 15 5
  rw [i,←g] at a
  have b := (congruent_read _ _ h (a.trans_lt
    ((C.strictJ (by decide) le_rfl).trans C.b16Big))).symm.trans a
  have eq : (D.op (F 2)).act (j (δ 5)) = j (δ 9) := by
    unfold D
    rw [C.mul,C.mul,C.read,C.read,C.read,b]
  have move := (((C.good 2).prod (C.good 14)).prod (C.good 2)).strict low
    (eq.trans_lt (C.smallJ (by decide)))
  have p : B (δ 15) < j (δ 9) :=
    ((C.good 2).mon C.f14w.le).trans_lt
      (((C.good 2).op_act (C.good 14) C.w).symm.trans_lt
        ((((C.good 2).prod (C.good 14)).op_act (C.good 2) C.w).symm.trans_lt
          (move.trans_eq eq)))
  rw [C.read,C.read] at p
  exact C.LT (act_le ..) p
#print axioms B15j9

end Chart
end ThreeHuge.Tree
