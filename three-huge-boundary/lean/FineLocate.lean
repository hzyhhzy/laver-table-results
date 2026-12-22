import Rich.Locate
import ThirdDiagram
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

open Q5Bounds.Q5.Lower


theorem lowerBeforePivot : J 1 15 < Third.triple Q5Bounds.tables C.m 3 := by
  have lt : j (δ 15) < Y (Y (Y (δ 3))) := by
    calc
      j (δ 15) < j (j C.w) := C.move 1 C.jw15 C.jjwLive
      _ ≤ V (j C.s) := C.jjw
      _ ≤ V (δ 8) := (C.good 5).mon (C.js4.trans (C.cmp (by decide) (by decide))).le
      _ = V (j (δ 3)) := congrArg V C.v1_3.symm
      _ = P (V (δ 3)) := (C.next 5 _).symm
      _ = P (j (j (j (δ 1)))) := by rw [C.v5_3,C.v1_1,C.v1_2,C.v1_4]
      _ = Y (Y (Y (P (δ 1)))) := by
        rw [C.next 6 (δ 1),C.next 6 (j (δ 1)),C.next 6 (j (j (δ 1)))]
      _ = Y (Y (Y (δ 3))) := by rw [C.v6_1]
  simp only [C.read] at lt
  exact C.LT (act_le ..) lt

theorem gapNine : J 9 4 < J 7 3 := by
  have h := C.bt 7 C.YsLive (C.before 7 C.u3 (C.v73K.trans C.ptK))
  have u := (C.cmp (by decide) (by decide) : δ 8 < δ 16).trans C.Ys16
  have a : (F 8).act (δ 8) ≤ Y C.u := ((bar_sup _ _).bound _ u).trans_eq h
  have b := C.next 8 (δ 3)
  rw [C.v8_3,C.v1_3] at b
  have lt := b.trans_lt (a.trans_lt (C.move 7 C.u3 (C.v73K.trans C.ptK)))
  simp only [C.read] at lt
  exact C.LT (act_le ..) lt

end Chart
end ThreeHuge.Tree
