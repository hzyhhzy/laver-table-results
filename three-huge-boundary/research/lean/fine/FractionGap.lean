import FractionKey
import LowGaps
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


open Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul


theorem lift8 {a t : Nat} (h : J a 7 < J (a ⋆ 1) t)
    (hi : J (a ⋆ 1) t < J a 8)
    {G r : Nat} (sig : signature C.m G = r) (hr : r ≤ 7) (jump : 8 ≤ J G r) :
    ¬ ∃ z, J (a ⋆ G) z = J (a ⋆ 1) t :=
  gapMiss hr sig jump h hi

theorem nineSandwich : J 8 7 < J 9 3 ∧ J 9 3 < J 8 8 := by
  have b := C.next 8 (δ 3)
  rw [C.v8_3,C.v1_3] at b
  have a : (F 8).act (δ 8) < ⊤ := by
    rw [← b,C.read]; exact C.live (C.data.eight_lt_upper.trans C.hK)
  have h := C.move 8 C.ju7 (C.before 8 C.ju8 a)
  have u : (F 8).act C.u = C.u := (C.good 8).fix_below (C.u3.trans_eq C.c8.symm)
  have l := C.next 8 C.u
  rw [u] at l
  have n := h.trans_eq l.symm
  have lower := n.trans_le ((C.good (8+1)).mon C.u3.le)
  have upper := (C.move 9 (C.cmp (show 3 < 4 by decide) (by decide)) (b.trans_lt a)).trans_eq b
  simp only [C.read] at lower upper
  constructor
  · exact Nat.lt_of_not_le fun h => lower.not_ge (C.inc h (act_le ..))
  · exact Nat.lt_of_not_le fun h => upper.not_ge (C.inc h (act_le ..))

theorem threeMiss {G r : Nat} (sig : signature C.m G = r)
    (hr : r ≤ 7) (jump : 8 ≤ J G r) :
    ¬ ∃ z, J (8 ⋆ G) z = J (8 ⋆ 1) 3 := by
  have eq : 8 ⋆ 1 = 9 := mul_next_small Q5Bounds.tables C.m 8 C.h9 (by decide)
  exact C.lift8 (by rw [eq];exact C.nineSandwich.1)
    (by rw [eq];exact C.nineSandwich.2) sig hr jump

#print axioms threeMiss
end LowChart
end ThreeHuge.Tree
