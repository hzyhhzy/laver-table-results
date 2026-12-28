import MarkCase
import SlopeLocate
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


open Q5Bounds.Q5.Lower
theorem ySixRoom : Y (δ 6) < ⊤ := by
  have a : 6 ≤ C.mu := (show 6 ≤ 9 by decide).trans (liftRows C.pays).lower
  have z := C.YYYstrict.trans_le le_top
  exact C.atLive 7 (C.inc a (act_le ..)) ((C.good 7).liveUnder ((C.good 7).liveUnder z))

theorem yClose :
    (F 8).act ((F 9).act (δ 4)) ≤ Y (C.mark 4) ∧ Y (C.mark 4) < Y (δ 5) := by
  have h := C.bt 7 C.YsLive (C.before 7 C.u3 (C.v73K.trans C.ptK))
  have u := (C.cmp (by decide) (by decide) : δ 8 < δ 16).trans C.Ys16
  have z := C.before 7 C.u3 (C.v73K.trans C.ptK)
  have a : (F 8).act (δ 16) ≤ Y C.u := ((bar_sup _ _).bound _ C.Ys16).trans_eq h
  have c := C.move 8 (C.cmp (by decide) (by decide) : δ 8 < δ 16) (a.trans_lt z)
  have b := C.next 8 (δ 3)
  rw [C.v8_3,C.v1_3] at b
  have lt : (F 9).act (δ 4) < Y C.u := b.trans_lt (c.trans_le a)
  have two : J 2 2 = 4 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have sh := C.mark_shift (n:=2) (i:=2) (by decide) (by rw [two]; exact C.earlier (by decide))
  rw [C.mark12.2,two] at sh
  have high : Y (C.mark 4) < Y (δ 5) :=
    C.move 7 (C.mark_high (by decide) (C.earlier (by decide)))
      (C.before 7 (C.cmp (by decide) (by decide) : δ 5 < δ 6) C.ySixRoom)
  have room := high.trans (C.before 7 (C.cmp (by decide) (by decide) : δ 5 < δ 6) C.ySixRoom)
  have law : 7 ⋆ 2 = 8 ⋆ 8 := by
    have hi := (liftRows C.pays).large
    have a : 1 ⋆ 1 = 2 := mul_next_small Q5Bounds.tables C.m 1 hi (by decide)
    have b : 7 ⋆ 1 = 8 := mul_next_small Q5Bounds.tables C.m 7 hi (by decide)
    simpa only [a,b] using (Q5Bounds.tables C.m).mul_distrib 7 1 1
  have eq : (F 7).op (F 2) = (F 8).op (F 8) := by rw [C.mul,C.mul,law]
  have t := C.transfer 7 2 z (sh.symm ▸ room)
  rw [eq,sh] at t
  have pre := ((bar_sup _ _).bound _ lt).trans_eq t
  have e := (C.good 8).op_act (C.good 8) (δ 8)
  rw [← b] at e
  exact ⟨e.ge.trans pre,high⟩

theorem slopeAtFive : J 8 (J 9 4) < J 7 5 := by
  have k := C.yClose.1.trans_lt C.yClose.2
  simp only [C.read] at k
  exact C.LT (act_le ..) k
#print axioms slopeAtFive

end Chart
end ThreeHuge.Tree
