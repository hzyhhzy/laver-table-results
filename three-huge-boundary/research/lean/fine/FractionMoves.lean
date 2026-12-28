import MarkCase
import FractionGap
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


/-- Even after forgetting every row key, interpolation by a quotient
requires the image of the new bare positions. -/
theorem missesAny {a G r : Nat} (fa : 2 ≤ signature C.m a)
    (opens : J a 2 + 1 < J a 3) (live : J a 8 < C.m)
    (sig : signature C.m G = r) (hr : r ≤ 7) (jump : 8 ≤ J G r) :
    ¬ ∃ z, J (a ⋆ G) z = J (a ⋆ 1) (J a 2 + 1) := by
  have a3 := (act_mono Q5Bounds.tables C.m a (show 3 ≤ 8 by decide)).trans_lt live
  have a2 := le_act Q5Bounds.tables C.m a 2 (C.earlier (by decide) |>.le)
  have aq : (F a).act C.u < δ (J a 2+1) := by
    rw [← C.mark12.2,C.mark_nat (opens.trans a3) a3 fa]
    exact C.mark_high (by omega) (by omega)
  have t (y : O) : (F (a ⋆ 1)).act ((F a).act y) = (F a).act (j y) := by
    simpa only [C.mul] using (C.good a).op_act (C.good 1) y
  have b := t (δ 3)
  rw [C.read a 3,C.v1_3] at b
  have v := (C.read a 8).trans_lt (C.live live)
  have up := (C.move (a ⋆ 1) (C.strict opens a3.le) (b.trans_lt v)).trans_eq b
  have h := (C.move 1 C.u3 (C.v1_3.trans_lt (C.below _ (by decide)))).trans_eq C.v1_3
  have l := C.move a C.ju7 (C.before a h v)
  have lo := (l.trans_eq (t C.u).symm).trans_le ((C.good _).mon aq.le)
  simp only [C.read] at lo up
  apply gapMiss hr sig jump
  · exact Nat.lt_of_not_le fun h => lo.not_ge (C.inc h (act_le ..))
  · exact Nat.lt_of_not_le fun h => up.not_ge (C.inc h (act_le ..))

#print axioms missesAny

end Chart
end ThreeHuge.Tree
