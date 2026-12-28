import YarnI3.Square

/-! On each low cut adjacent approximations agree. The boundary square also maps every descent at width one into a single bounded region. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

open LTF.A.Model (S le lt pair mul)

open LTF.A.Model (lt_succ_self succ_lt_succ lt_of_le_of_lt le_refl)
abbrev send (x y : M.arith.X) := M.action (M.code x y)
abbrev last (x : M.arith.X) := M.send x (S x)

variable {x y v : M.arith.X} {z : Obj M.u}

theorem below_high (h : z.Lower (M.low v)) : z.Lower (M.pilot.step 2) :=
  Obj.lower_trans (Obj.lower_trans (Obj.lower_trans h (M.under _)) (M.pilot.grow 0))
    (M.pilot.grow 1)

theorem boundary_eq (e : lt x y) (h : z.Lower (M.low y)) :
    M.last y (M.send x (S y) z) = M.send x y z := by
  have k := (M.back_row e).square (M.below_high h)
  rw [M.still (lt_succ_self y) h] at k
  exact k.symm

theorem stable (e : le x v) (l : lt v y) (h : z.Lower (M.low v)) :
    M.send x (S y) z = M.send x y z := by
  have lo := Obj.lower_trans h (M.ordered l)
  have hi := M.lift_lt h (M.moves e (succ_lt_succ l))
  have t : (M.send x (S y) z).Lower (M.low y) := by
    rcases LTF.A.Model.succ_le_of_lt l with k|k
    · exact Obj.lower_trans hi (M.ordered k)
    rw [k] at hi
    exact hi
  exact (M.still (lt_succ_self y) t).symm.trans (M.boundary_eq (lt_of_le_of_lt e l) lo)

theorem last_lt (h : z.Lower (M.low v)) : (M.last v z).Lower M.start :=
  M.lift_lt h (M.leaves (le_refl v))

theorem cascade (h : z.Lower (M.low (S x))) :
    M.last (S x) (M.send x (S (S x)) z) = M.last x z :=
  M.boundary_eq (lt_succ_self _) h

theorem descent {w : Obj M.u} (h : z.Lower (M.low (S x)))
    (d : w.Lower (M.send x (S (S x)) z)) : (M.last (S x) w).Lower (M.last x z) := by
  rw [← M.cascade h]
  exact ((M.view (M.code (S x) (S (S x)))).lower _ _).mp d

end Model

end ArrayRows

end
end YarnI3
