import YarnI3.LowerTower
import YarnI3.RowIdentities

/-! Internal cutoffs are advanced until the last one, which crosses to the upper sequence. -/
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

variable {x y v : M.arith.X}

theorem moves (e : le x v) (l : lt (S v) y) :
    (M.action (M.code x y) (M.low v)).Same (M.low (S v)) := by
  apply M.u.mono (M.u.and M.init (M.u.and (M.digit_le e) (M.u.and (M.next_lt l)
    (M.u.and (M.idx_digit x y) (M.u.and (M.located v) (M.u.and (M.located (S v))
      (M.u.and (M.succ_digit v) (Obj.action_cell (covers_object H) (M.code x y) (M.low v)))))))))
  rintro r ⟨⟨p⟩,g,h,t,⟨_,a⟩,⟨_,b⟩,k,s⟩
  have f : Nat.le ((M.code x y).atRun r) (r.W.d r.i) := (M.code x y).valid r
  rw [t] at f
  apply s.symm.trans
  change Cell.map (r.R.now _) ((M.low v).place.atRun r) = (M.low (S v)).place.atRun r
  rw [a p,b p,p.row ((M.code x y).atRun r),t,k]
  exact p.room.advance_low g h f

theorem leaves (e : le x v) :
    (M.action (M.code x (S v)) (M.low v)).Same M.start := by
  apply M.u.mono (M.u.and M.init (M.u.and (M.digit_le e)
    (M.u.and (M.idx_digit x (S v)) (M.u.and (M.located v) (M.u.and M.begins
      (M.u.and (M.succ_digit v) (Obj.action_cell (covers_object H) (M.code x (S v)) (M.low v))))))))
  rintro r ⟨⟨p⟩,g,t,⟨_,a⟩,b,k,s⟩
  have f : Nat.le ((M.code x (S v)).atRun r) (r.W.d r.i) := (M.code x (S v)).valid r
  rw [t,k] at f
  apply s.symm.trans
  change Cell.map (r.R.now _) ((M.low v).place.atRun r) = M.start.place.atRun r
  rw [a p,b p,p.row ((M.code x (S v)).atRun r),t,k]
  exact p.room.exit_low g f (by omega)

end Model

end ArrayRows

end
end YarnI3
