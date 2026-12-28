import YarnI3.UpSlice

/-! Every synchronizer carries the old universe and the lower sets to their specified successors. No enumeration of the well-founded labels is used. -/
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

variable {d e : Obj M.u} {x y v : M.arith.X}

theorem J_slice (f : NumArg (names H)) (l : n+1 < M.extra+6)
    (p : M.pilot.Room n d) (q : M.pilot.Room (n+1) e)
    (h : (M.action f d).Same e) :
    M.J f l (M.pilot.slice p) = M.pilot.slice q := by
  have a := M.pilot.marked p
  unfold Pilot.slice
  rw [M.J_at _ _ a.2]
  apply M.pilot.identifies
  have r : (M.view f).Region (M.pilot.step n) d (M.pilot.mark p).val := a.1
  exact r.moves (M.shifted l f) h

theorem J_whole (f : NumArg (names H)) (l : n+2 < M.extra+6) :
    M.J f l (M.pilot.whole n) = M.pilot.whole (n+1) := by
  rw [← M.pilot.whole_eq,← M.pilot.whole_eq]
  exact M.J_slice f l _ _ (M.shifted (by omega) f)

theorem lower_room (n : Nat) (x : M.arith.X) : M.pilot.Room n (M.low x) := by
  induction n with
  | zero => exact ⟨M.low_positive x,M.under x⟩
  | succ n ih => exact M.pilot.higher ih

def belowSet (n : Nat) (x : M.arith.X) : M.N n := M.pilot.slice (M.lower_room n x)

theorem below_order (n : Nat) (l : lt x y) : M.R n (M.belowSet n x) (M.belowSet n y) :=
  M.pilot.ordered _ _ (M.ordered l)

theorem below_up (n : Nat) (x : M.arith.X) :
    M.liftTo n (M.belowSet n x) = M.belowSet (n+1) x :=
  M.pilot.up_slice (M.lower_room n x)

theorem J_low (l : n+1 < M.extra+6) (h : le x v) (k : lt (S v) y) :
    M.J (M.code x y) l (M.belowSet n v) = M.belowSet (n+1) (S v) :=
  M.J_slice _ l _ _ (M.moves h k)

theorem J_last (h : le x v) :
    M.J (M.code x (S v)) (by omega : 0+1<M.extra+6) (M.belowSet 0 v) = M.pilot.whole 0 := by
  rw [← M.pilot.whole_eq]
  exact M.J_slice _ _ _ _ (M.leaves h)

theorem J_still (l : n+1 < M.extra+6) (h : lt x y) {z : M.N n}
    (k : M.R n z (M.belowSet n x)) : M.J (M.code x y) l z = M.liftTo n z := by
  obtain ⟨a,w,t,rfl⟩ := (M.pilot.sliced (M.lower_room n x) _).mp k
  rw [M.J_at _ _ w,M.ascend _ w]
  exact congrArg _ (Subtype.ext (M.still h t))

end Model

end ArrayRows

end
end YarnI3
