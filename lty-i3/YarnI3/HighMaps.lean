import YarnI3.Steps

/-! All the rows act by elementary maps between adjacent set models, for ordinary (external) formula codes. -/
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

open F1PA.Labels LTF.B LTF.B.Fm
abbrev N := M.pilot.N
abbrev R := M.pilot.rel
abbrev liftTo := M.pilot.up
abbrev Bn := M.pilot.Bn
abbrev Ln := M.pilot.L

def nextLabel (f : NumArg (names H)) (l : n+1 < M.extra+6) (z : M.Ln n) : M.Ln (n+1) :=
  ⟨M.action f z.val,M.lift_upper f l z.property⟩

theorem map_labels (f : NumArg (names H)) (l : n+1 < M.extra+6) :
    RowModel.IsMap (M.Bn n) (M.Bn (n+1)) (M.nextLabel f l) :=
  (M.view f).transported (M.shifted l f)

def J (f : NumArg (names H)) (l : n+1 < M.extra+6) : M.N n → M.N (n+1) :=
  (M.pilot.row n).send (M.pilot.row (n+1)) (M.map_labels f l)

theorem J_at (f : NumArg (names H)) (l : n+1 < M.extra+6) {x : M.Ln n} (h : (M.Bn n).W x) :
    M.J f l ((M.pilot.row n).val x) = (M.pilot.row (n+1)).val (M.nextLabel f l x) :=
  (M.pilot.row n).sent (M.map_labels f l) _ h

theorem J_elem (f : NumArg (names H)) (l : n+1 < M.extra+6) (p : Fm) (s : Nat → M.N n) :
    Holds (M.R n) s p ↔ Holds (M.R (n+1)) (fun i => M.J f l (s i)) p :=
  (M.pilot.row n).elementary (M.map_labels f l) _ p s

theorem J_mem (f : NumArg (names H)) (l : n+1 < M.extra+6) (x y : M.N n) :
    M.R n x y ↔ M.R (n+1) (M.J f l x) (M.J f l y) :=
  (M.pilot.row n).sends_mem (M.map_labels f l) _ x y

theorem ascend (n : Nat) {x : M.Ln n} (h : (M.Bn n).W x) :
    M.liftTo n ((M.pilot.row n).val x) = (M.pilot.row (n+1)).val (M.pilot.incl n x) :=
  (M.pilot.row n).sent (M.pilot.step_inc n).elem _ h

theorem J_up (f : NumArg (names H)) (l : n+2 < M.extra+6) (x : M.N n) :
    M.J f l (M.liftTo n x) = M.liftTo (n+1) (M.J f (by omega : n+1 < M.extra+6) x) := by
  obtain ⟨a,g,rfl⟩ := (M.pilot.row n).represent x
  rw [M.ascend _ g,M.J_at _ _ g,M.J_at _ _ (((M.pilot.step_inc n).elem.well _).mp g),
      M.ascend _ (((M.map_labels f (by omega : n+1 < M.extra+6)).well _).mp g)]
  rfl

end Model

end ArrayRows

end
end YarnI3
