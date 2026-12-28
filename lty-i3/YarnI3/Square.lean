import YarnI3.MoveLow

/-! The commutative square on the low rectangle follows from both chart theorems and preservation of the read relation. -/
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

open F1PA.Labels
def view (f : NumArg (names H)) : Ambient M.u :=
  ⟨covers_object H,f,M.base.zero,M.base.base⟩

theorem reads (f : NumArg (names H)) (z x y : Obj M.u) :
    z.R x y ↔ (M.action f z).R (M.action f x) (M.action f y) := by
  let V := M.view f
  let Γ : Cut.Slots Bool (Obj M.u) := fun p => V.h (p false) = p true
  let p (t : Obj M.u) (j : Bool) := if j then V.h t else t
  have g (t) : Γ (p t) := rfl
  exact V.mirror (.tri (g z) (g x) (g y)) false true (fun _ i => i)

theorem lift_lt {x y v : Obj M.u} {f : NumArg (names H)}
    (l : x.Lower y) (m : (M.action f y).Same v) : (M.action f x).Lower v :=
  (Obj.same_lower (Obj.same_rfl _) m).mp (((M.view f).lower _ _).mp l)

theorem lift_upper (f : NumArg (names H)) (h : n+1 < M.extra+6) {x : Obj M.u}
    (l : x.Lower (M.pilot.step n)) :
    (M.action f x).Lower (M.pilot.step (n+1)) := M.lift_lt l (M.shifted h f)

theorem low_le {x y : Obj M.u} (l : x.Lower y) : x.AtMost y :=
  M.u.mono l fun _ t => Or.inr t

variable {M} {f g h : NumArg (names H)}
theorem Raises.wide_square (s : M.Raises f g h) {x : Obj M.u} (l : x.Lower (M.pilot.step (M.extra+2))) :
    M.action h (M.action f x) = M.action f (M.action g x) := by
  have a := M.lift_upper f (by omega : M.extra+2+1<M.extra+6) l
  have b := M.lift_upper g (by omega : M.extra+2+1<M.extra+6) l
  have c := Obj.lower_trans b (M.pilot.grow (M.extra+3))
  have d := M.lift_upper f (by omega : M.extra+4+1<M.extra+6) c
  apply (s.chart (M.low_le a) d).mp
  apply (M.reads f _ _ _).mp
  exact (M.graph_table _ _ _).mpr ⟨M.low_le l,c,rfl⟩

theorem Raises.square (s : M.Raises f g h) {x : Obj M.u} (l : x.Lower (M.pilot.step 2)) :
    M.action h (M.action f x) = M.action f (M.action g x) := by
  apply s.wide_square
  have up (m : Nat) (e : 2 ≤ m) : x.Lower (M.pilot.step m) := by
    induction e with
    | refl => exact l
    | step _ ih => exact Obj.lower_trans ih (M.pilot.grow _)
  exact up _ (by omega)

end Model

end ArrayRows

end
end YarnI3
