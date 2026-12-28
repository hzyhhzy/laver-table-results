import YarnI3.LaterCompare

/-! The shifted equality chart is a record of application with both cutoff parameters shifted. Only the finite representative equation is assumed. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

variable (f g h : NumArg (names H))

def Raises := M.u.yes (fun r => (r.row (f.atRun r)).raise (r.row (g.atRun r)) = r.row (h.atRun r))

variable {M f g h}

theorem Raises.stored (s : M.Raises f g h) {w : Raw M.u} (t : (M.chart g).Linked f w) :
    M.u.yes (fun r => (graph H).Witness (r.row (h.atRun r)) (r.C 2) ()
      ((M.pilot.step (M.extra+3)).place.atRun r) ((M.pilot.step (M.extra+5)).place.atRun r)
      (prolong r.i (r.U 0) (r.C 2 0) (w.label r))) := by
  apply M.u.mono (M.u.and M.init (M.u.and (M.u.long 2) (M.u.and s
    (M.u.and t (M.u.and (M.at_step (by omega : M.extra+3 < M.extra+6)) (M.at_step (by omega : M.extra+5 < M.extra+6)))))))
  rintro r ⟨⟨p⟩,l,e,k,a,b⟩
  have z := Shift.extended (G := equalityAt H M.extra) r.o.block r.ready l (f.valid r)
    (M.read g true r p) k (w.valid r)
  have j : r.row (f.atRun r) = (book p.i).row p.path (f.atRun r) := p.row _
  have up (v : Nat) (d : v+1 < M.extra+6) :
      (upper p.path v).map (r.row (f.atRun r)) = upper p.path (v+1) := by
    rw [j]
    exact p.room.advance (f.valid r) d
  change (graph H).Witness ((r.row (f.atRun r)).raise (r.row (g.atRun r))) (r.C 2) ()
    ((upper p.path (M.extra+2)).map (r.row (f.atRun r))) ((upper p.path (M.extra+4)).map (r.row (f.atRun r))) _ at z
  rw [e,up (M.extra+2) (by omega),up (M.extra+4) (by omega)] at z
  rw [a p,b p]
  exact z

theorem Raises.consistent (s : M.Raises f g h) {w : Raw M.u} (t : (M.chart g).Linked f w)
    {x x' y : Raw M.u} (l : x.AtMost (M.pilot.step (M.extra+3)).rep) (k : y.Lower (M.pilot.step (M.extra+5)).rep)
    (p : x.Linked h x') (yes : M.u.Sat (graph H) b (Env.unit M.u).arg x'.arg y.arg)
    (no : M.u.Reads (!b) w.arg x.arg y.arg) : False := by
  obtain ⟨r,d,z,a,c,g₁,g₂,q,v,u⟩ := M.u.get (M.u.and (M.u.long ((graph H).length+3))
    (M.u.and (s.stored t) (M.u.and x.full (M.u.and y.full (M.u.and l (M.u.and k
      (M.u.and p (M.u.and yes no))))))))
  exact Shift.compare (G := equalityAt H M.extra) r.o.block r.ready r.o.high r.o.wide d
    (h.valid r) z (x.valid r) (y.valid r) (w.valid r) (x'.valid r) a c g₁ g₂ q v u

end Model

end ArrayRows

end
end YarnI3
