import YarnI3.ShiftedChart

/-! Equation (13) on the transported rectangle, with no range hypothesis on the first coordinate. -/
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

variable {M} {f g h : NumArg (names H)}

theorem Raises.chart (s : M.Raises f g h) {x y : Obj M.u}
    (l : x.AtMost (M.pilot.step (M.extra+3))) (k : y.Lower (M.pilot.step (M.extra+5))) :
    (M.action f (M.chart g).point).R x y ↔ M.action h x = y := by
  let w := Obj.image (covers_object H) f (M.chart g)
  let a := Obj.image (covers_object H) h x.rep
  have t := Obj.image_link (covers_object H) f (M.chart g)
  have p := Obj.image_link (covers_object H) h x.rep
  have r : (M.action f (M.chart g).point).R x y ↔ w.R x.rep y.rep := by
    rw [action,Obj.act_point]
    exact (Obj.rep_eq w).read (Env.Equiv.refl _) (Env.Equiv.refl _)
  have e : M.u.Sat (graph H) true (Env.unit M.u).arg a.arg y.rep.arg ↔
      M.action h x = y := by rw [graph_sat,Obj.point_rep]; rfl
  rw [r,← e]
  have base : M.u.test (Env.unit M.u).arg (graph H).active := (Env.unit M.u).good
  exact ⟨fun q => Classical.byContradiction fun no =>
      s.consistent (b := false) t l k p
        ((M.u.sat_neg (F := graph H) base a.full y.rep.full true).mpr no) q,
    fun q => Classical.byContradiction fun no =>
      s.consistent (b := true) t l k p q ((M.u.read_neg w.full x.rep.full y.rep.full true).mpr no)⟩

end Model

end ArrayRows

end
end YarnI3
