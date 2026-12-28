import YarnI3.UpperTower

/-! Equation (12) on the entire allowed rectangle. The clause tests ordinary label equality, including substitutivity in all three places. -/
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

variable (q : NumArg (names H))

def chart := M.entryAt true q

theorem on_chart : M.u.records (graph H) q (Env.unit M.u).arg
    (M.pilot.step (M.extra+2)).place (M.pilot.step (M.extra+4)).place (M.chart q).arg := by
  apply M.u.mono (M.u.and M.init (M.u.and (M.at_step (by omega : M.extra+2 < M.extra+6))
    (M.at_step (by omega : M.extra+4 < M.extra+6))))
  rintro r ⟨⟨p⟩,g,h⟩
  rw [g p,h p]
  exact M.read q true r p

theorem chart_at : M.AtBand (M.chart q).point (M.extra+4) := M.place true q

theorem graph_table (x y : Obj M.u) :
    (M.chart q).point.R x y ↔ x.AtMost (M.pilot.step (M.extra+2)) ∧
      y.Lower (M.pilot.step (M.extra+4)) ∧ M.action q x = y := by
  let a := Obj.image (covers_object H) q x.rep
  have k := (M.on_chart q).reading (Obj.image_link (covers_object H) q x.rep)
    x.rep.full a.full y.rep.full
  have e : (M.chart q).point.R x y ↔ (M.chart q).R x.rep y.rep :=
    (Obj.rep_eq _).read (Env.Equiv.refl _) (Env.Equiv.refl _)
  exact e.trans (k.trans (and_congr_right fun _ => and_congr_right fun _ =>
    (graph_sat a y.rep).trans (by rw [Obj.point_rep]; rfl)))

end Model

end ArrayRows

end
end YarnI3
