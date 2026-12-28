import YarnI3.OpenPlot

/-! Interpreting the two stored tables uniformly on the arithmetic sort. The zeroth entry of the first one denotes the first upper cutoff. -/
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

abbrev Output (extra : Nat) (r : Run (names H)) :=
  Landing (equalityAt H extra) r.i r.n r.C r.R (Plot.chosen r)

structure Model (H : Periods) where
  extra : Nat
  u : Coordinated (names H)
  init : Plot.Meets (equalityAt H extra) u

namespace Model
variable (M : Model H)

theorem obtain_model (wf : WellFounded (yarn H).lt) (s : Universal.Rich H) :
    ∃ M : Model H, M.u.rapid.Verified := by
  obtain ⟨u,h,k⟩ := Plot.exist (equalityAt H 0) wf s
  exact ⟨⟨0,u,h⟩,k⟩

abbrev arith : Arithmetic (names H) := ⟨digits H,M.u.rapid⟩
abbrev base := ambient M.u
abbrev action := Obj.act (u := M.u) (covers_object H)
abbrev arg (n : M.arith.X) : NumArg (names H) :=
  (Argument.single (M.arith.rep n)).via (digits H).get

def tables (b : Bool) : Env M.u (table H) := by
  let g : Domain.Map (names H) (Table.space H) :=
    .comp ((Label.space H).second (Table.space H)) ((data H).second (objects H))
  refine ⟨(Argument.single (.initial (Plot.indexOf b))).via g,?_⟩
  apply M.u.mono M.init
  rintro r ⟨p⟩
  exact @p.good b

def entryAt (b : Bool) (q : NumArg (names H)) : Raw M.u :=
  ((M.tables b).pair (Env.numeral q)).via (Term.entry H)

theorem entry_value (b : Bool) (q : NumArg (names H)) (r : Run (names H)) :
    (M.entryAt b q).label r = (Plot.chosen r b).get (q.atRun r) :=
  congrArg ((Term.entry H).act r.W).fn ((M.tables b).at_pair (Env.numeral q) r)

theorem read (q : NumArg (names H)) (b : Bool) (r : Run (names H)) (p : Output M.extra r) :
    (graph H).Witness (r.row (q.atRun r)) r.U () (src (equalityAt H M.extra) p.path b)
      (dst (equalityAt H M.extra) p.path b (q.atRun r)) ((M.entryAt b q).label r) := by
  rw [M.entry_value]
  exact p.read (q.valid r) b

theorem place (b : Bool) (q : NumArg (names H)) :
    M.u.yes (fun r => ∀ p : Output M.extra r,
      (M.entryAt b q).point.place.atRun r = dst (equalityAt H M.extra) p.path b (q.atRun r)) := by
  apply M.u.mono (Obj.rep_eq (M.entryAt b q)).1
  intro r h p
  exact h.trans (M.read q b r p).place

end Model

theorem graph_sat (x y : Raw u) :
    u.Sat (graph H) true (Env.unit u).arg x.arg y.arg ↔ x.point = y.point := by
  let v := Env.unit u
  let z := v.pair (x.pair y)
  rw [graph,← v.clause]
  unfold graphTest
  rw [Env.equal _ (covers_object H)]
  have j := (v.last (x.pair y)).push (Term.fst _ _)
  have k := (v.last (x.pair y)).push (Term.snd _ _)
  have a := Env.eq_point.mpr (j.equiv.trans (x.first y).equiv)
  have b := Env.eq_point.mpr (k.equiv.trans (x.last y).equiv)
  rw [← Env.eq_point,← a,← b]
  rfl

end ArrayRows

end
end YarnI3
