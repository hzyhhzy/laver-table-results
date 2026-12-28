import YarnI3.ChartMeaning

/-! One set function on the full internal omega lists every adjacent graph, including graphs with nonstandard indices. -/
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

open F1PA.Sets
open F1PA.Labels.Cut

def Listed (n : Nat) (p : Obj M.u) :=
  M.base.Good (M.pilot.step (n+2)) p ∧
    ∃ i, (¬ M.base.zero.Lower i) ∧ ∃ z, M.directory.R i z ∧
    ∃ g, M.Exact n z g ∧ M.base.Ordered (M.pilot.step (n+2)) p i g

theorem listed_test (n : Nat) : Ambient.Testable (M.Listed n) := by
  apply M.base.ordinary
  unfold Listed
  apply Local.both (M.base.good_local (One.lit _) One.self)
  apply F1PA.Labels.Cut.Local.ex
  apply Local.both (.neg (.low (Up.prev (One.lit M.base.zero)) Up.here))
  apply F1PA.Labels.Cut.Local.ex
  apply Local.both (.tri (Up.prev (Up.prev (One.lit M.directory))) (Up.prev Up.here) Up.here)
  apply F1PA.Labels.Cut.Local.ex
  have t (x) := Up.prev (Up.prev (Up.prev (One.lit (M.pilot.step x))))
  exact .both (M.base.exact_local (t (n+2)) (t n) (t (n+1)) (Up.prev Up.here) Up.here)
    (M.base.ordered_local (t (n+2)) (Up.prev (Up.prev (Up.prev One.self))) (Up.prev (Up.prev Up.here)) Up.here)

theorem listed_iff (l : n ≤ M.extra+2) {p : Obj M.u} {v : M.N (n+2)} (t : M.Means p v) :
    M.Listed n p ↔ ∃ i, OP (M.R (n+2)) v (M.bar (n+2) i) (M.fullGraph n l (M.arg i)) := by
  constructor
  · rintro ⟨_,x,q,z,h,g,e,r⟩
    obtain ⟨i,rfl⟩ := (M.ground _).mp q
    obtain rfl := ((M.find_chart _ _).mp h).symm
    exact ⟨i,(t.op (M.numeral_name _ i) ((M.exact_chart l _ _).mp e)).mp r⟩
  rintro ⟨i,o⟩
  obtain ⟨g,k⟩ := M.pilot.name_for (M.fullGraph n l (M.arg i))
  exact ⟨t.good,_,(M.ground _).mpr ⟨i,rfl⟩,_,(M.find_chart i _).mpr rfl,g,
    (M.exact_chart l _ _).mpr k,(t.op (M.numeral_name _ i) k).mpr o⟩

abbrev raisedGraph (n : Nat) (l : n ≤ M.extra+2) (f : NumArg (names H)) :=
  M.liftTo (n+2) (M.fullGraph n l f)

theorem graph_family (l : n ≤ M.extra+2) :
    ∃ g, Maps (M.R (n+3)) g (M.world (n+3)).w (M.pilot.whole (n+2)) ∧
    ∀ i, F1PA.Sets.At (M.R (n+3)) g (M.bar (n+3) i) (M.raisedGraph n l (M.arg i)) := by
  obtain ⟨g,k⟩ := M.pilot.collect_names (n+2) (M.listed_test n) (fun _ h => h.1) (M.listed_iff l)
  have each (i) : F1PA.Sets.At (M.R (n+3)) g (M.bar (n+3) i) (M.raisedGraph n l (M.arg i)) := by
    obtain ⟨p,h⟩ := F1PA.Sets.ordered (M.pilot.pure (n+2)) (M.bar (n+2) i) (M.fullGraph n l (M.arg i))
    rw [← M.bar_up (n+2)]
    exact ⟨_,(k _).mpr ⟨_,⟨i,h⟩,rfl⟩,((M.includeOne (n+2)).op _ _ _).mp h⟩
  refine ⟨g,GraphList.maps (M.omega_exact (n+3)) (fun e => M.bar_inj e)
    (fun i => M.in_whole (n+2) _) ?_ each,each⟩
  intro p h
  obtain ⟨t,⟨i,d⟩,rfl⟩ := (k p).mp h
  refine ⟨i,?_⟩
  rw [← M.bar_up (n+2)]
  exact ((M.includeOne (n+2)).op _ _ _).mp d

end Model

end ArrayRows

end
end YarnI3
