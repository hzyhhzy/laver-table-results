import YarnI3.GraphList

/-! Full adjacent graphs as actual sets, collected from the chart on all representatives in the old cut. -/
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
variable {z : Obj M.u} {f : NumArg (names H)}

abbrev origin (n : Nat) := M.liftTo (n+1) (M.pilot.whole n)
abbrev twice (n : Nat) (x : M.N n) := M.liftTo (n+1) (M.liftTo n x)
abbrev carried (q : NumArg (names H)) (l : n+1 < M.extra+6) (x : M.N n) :=
  M.liftTo (n+1) (M.J q l x)

theorem origin_iff (n : Nat) (x : M.N (n+2)) :
    M.R (n+2) x (M.origin n) ↔ ∃ a, M.twice n a = x := by
  constructor
  · intro h
    obtain ⟨b,k,rfl⟩ := M.under_old h
    obtain ⟨a,rfl⟩ := (M.pilot.image n _).mp k
    exact ⟨a,rfl⟩
  rintro ⟨a,rfl⟩
  exact ((M.includeOne (n+1)).mem _ _).mp ((M.pilot.image _ _).mpr ⟨_,rfl⟩)

structure Full (f : NumArg (names H)) (l : n+1 < M.extra+6) (g : M.N (n+2)) : Prop where
  maps : Maps (M.R (n+2)) g (M.origin n) (M.pilot.whole (n+1))
  hit : ∀ a, At (M.R (n+2)) g (M.twice n a) (M.carried f l a)

theorem full_of_display (l : n+1 < M.extra+6) (r : M.Displays n z f) :
    ∃ g, M.Full f l g := by
  obtain ⟨g,k⟩ := M.pilot.collect_names (n+1)
    (M.records_test (M.pilot.step (n+1)) (M.pilot.step n) z)
    (fun _ q => q.1) (M.records_pair l r)
  have each (a) : At (M.R (n+2)) g (M.twice n a) (M.carried f l a) := by
    obtain ⟨p,h⟩ := F1PA.Sets.ordered (M.pilot.pure (n+1)) (M.liftTo n a) (M.J f l a)
    exact ⟨_,(k _).mpr ⟨_,⟨a,h⟩,rfl⟩,((M.includeOne (n+1)).op _ _ _).mp h⟩
  refine ⟨g,GraphList.maps (M.origin_iff n) (fun e => M.up_one (M.up_one e))
    (fun a => (M.pilot.image _ _).mpr ⟨_,rfl⟩) ?_ each,each⟩
  intro p h
  obtain ⟨t,⟨a,d⟩,rfl⟩ := (k p).mp h
  exact ⟨a,((M.includeOne (n+1)).op _ _ _).mp d⟩

def fullGraph (n : Nat) (l : n ≤ M.extra+2) (f : NumArg (names H)) :=
  (M.full_of_display (by omega : n+1 < M.extra+6) (M.displays l f)).choose

theorem full (l : n ≤ M.extra+2) (f : NumArg (names H)) :
    M.Full f (by omega : n+1 < M.extra+6) (M.fullGraph n l f) :=
  (M.full_of_display (by omega : n+1 < M.extra+6) (M.displays l f)).choose_spec

variable {M} {l : n+1 < M.extra+6} {g : M.N (n+2)}

theorem Full.graph (h : M.Full f l g) (k : n+2 < M.extra+6) :
    M.Graph f k (M.pilot.whole n) g := by
  constructor
  · rw [M.J_whole f k]
    exact h.maps
  intro x t
  obtain ⟨a,rfl⟩ := (M.pilot.image _ _).mp t
  rw [M.J_up f k]
  exact h.hit a

theorem Full.elementary (h : M.Full f l g) (k : n+2 < M.extra+6) (p : M.Protected f k) :
    Elem (M.R (n+2)) g (M.origin n) (M.pilot.whole (n+1)) := by
  have e := (h.graph k).elementary p
  rw [M.J_whole f k] at e
  exact e

end Model

end ArrayRows

end
end YarnI3
