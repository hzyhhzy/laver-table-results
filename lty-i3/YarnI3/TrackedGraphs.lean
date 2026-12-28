import YarnI3.Tracks

/-! Evaluation on the full old set domain has exactly the ordinary meaning needed to move the chart. Extensionality identifies the resulting graph. -/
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
section
variable {M} {l : n+1 < M.extra+6} {f : NumArg (names H)} {v w : M.N (n+2)}
  {z g : Obj M.u}

theorem Full.sub (h : M.Full f l v) (s : M.Full f l w) : Sub (M.R (n+2)) v w := by
  intro p k
  obtain ⟨x,r,y,t⟩ := h.maps.1.1 _ k
  obtain ⟨a,rfl⟩ := (M.origin_iff _ x).mp r
  have e := h.maps.1.unique ⟨_,k,t⟩ (h.hit a)
  subst y
  exact (t.entry (M.pilot.pure _) _).mpr (s.hit a)

theorem Full.unique (h : M.Full f l v) (s : M.Full f l w) : v = w :=
  F1PA.Sets.ext (M.pilot.pure _) fun p => ⟨h.sub s p,s.sub h p⟩

abbrev Tracks (M : Model H) (n : Nat) :=
  M.base.Tracks (M.pilot.step (n+2)) (M.pilot.step n) (M.pilot.step (n+1))

theorem Full.tracks (h : M.Full f l v) (r : M.Displays n z f) (t : M.Means g v) :
    M.Tracks n z g := by
  intro x p
  obtain ⟨a,d⟩ := (M.pilot.name_iff _).mp p
  have k := M.J_named f l d
  exact ⟨_,k.good,(r d.lower k.lower).mpr rfl,(t.eval d.raise.raise k.raise).mpr (h.hit a)⟩

theorem tracked_hit (l : n+1 < M.extra+6) (r : M.Displays n z f) (t : M.Means g v)
    (h : M.Tracks n z g) (a : M.N n) :
    At (M.R (n+2)) v (M.twice n a) (M.carried f l a) := by
  obtain ⟨x,d⟩ := M.pilot.name_for a
  obtain ⟨y,k,m,b⟩ := h x d.good
  obtain rfl := (r d.lower k.1).mp m
  exact (t.eval d.raise.raise (M.J_named f l d).raise).mp b

theorem Full.transported {a b : NumArg (names H)} (h : M.Full f l v)
    (k : n ≤ M.extra+2) (s : M.Raises a f b) :
    M.Full b (by omega : n+2 < M.extra+6) (M.J a (by omega : n+3 < M.extra+6) v) := by
  have e : n+3 < M.extra+6 := by omega
  obtain ⟨g,t⟩ := M.pilot.name_for v
  have d : (M.view a).Tracks (M.pilot.step (n+2)) (M.pilot.step n)
      (M.pilot.step (n+1)) (M.chart f).point g := h.tracks (M.displays k f) t
  have u := (M.view a).tracks_move d (M.shifted e a) (M.shifted l a)
    (M.shifted (by omega : n+2 < M.extra+6) a)
  refine ⟨?_,tracked_hit _ (M.displays_next k s) (M.J_named a e t) u⟩
  have p : Maps (M.R (n+3)) (M.J a e v) (M.J a e (M.origin n))
      (M.J a e (M.pilot.whole (n+1))) := ((M.mover a e).maps _ _ _).mp h.maps
  unfold origin at p
  rw [M.J_up a e,M.J_whole,M.J_whole] at p
  exact p

end

theorem graph_application {f a b : NumArg (names H)}
    (k : n ≤ M.extra+1) (s : M.Raises a f b) :
    M.J a (by omega : n+3 < M.extra+6) (M.fullGraph n (by omega) f) =
      M.fullGraph (n+1) (by omega) b :=
  ((M.full (by omega : n ≤ M.extra+2) f).transported (by omega) s).unique (M.full _ b)

end Model

end ArrayRows

end
end YarnI3
