import YarnI3.Truncation

/-! Nested graphs agree on the entire smaller domain. The graph equation remains true after restriction to an arbitrary internal subset of the first universe. -/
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
variable {f a b : NumArg (names H)}

theorem in_whole (n : Nat) (x : M.N n) : M.R (n+1) (M.liftTo n x) (M.pilot.whole n) :=
  (M.pilot.image n _).mpr ⟨x,rfl⟩

theorem up_maps (n : Nat) {v x y : M.N n} (r : Maps (M.R n) v x y) :
    Maps (M.R (n+1)) (M.liftTo n v) (M.liftTo n x) (M.liftTo n y) :=
  ((M.includeOne n).maps _ _ _).mp r

theorem up_atPair (n : Nat) {v x y : M.N n} (r : At (M.R n) v x y) :
    At (M.R (n+1)) (M.liftTo n v) (M.liftTo n x) (M.liftTo n y) :=
  ((M.includeOne n).atPair _ _ _).mp r

theorem Full.nested {M : Model H} {l : n+1 < M.extra+6} {s : n+2 < M.extra+6}
    {v : M.N (n+2)} {w : M.N (n+3)} (h : M.Full f l v) (k : M.Full f s w) :
    Restricted (M.R (n+3)) w (M.liftTo (n+2) (M.origin n)) (M.liftTo (n+2) v) := by
  have g := (M.up_maps _ h.maps).1
  refine ⟨g,?_⟩
  intro x y t
  obtain ⟨u,d,rfl⟩ := M.under_old (g.dom t)
  obtain ⟨a,rfl⟩ := (M.origin_iff n _).mp d
  have p := k.hit (M.liftTo n a)
  have e := g.unique t (M.up_atPair _ (h.hit a))
  subst y
  unfold carried at p
  rw [M.J_up] at p
  exact p

theorem restricted_image (k : n ≤ M.extra+1) (s : M.Raises a f b)
    {D v : M.N (n+2)} (h : Restricted (M.R (n+2)) (M.fullGraph n (by omega) f) D v) :
    Restricted (M.R (n+3)) (M.fullGraph (n+1) (by omega) b)
      (M.J a (by omega : n+3 < M.extra+6) D) (M.J a (by omega : n+3 < M.extra+6) v) := by
  rw [← M.graph_application k s]
  exact ((M.mover a (by omega : n+3 < M.extra+6)).restriction _ _ _).mp h

theorem graph_on_subset (k : n ≤ M.extra+1) (s : M.Raises a f b)
    {D : M.N (n+2)} (u : Sub (M.R (n+2)) D (M.origin n)) :
    ∃ v, Restricted (M.R (n+2)) (M.fullGraph n (by omega) f) D v ∧
      Restricted (M.R (n+3)) (M.fullGraph (n+1) (by omega) b)
        (M.J a (by omega : n+3 < M.extra+6) D) (M.J a (by omega : n+3 < M.extra+6) v) := by
  obtain ⟨v,h⟩ := (M.full (by omega : n ≤ M.extra+2) f).maps.1.truncate (M.pilot.pure _) u
  exact ⟨_,h,M.restricted_image k s h⟩

end Model

end ArrayRows

end
end YarnI3
