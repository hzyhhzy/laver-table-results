import YarnI3.FixedCodes

/-! Section 22. The internal elementary embedding test follows for a set representing the restriction of a row. Assignments may be nonstandard in length. -/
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
structure Graph (f : NumArg (names H)) (l : n+1 < M.extra+6) (V : M.N n) (G : M.N (n+1)) : Prop where
  maps : Maps (M.R (n+1)) G (M.liftTo n V) (M.J f l V)
  hit : ∀ x, M.R n x V → At (M.R (n+1)) G (M.liftTo n x) (M.J f l x)

variable {M} {f : NumArg (names H)} {l : n+1 < M.extra+6}
    {V i L a d : M.N n} {G : M.N (n+1)}

theorem Graph.assignment (g : M.Graph f l V G) (h : NatSet (M.R n) i) (m : Maps (M.R n) a i V) :
    Maps (M.R (n+1)) (M.J f l a) (M.liftTo n i) (M.J f l V) ∧
      Transport (M.R (n+1)) G (M.liftTo n i) (M.liftTo n a) (M.J f l a) := by
  constructor
  · rw [← M.J_number f l h]
    exact ((M.mover f l).maps _ _ _).mp m
  intro j hj
  obtain ⟨b,t,rfl⟩ := M.under_old hj
  obtain ⟨x,r⟩ := m.1.get t
  have e : At (M.R (n+1)) (M.J f l a) (M.J f l b) (M.J f l x) :=
    ((M.mover f l).atPair _ _ _).mp r
  rw [M.J_subnumber f l h t] at e
  exact ⟨_,_,((M.includeOne n).atPair _ _ _).mp r,e,g.hit x (m.2 _ _ r)⟩

theorem Protected.agree (p : M.Protected f l) (h : NatSet (M.R n) i) (k : Lang (M.R n) i L)
    (d a : M.N n) {q : M.N (n+1)} (w : M.R (n+1) q (M.liftTo n L)) :
    At (M.R (n+1)) (M.liftTo n d) q (M.liftTo n a) ↔
      At (M.R (n+1)) (M.J f l d) q (M.J f l a) := by
  obtain ⟨b,t,rfl⟩ := M.under_old w
  have v : At (M.R (n+1)) (M.liftTo n d) (M.liftTo n b) (M.liftTo n a) ↔
      At (M.R (n+1)) (M.J f l d) (M.J f l b) (M.J f l a) :=
    ((M.includeOne n).atPair d b a).symm.trans ((M.mover f l).atPair _ _ _)
  rwa [p.formula M h k t] at v

theorem Graph.elementary (g : M.Graph f l V G) (p : M.Protected f l) :
    Elem (M.R (n+1)) G (M.liftTo n V) (M.J f l V) := by
  refine ⟨g.maps,?_⟩
  intro t h
  obtain ⟨i,a,rfl⟩ := M.old_nat h
  obtain ⟨L,k⟩ := M.language n _ a
  obtain ⟨d,s⟩ := M.truth_exists a k V
  have v : Table (M.R (n+1)) (M.J f l i) (M.J f l V) (M.J f l L) (M.J f l d) :=
    ((M.mover f l).table _ _ _ _).mp s
  rw [M.J_number f l a,M.J_lang f l a k] at v
  refine ⟨M.liftTo n L,M.liftTo n d,M.J f l d,((M.includeOne n).lang _ _).mp k,
    ((M.includeOne n).table _ _ _ _).mp s,v,?_⟩
  intro b q
  obtain ⟨u,y,rfl⟩ := M.old_assignment q
  obtain ⟨r,e⟩ := g.assignment a y
  exact ⟨_,r,e,fun _ z => p.agree a k _ _ z⟩

end Model

end ArrayRows

end
end YarnI3
