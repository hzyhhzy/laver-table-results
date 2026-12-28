import YarnI3.ExactChart

/-! A chart determines a single extensional set even when the label representing the graph is varied. -/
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
variable {f : NumArg (names H)} {v : M.N (n+2)} {z g : Obj M.u}

abbrev Exact (n : Nat) :=
  M.base.ExactChart (M.pilot.step (n+2)) (M.pilot.step n) (M.pilot.step (n+1))

theorem exact_iff (l : n+1 < M.extra+6) (r : M.Displays n z f) (t : M.Means g v) :
    M.Exact n z g ↔ M.Full f l v := by
  constructor
  · rintro ⟨_,h,k⟩
    have each := tracked_hit l r t h
    refine ⟨GraphList.maps (M.origin_iff n) (fun e => M.up_one (M.up_one e))
      (fun a => (M.pilot.image _ _).mpr ⟨_,rfl⟩) ?_ each,each⟩
    intro p q
    obtain ⟨w,m⟩ := M.pilot.name_for p
    obtain ⟨x,hx,y,hy,e,d⟩ := k w m.good ((m.belongs t).mpr q)
    obtain ⟨a,u⟩ := (M.pilot.name_iff x).mp hx
    obtain rfl := (r hx.1 hy.1).mp e
    exact ⟨a,(m.op u.raise.raise (M.J_named f l u).raise).mp d⟩
  intro h
  refine ⟨t.good,h.tracks r t,?_⟩
  intro w hw hw'
  obtain ⟨p,m⟩ := (M.pilot.name_iff w).mp hw
  have q := (m.belongs t).mp hw'
  obtain ⟨x,hx,y,o⟩ := h.maps.1.1 p q
  obtain ⟨a,rfl⟩ := (M.origin_iff n _).mp hx
  obtain rfl := (h.maps.1.unique ⟨_,q,o⟩ (h.hit a)).symm
  obtain ⟨s,u⟩ := M.pilot.name_for a
  have e := M.J_named f l u
  exact ⟨_,u.good,_,e.good,(r u.lower e.lower).mpr rfl,(m.op u.raise.raise e.raise).mpr o⟩

theorem exact_chart (l : n ≤ M.extra+2) (f : NumArg (names H)) (g : Obj M.u) :
    M.Exact n (M.chart f).point g ↔ M.Means g (M.fullGraph n l f) := by
  constructor
  · intro h
    obtain ⟨v,t⟩ := (M.pilot.name_iff g).mp h.1
    have q := (M.exact_iff (by omega) (M.displays l f) t).mp h
    rw [← q.unique (M.full l f)]
    exact t
  intro t
  exact (M.exact_iff (by omega) (M.displays l f) t).mpr (M.full l f)

theorem numeral_name (n : Nat) (i : M.arith.X) : M.Means (M.betaN i) (M.bar n i) :=
  ⟨M.numeralLabel n i,rfl,M.numerals_well n i,rfl⟩

end Model

end ArrayRows

end
end YarnI3
