import YarnI3.ClassPairs

/-! A chart and any transported chart can be used on the indicated rectangle. The test selects exactly the classes of ordered pairs in the graph. -/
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
variable {x y z : Obj M.u} {a b : M.N n} {f g h : NumArg (names H)}
abbrev Means {n} (x : Obj M.u) (a : M.N n) := M.pilot.Denotes x a

theorem J_named (q : NumArg (names H)) (l : n+1 < M.extra+6) (t : M.Means x a) :
    M.Means (M.action q x) (M.J q l a) := by
  obtain ⟨v,rfl,w,rfl⟩ := t
  exact ⟨M.nextLabel q l v,rfl,((M.map_labels q l).well _).mp w,(M.J_at q l w).symm⟩

theorem grow_to (l : n ≤ m) (p : x.Lower (M.pilot.step n)) :
    x.Lower (M.pilot.step m) := by
  induction l with
  | refl => exact p
  | step t ih => exact Obj.lower_trans ih (M.pilot.grow _)

theorem le_step (l : n ≤ m) (p : x.Lower (M.pilot.step n)) :
    x.AtMost (M.pilot.step m) := M.u.mono (M.grow_to l p) fun _ q => Or.inr q

def Displays (n : Nat) (z : Obj M.u) (q : NumArg (names H)) :=
  ∀ {x y : Obj M.u}, x.Lower (M.pilot.step n) → y.Lower (M.pilot.step (n+1)) →
    (z.R x y ↔ M.action q x = y)

theorem displays (l : n ≤ M.extra+2) (q : NumArg (names H)) : M.Displays n (M.chart q).point q := by
  intro x y a b
  rw [M.graph_table]
  exact ⟨fun h => h.2.2,fun t => ⟨M.le_step l a,M.grow_to (by omega) b,t⟩⟩

theorem displays_next (l : n ≤ M.extra+2) (r : M.Raises f g h) :
    M.Displays (n+1) (M.action f (M.chart g).point) h :=
  fun a b => r.chart (M.le_step (by omega) a) (M.grow_to (by omega) b)

def RecordsPair (c d z p : Obj M.u) :=
  M.base.Good c p ∧ ∃ x, M.base.Good d x ∧ ∃ y, M.base.Good c y ∧
    z.R x y ∧ M.base.Ordered c p x y

open F1PA.Labels.Cut

theorem records_test (c d z : Obj M.u) : Ambient.Testable (M.RecordsPair c d z) := by
  apply M.base.ordinary
  unfold RecordsPair
  apply F1PA.Labels.Cut.Local.both (M.base.good_local (One.lit _) One.self)
  apply F1PA.Labels.Cut.Local.ex
  apply F1PA.Labels.Cut.Local.both (M.base.good_local (Up.prev (One.lit _)) Up.here)
  apply F1PA.Labels.Cut.Local.ex
  exact .both (M.base.good_local (Up.prev (Up.prev (One.lit c))) Up.here)
    (.both (.tri (Up.prev (Up.prev (One.lit z))) (Up.prev Up.here) Up.here)
      (M.base.ordered_local (Up.prev (Up.prev (One.lit c))) (Up.prev (Up.prev One.self))
        (Up.prev Up.here) Up.here))

theorem records_pair (l : n+1 < M.extra+6) (r : M.Displays n z f)
    {p : Obj M.u} {d : M.N (n+1)} (t : M.Means p d) :
    M.RecordsPair (M.pilot.step (n+1)) (M.pilot.step n) z p ↔
    ∃ a, OP (M.R (n+1)) d (M.liftTo n a) (M.J f l a) := by
  unfold RecordsPair
  rw [and_iff_right t.good]
  apply M.pilot.ex_good
  intro x a g
  have k := M.J_named f l g
  constructor
  · rintro ⟨y,b,h,e⟩
    obtain rfl := (r g.lower b.1).mp h
    exact (t.op g.raise k).mp e
  intro h
  exact ⟨_,k.good,(r g.lower k.lower).mpr rfl,(t.op g.raise k).mpr h⟩

end Model

end ArrayRows

end
end YarnI3
