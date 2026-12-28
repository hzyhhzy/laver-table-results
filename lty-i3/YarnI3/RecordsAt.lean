import YarnI3.Every

/-! A joint parameter for the guarded formula and the reading. It
remembers their shared origin via a side condition, not the identity
of any particular code in the label space. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

abbrev Review (P : Domain H) := (Input P).prod (Triple H)
abbrev view₁ (P : Domain H) := (Input P).first (Triple H)
abbrev view₂ (P : Domain H) := (Input P).second (Triple H)

namespace Focus
variable {a : Seed F i} (h : Focus a U T x y)

def fields (h : Focus a U T x y) : (Review P W).α :=
  ((a.args (T 0),move a.R (U 0) (T 0) x,y),
   a.record h.now.fits,prolong i (U 0) (T 0) x,y)

theorem fields_ok : (Review P W).ok i (T 0) h.fields :=
  ⟨h.valid,a.record_ok _,h.first_ok,h.second⟩

include h in
theorem lifted (g : D.go (T W.h) < W.cap j) (l : D.go a.r < W.cap j) :
    Focus (a.lift D l) (D.go ∘ U) (D.go ∘ T)
      (move D (U 0) (D.go (U 0)) x) (move D (T 0) (D.go (T 0)) y) := by
  have s := Slot.arrive (D.take g (Scene.below h.edge.right (Nat.zero_le _)))
  have u := D.take s.low (Nat.le_of_lt h.edge.gap)
  have t := Slot.arrive (D.take u (Scene.below h.edge.left (Nat.zero_le _)))
  refine ⟨h.prior.lift D u l,carry_edge D h.edge g,h.sync.image D,
    h.first.extend t,h.second.extend s,?_,?_⟩
  · rw [h.first.place t]
    exact (Cell.le_iff h.first.spot (a.fits_domain h.prior.fits) t).mpr h.small
  rw [h.second.place s]
  exact (Cell.below_iff h.second.spot (a.fits_cell h.now.fits) s).mpr h.lower

theorem image (g : D.go (T W.h) < W.cap j) (l : D.go a.r < W.cap j) :
    (Review P W).move D (T 0) (D.go (T 0)) h.fields = (h.lifted g l).fields := by
  have s := Slot.arrive (D.take g (Scene.below h.edge.right (Nat.zero_le _)))
  have u := Slot.arrive (D.take s.low (edge_slot h.edge).inc)
  have w := Slot.extend (D.mono (edge_slot h.edge).inc) s.room
  exact Prod.ext (Prod.ext (a.args_move h.now.fits s l)
    (Prod.ext (slide h.first h.route s u (lifted_slot h.route s.low)) rfl))
    (Prod.ext (a.record_move h.now.fits s)
      (Prod.ext ((before h.first (edge_slot h.edge) s).trans (after h.first u w).symm) rfl))

theorem prolong_fields (e : Ray.Edge (W.cap i) W.h T V) (s : Sync a.R T V) :
    (Review P W).move (Route.refl i) (T 0) (V 0) h.fields = (h.later e s).fields := by
  have k := edge_slot e
  have u := edge_slot h.edge
  have p := (h.later e s).route
  exact Prod.ext (Prod.ext (a.args_ext h.now.fits k)
    (Prod.ext ((after h.first h.route k).trans (before h.first u p).symm) rfl))
    (Prod.ext (a.record_ext h.now.fits (h.now.late e).fits k.inc) rfl)

end Focus

namespace Clause
variable (F : Clause P)

def frame : LocalCondition (Review P) where
  holds := fun {W} i T v => ∃ (a : Seed F i) (U : Col) (x y : Label W)
      (h : Focus a U T x y), v = h.fields
  image := by
    rintro W i j D T x used _ ⟨a,U,p,q,h,rfl⟩ l
    have e := a.fits_slot h.now.fits (Slot.arrive (D.take l
      (Scene.below used.column (Nat.zero_le _))))
    exact ⟨_,_,_,_,h.lifted l e,h.image l e⟩

end Clause

end
end YarnI3.Label
