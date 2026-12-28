import YarnI3.Prior

/-! Comparison data at a synchronized pair of columns. Only the first
argument needs a representative at the preceding column. All relevant
cell depths are bounded by the first source coordinate. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

abbrev prolong (i : W.Ix) (u v : Nat) (x : Label W) := move (Route.refl i) u v x

theorem after (p : ok i u x) (s : Slot D u v) (t : Slot (Route.refl j) v w) :
    prolong j v w (move D u v x) = move D u w x :=
  (space H W).after (x := x) p s t

theorem before (p : ok i u x) (s : Slot (Route.refl i) u v) (t : Slot D v w) :
    move D v w (prolong i u v x) = move D u w x :=
  (space H W).before (x := x) p s t

theorem slide (p : ok i u x) (s : Slot L u v) (t : Slot D v w)
    {m} (a : Slot D u m) (e : Slot (D.raise L) m w) :
    move D v w (move L u v x) = move (D.raise L) m w (move D u m x) :=
  (space H W).slide (x := x) p s t a e

theorem stable (g : ok i u x) (s : Slot (Route.refl i) u v) :
    (prolong i u v x).cell = x.cell :=
  (g.place s).trans (Cell.stay g.spot s.source)

theorem moved (g : ok i u x) (s : Slot L u v) (h : L.Fixes u) :
    move L u v x = prolong i u v x := g.form.local_eq s h

theorem free_below {c : Cell} (gc : Cell.ok W u c) (_e : Cell.ok W v x.cell)
    (r : x.cell.below c) : x.cell.depth ≤ u :=
  Nat.le_trans (Nat.le_of_lt (Cell.ordered gc r)) (Cell.depth_le gc)

structure Focus (a : Seed F i) (U T : Col) (x y : Label W) : Prop where
  prior : a.Prior U
  edge : Ray.Edge (W.cap i) W.h U T
  sync : Sync a.R U T
  first : ok i (U 0) x
  second : ok i (T 0) y
  small : x.cell.le a.d
  lower : y.cell.below a.c

namespace Focus
variable {a : Seed F i} (h : Focus a U T x y)
include h

theorem now : a.Prior T := h.prior.late h.edge
theorem width : F.width < W.h := h.prior.high
theorem route : Slot a.R (U 0) (T 0) := (h.sync.step h.edge h.prior.six).slot
theorem first_ok : ok i (T 0) (prolong i (U 0) (T 0) x) :=
  h.first.extend (edge_slot h.edge)
theorem second_ok : ok i (T 0) (move a.R (U 0) (T 0) x) := h.first.extend h.route

theorem domain : (move a.R (U 0) (T 0) x).cell.below a.c := by
  have q := (Cell.le_iff h.first.spot (a.fits_domain h.prior.fits) h.route).mpr h.small
  rw [h.first.place h.route]
  exact Cell.lower_le (Cell.valid (a.fits_domain h.prior.fits) h.route) q a.dc'

theorem first_depth : x.cell.depth ≤ a.O 0 :=
  free_below a.gc h.first.spot (Cell.lower_le a.gd h.small a.dc)
theorem next_depth : (move a.R (U 0) (T 0) x).cell.depth ≤ a.O 0 :=
  free_below a.gc h.second_ok.spot h.domain
theorem second_depth : y.cell.depth ≤ a.O 0 := free_below a.gc h.second.spot h.lower

theorem fits : a.eligible T (prolong i (U 0) (T 0) x) y :=
  ⟨h.first_ok,h.second,by rw [stable h.first (edge_slot h.edge)]; exact h.small,h.lower⟩

theorem valid : (Input P W).ok i (T 0)
    (a.args (T 0),move a.R (U 0) (T 0) x,y) :=
  ⟨a.args_ok h.now.fits,h.second_ok,h.second⟩

theorem later (e : Ray.Edge (W.cap i) W.h T V) (s : Sync a.R T V) :
    Focus a T V (prolong i (U 0) (T 0) x) (prolong i (T 0) (V 0) y) :=
  ⟨h.now,e,s,h.first_ok,h.second.extend (edge_slot e),h.fits.2.2.1,
    by rw [stable h.second (edge_slot e)]; exact h.lower⟩

end Focus

end
end YarnI3.Label
