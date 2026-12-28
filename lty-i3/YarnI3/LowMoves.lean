import YarnI3.Turn

/-! Low admissibility throughout the return walk. In particular the
unmoved extension is transported by Q acting on itself, and the J
entry crosses the one-position edge before the short final edge. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

structure Lit (i : W.Ix) (U : Col) (x : Label W) : Prop where
  good : ok i (U 0) x
  light : low i U x

namespace Lit

theorem along (p : Lit i U x) (s : Step D 1 U V) : Lit j V (move D (U 0) (V 0) x) :=
  ⟨p.good.extend s.slot,low_send p.good s p.light⟩

theorem via {n} (p : Lit i U x) (e : Ray.Edge (W.cap i) n U V) (l : 1 ≤ n) :
    Lit i V (prolong i (U 0) (V 0) x) :=
  ⟨p.good.extend (edge_slot e),pass_low p.good e l p.light⟩

theorem pair (p : Lit i U x) (q : Lit i U y) : Ready i U (x,y) :=
  ⟨p.good,q.good,p.light,q.light⟩

end Lit

namespace Turn
variable {a : Seed F i} (r : Turn a T)

abbrev byQ (x : Label W) := move r.Q (T 0) (r.A 0) x
abbrev byI (x : Label W) := move r.I (T 0) (r.A 0) x
abbrev byJ (x : Label W) := move r.J (T 0) (r.C 0) x
abbrev byZ (x : Label W) := move r.Z (r.A 0) (r.B 0) x
abbrev same (x : Label W) := prolong i (T 0) (r.A 0) x
abbrev finish (x : Label W) := prolong i (r.A 0) (r.B 0) x
abbrev through (x : Label W) := prolong i (r.C 0) (r.B 0) (r.byJ x)

theorem eb : Slot (Route.refl i) (r.C 0) (r.B 0) :=
  Slot.extend (Nat.le_trans (edge_slot r.middle_edge).inc (edge_slot r.image).inc) r.i_cross.room

theorem one (F : Clause P) : 1 ≤ F.width := Nat.le_trans (by decide : 1 ≤ 2) (two F)

theorem litQ (p : Lit i T x) : Lit i r.A (r.byQ x) := p.along r.q_step
theorem litI (p : Lit i T x) : Lit i r.A (r.byI x) := p.along (r.i_step.short (one F))
theorem litJ (p : Lit i T x) : Lit i r.C (r.byJ x) := p.along (r.j_step.short (one F))
theorem litE (p : Lit i T x) : Lit i r.A (r.same x) := by
  have e := p.along r.self_step
  rwa [moved p.good r.self_step.slot r.self_fix] at e
theorem litZ (p : Lit i r.A x) : Lit i r.B (r.byZ x) := p.along (r.z_step.short (one F))
theorem litF (p : Lit i r.A x) : Lit i r.B (r.finish x) := p.via r.image (one F)
theorem litThrough (p : Lit i T x) : Lit i r.B (r.through x) := by
  have l := (r.litJ p).via r.middle_edge (Nat.le_refl _)
  have e := r.litF l
  have h : r.finish (prolong i (r.C 0) (r.A 0) (r.byJ x)) = r.through x :=
    Label.before (r.litJ p).good (edge_slot r.middle_edge) (edge_slot r.image)
  rwa [h] at e

theorem q_cmp (p : Lit i T x) (l : x.cell.depth ≤ a.c.cut) :
    Pre i (r.A 0) (r.byQ x) (r.same x) :=
  restrict_cell p.good r.q_step.slot r.fix (Nat.le_trans l (Nat.le_of_lt a.cut))

theorem i_cmp (p : Lit i T x) (l : x.cell.depth ≤ a.c.cut) :
    Pre i (r.A 0) (r.byI x) (r.same x) :=
  restrict_cell p.good r.i_step.slot r.i_cut l

theorem finish_cmp (p : Lit i r.A x) (q : Lit i r.A y) (g : Pre i (r.A 0) x y) :
    Pre i (r.B 0) (r.finish x) (r.finish y) :=
  g.extend p.good q.good (edge_slot r.image)

theorem z_cmp (p : Lit i r.A x) (q : Lit i r.A y) (g : Pre i (r.A 0) x y) :
    Pre i (r.B 0) (r.byZ x) (r.byZ y) :=
  g.extend p.good q.good r.z_step.slot

theorem slide_i (p : Lit i T x) : r.byZ (r.byI x) = move r.I (r.C 0) (r.B 0) (r.byJ x) :=
  (slide p.good r.j_step.slot r.i_cross r.i_step.slot r.z_step.slot).symm

theorem third (p : Lit i T x) (l : (r.byJ x).cell.depth ≤ a.c.cut) :
    Pre i (r.B 0) (r.byZ (r.byI x)) (r.through x) := by
  rw [r.slide_i p]
  exact restrict_cell (r.litJ p).good r.i_cross r.i_cut l

end Turn

end
end YarnI3.Label
