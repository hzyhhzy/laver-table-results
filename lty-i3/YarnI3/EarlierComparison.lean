import YarnI3.Focus

/-! The first comparison of Section 14. The first argument crosses
the synchronizing row; the second only changes its storage time. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

theorem restrict_cell (g : ok i u x) (s : Slot L u v) {r}
    (e : L.Fixes r) (h : x.cell.depth ≤ r) : Pre i v (move L u v x) (prolong i u v x) :=
  pre_fix g s fun n l => e n (Nat.lt_of_lt_of_le l h)

theorem onset (g : ok i u x) (s : Slot L u v) {r}
    (e : L.Fixes r) (h : x.cell.depth ≤ r) :
    (move L u v x).cell = x.cell :=
  (restrict_cell g s e h).same.trans (stable g (Slot.extend s.inc s.room))

theorem extend_pair {m} {a d : Duo W} (l : cmp i u a d) (g : (Pair H W).ok i u a)
    (h : (Pair H W).ok i u d) (s : Slot D u m) :
    cmp j m (push D u m a) (push D u m d) := cmp.extend l g h s

theorem lifted_slot (s : Slot L u v) (q : D.go v < W.cap j) :
    Slot (D.raise L) (D.go u) (D.go v) :=
  ⟨by rw [D.raise_go]; exact D.mono s.reach,q⟩

theorem shorten_slot (s : Slot D u v) (p : w ≤ u) : Slot D w (D.go u) :=
  ⟨D.mono p,s.low⟩

namespace Focus
variable {a : Seed F i} (h : Focus a U T x y)
include h

theorem first_half (g : Q.go (T 0) < W.cap i) (f : Q.Fixes (a.O 0))
    (s : Slot (Route.refl i) (T 0) (Q.go (a.O 0)))
    (l : Q.go a.r < W.cap i) :
    Pre i (Q.go (T 0)) (move Q (T 0) (Q.go (T 0)) (move a.R (U 0) (T 0) x))
      (prolong i ((a.lift Q l).next 0) (Q.go (T 0)) ((a.lift Q l).start
        (prolong i (U 0) (Q.go (a.O 0)) x) (prolong i (T 0) (Q.go (a.O 0)) y)).1) := by
  have u := Slot.arrive (Q.take g (edge_slot h.edge).inc)
  have t := lifted_slot h.route g
  have p := restrict_cell h.first u f h.first_depth
  have r := p.extend (h.first.extend u) (h.first.extend (Slot.extend u.inc u.room)) t
  rw [← slide h.first h.route (Slot.arrive g) u t,before h.first (Slot.extend u.inc u.room) t] at r
  have b := (a.lift Q l).edgeSlot
  have e := Slot.extend (Nat.le_trans (edge_slot h.edge).inc s.inc) s.room
  have q : Slot (Route.refl i) ((a.lift Q l).next 0) (Q.go (T 0)) := by
    rw [a.lift_next]
    exact Slot.extend (Q.mono (edge_slot h.now.before).inc) g
  have name : ((a.lift Q l).start
      (prolong i (U 0) (Q.go (a.O 0)) x) (prolong i (T 0) (Q.go (a.O 0)) y)).1 =
      move (a.lift Q l).R (U 0) ((a.lift Q l).next 0) x :=
    before h.first e b
  rw [name,after h.first (b.back e.inc) q]
  exact r

theorem second_half (g : Q.go (T 0) < W.cap i) (f : Q.Fixes (a.O 0))
    (s : Slot (Route.refl i) (T 0) (Q.go (a.O 0))) (l : Q.go a.r < W.cap i) :
    Pre i (Q.go (T 0)) (move Q (T 0) (Q.go (T 0)) y)
      (prolong i ((a.lift Q l).next 0) (Q.go (T 0)) ((a.lift Q l).start
        (prolong i (U 0) (Q.go (a.O 0)) x) (prolong i (T 0) (Q.go (a.O 0)) y)).2) := by
  have b := (a.lift Q l).edgeSlot
  have e := Slot.extend b.inc b.room
  have q : Slot (Route.refl i) ((a.lift Q l).next 0) (Q.go (T 0)) := by
    rw [a.lift_next]
    exact Slot.extend (Q.mono (edge_slot h.now.before).inc) g
  have name : ((a.lift Q l).start
      (prolong i (U 0) (Q.go (a.O 0)) x) (prolong i (T 0) (Q.go (a.O 0)) y)).2 =
      move (Route.refl i) (T 0) ((a.lift Q l).next 0) y := before h.second s e
  rw [name,after h.second (e.back s.inc) q]
  exact restrict_cell h.second (Slot.arrive g) f h.second_depth

end Focus

end
end YarnI3.Label
