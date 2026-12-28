import YarnI3.LowMoves

/-! The fourth comparison is made before extending the first input
from U to T. The equality of cells it provides justifies the third
comparison, even if J does not fix the first input. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

theorem depth_below {c d : Cell} (g : Cell.ok W u c) (l : d.below c) :
    d.depth ≤ c.cut := by
  cases c with
  | bottom => exact l.elim
  | upper =>
    cases d with
    | bottom => exact Nat.zero_le _
    | upper => exact Nat.le_trans (Nat.succ_le_of_lt l) (Nat.le_of_lt g.2.1)

namespace Turn
variable {a : Seed F i} (r : Turn a T) (h : Focus a U T x y)

include h in
theorem fourth_at_A : Pre i (r.A 0) (r.byQ (move a.R (U 0) (T 0) x))
    (prolong i (r.C 0) (r.A 0) (r.byJ (prolong i (U 0) (T 0) x))) := by
  have s := Slot.arrive (r.Q.take r.q_step.slot.low (edge_slot h.edge).inc)
  have l := restrict_cell h.first s r.fix h.first_depth
  have t : Slot r.J (r.Q.go (U 0)) (r.A 0) := by
    refine ⟨?_,r.q_step.slot.room⟩
    rw [r.A0]
    exact (lifted_slot h.route r.q_step.slot.low).reach
  have p := l.extend (h.first.extend s) (h.first.extend (Slot.extend s.inc s.room)) t
  have z : r.byQ (move a.R (U 0) (T 0) x) = move r.J (r.Q.go (U 0)) (r.A 0)
      (move r.Q (U 0) (r.Q.go (U 0)) x) :=
    slide h.first h.route r.q_step.slot s t
  have e : prolong i (r.C 0) (r.A 0) (r.byJ (prolong i (U 0) (T 0) x)) =
      move r.J (U 0) (r.A 0) x :=
    (after h.first_ok r.j_step.slot (edge_slot r.middle_edge)).trans
      (Label.before h.first (edge_slot h.edge)
        (r.j_step.slot.via (edge_slot r.middle_edge).inc (edge_slot r.middle_edge).room))
  rw [z,e,← Label.before h.first (Slot.extend s.inc s.room) t]
  exact p

include h in
theorem cell_J : (r.byJ (prolong i (U 0) (T 0) x)).cell = (move a.R (U 0) (T 0) x).cell := by
  have p := (r.fourth_at_A h).same
  have e := onset h.second_ok r.q_step.slot r.fix h.next_depth
  exact (stable (h.first_ok.extend r.j_step.slot) (edge_slot r.middle_edge)).symm.trans
    (p.symm.trans e)

include h in
theorem fourth : Pre i (r.B 0) (r.finish (r.byQ (move a.R (U 0) (T 0) x)))
    (r.through (prolong i (U 0) (T 0) x)) := by
  let v := prolong i (U 0) (T 0) x
  have g : ok i (r.C 0) (r.byJ v) := h.first_ok.extend r.j_step.slot
  have p := (r.fourth_at_A h).extend (h.second_ok.extend r.q_step.slot)
    (g.extend (edge_slot r.middle_edge)) (edge_slot r.image)
  have e : prolong i (r.A 0) (r.B 0) (prolong i (r.C 0) (r.A 0) (r.byJ v)) = r.through v :=
    Label.before g (edge_slot r.middle_edge) (edge_slot r.image)
  exact e ▸ p

include h in
theorem third_here (p : Lit i T (prolong i (U 0) (T 0) x)) :
    Pre i (r.B 0) (r.byZ (r.byI (prolong i (U 0) (T 0) x)))
      (r.through (prolong i (U 0) (T 0) x)) := by
  apply r.third p
  rw [r.cell_J h]
  exact depth_below a.gc h.domain

end Turn

end
end YarnI3.Label
