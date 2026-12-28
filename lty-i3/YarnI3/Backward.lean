import YarnI3.ReturnWalk

/-! The return direction of Lemma 14.1. Transfer only the rejection
prefix to A, then use the short edge from A to B. The original action
on all parameters is recovered by the exchange identity. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Turn
variable {a : Seed F i} (r : Turn a T)

theorem args (g : r.M.go a.r < W.cap i) :
    (P W).move r.Q ((a.lift r.M g).O 0) (r.B 0) (a.lift r.M g).p =
      (P W).move (Route.refl i) (r.A 0) (r.B 0)
        ((P W).move r.I (T 0) (r.A 0) (a.args (T 0))) := by
  have t : Slot r.Q (a.O 0) (T 0) := ⟨Nat.le_of_eq r.O0,r.q_step.slot.source⟩
  have u : Slot r.Q (r.M.go (a.O 0)) (r.B 0) := by
    rw [r.action.zero]
    exact r.q_step.slot.via (edge_slot r.image).inc r.z_step.slot.room
  have v := r.i_step.slot.via (edge_slot r.image).inc r.z_step.slot.room
  have z := (P W).slide a.param (a.baseSlot g) u t v
  rw [(P W).fixed a.param t r.fix] at z
  rw [(P W).after (a.args_ok r.before.fits) r.i_step.slot (edge_slot r.image)]
  exact z

theorem transfer (g : r.M.go a.r < W.cap i)
    (u : ok i (T 0) x) (v : ok i (T 0) y)
    (t : ((F.KB b).test W).holds i T (a.args (T 0),x,y)) :
    ((F.KB b).test W).holds i r.B
      ((P W).move r.Q ((a.lift r.M g).O 0) (r.B 0) (a.lift r.M g).p,r.terminal x y) := by
  rw [r.args g]
  have p : (Input P W).ok i (T 0) (a.args (T 0),x,y) :=
    ⟨a.args_ok r.before.fits,u,v⟩
  have z : ((F.KB b).test W).holds i r.A
      ((Input P W).move r.I (T 0) (r.A 0) (a.args (T 0),x,y)) :=
    ((F.KB b).test W).transfer p (r.i_step.short (Nat.le_of_lt (F.below_bar b))) t
  intro j D V s
  exact ((F.KB b).test W).pass r.image (Nat.le_of_lt (F.below_bar b))
    ((Input P W).valid p r.i_step.slot) z D V s

theorem refute (h : Focus a U T x y) (g : r.M.go a.r < W.cap i)
    (px : low i T (prolong i (U 0) (T 0) x))
    (py : low i T y) (p' : low i T (move a.R (U 0) (T 0) x))
    (z : (a.lift r.M g).block b (T 2) (prolong i (U 0) (T 0) x) y)
    (t : ((F.KB b).test W).holds i T (a.args (T 0),move a.R (U 0) (T 0) x,y)) :
    False := by
  obtain ⟨X,w,l⟩ := r.return_walk h px py p'
  have no := z r.Q r.allow X
  rw [r.base_acts g h.first_ok h.second,l,a.lift_next] at no
  exact no w (r.transfer (b := b) g h.second_ok h.second t)

end Turn

namespace Focus
variable {a : Seed F i} (h : Focus a U T x y)
include h

theorem backward (px : low i T (prolong i (U 0) (T 0) x))
    (py : low i T y) (p' : low i T (move a.R (U 0) (T 0) x))
    (z : value (a.record h.now.fits) b T (prolong i (U 0) (T 0) x) y)
    (t : ((F.KB b).test W).holds i T (a.args (T 0),move a.R (U 0) (T 0) x,y)) :
    False := by
  obtain ⟨M,g,e,f⟩ := (a.reply_yes h.fits).mp ((a.record_reply h.now.fits).mp z)
  obtain ⟨Q,q,r,l⟩ := h.now.bring (Nat.le_refl F.width)
  let R : Turn a T := ⟨M,Q,h.now,e,q,r,l⟩
  exact R.refute h g px py p' f t
end Focus

end
end YarnI3.Label
