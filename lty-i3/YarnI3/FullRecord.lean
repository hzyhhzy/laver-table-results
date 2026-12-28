import YarnI3.Qualified

/-! A joint exclusion and the second storage test make a record
fully admissible across an edge. Compression transports all the data
simultaneously; the uniform bound is independent of the chosen row. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Seed
variable (a : Seed F i)
def common (U : Col) := ∃ f : a.Fits (U 0), ((joint H).test W).holds i U (a.trial f)

theorem common_send (g : D.go a.r < W.cap j) (s : Step D 3 U V)
    (t : a.common U) : (a.lift D g).common V := by
  obtain ⟨f,p⟩ := t
  have h : ((joint H).test W).holds j V (move D (U 0) (V 0) (a.trial f)) := ((joint H).test W).transfer (x := a.trial f) (a.trial_ok f) s p
  rw [a.trial_move f s.slot] at h
  exact ⟨a.lift_fits f s.slot g,@h⟩

theorem common_excludes (c : Ray.Column (W.cap i) 6 U)
    (e : Cell.free i U a.c) (t : a.common U) : ¬ a.saved (U 0) true := by
  obtain ⟨f,p⟩ := t
  intro b
  apply a.no_rejection (b := true) f c e b
  intro j D V s q
  have l : Step D 5 U V := s
  have z : ((joint H).test W).holds j V (move D (U 0) (V 0) (a.trial f)) := ((joint H).test W).transfer (x := a.trial f) (a.trial_ok f) (l.short (by decide : 3 ≤ 5)) p
  exact Test.conflict (P := space H W) (x := move D (U 0) (V 0) (a.trial f))
    ((joint H).test W) (lower l.right (by decide : 4 ≤ 5)) ((a.trial_ok f).extend l.slot) z q

theorem enter (e : Ray.Edge (W.cap i) W.h U V) (g : 6 ≤ W.h)
    (f : a.Fits (U 0)) (h : Cell.free i U a.c) (t : a.common U)
    (p : a.passes false U) :
    ∃ z : a.Fits (V 0), full i V (a.record z) := by
  have l := Nat.lt_of_le_of_lt (Scene.below e.left (Nat.zero_le _)) e.gap
  have z : a.Fits (V 0) := ⟨Nat.lt_trans f.1 l,inside e.right (Nat.zero_le _)⟩
  refine ⟨z,⟨?_,?_⟩,?_⟩
  · have no : ((signal H true).reject.test W).holds i V
        (move (Route.refl i) (U 0) (V 0) (a.record f)) := by
      refine Test.compress_reject (P := space H W) (x := a.record f) ((signal H true).test W) e
        (Nat.lt_of_lt_of_le (by decide : 0 < 6) g) (a.record_ok f) ?_
      intro j D live yes
      have s := Step.arrive (D := D) e.left (live _ e.gap)
      have r := a.fits_slot f s.slot
      have c := a.common_send r (s.short (by omega : 3 ≤ W.h)) t
      have m := Cell.transfer (a.fits_cell f) (s.short g) h
      change (move D (U 0) ((D.go ∘ U) 0) (a.record f)).bit true at yes
      rw [a.record_move f s.slot,record_bit] at yes
      exact (a.lift D r).common_excludes (lower s.right g) m c yes
    rw [a.record_ext f z (Nat.le_of_lt l)] at no
    exact @no
  · rw [a.record_bit]
    exact a.store_on h e (by omega) p
  rw [a.record_cell]
  exact Cell.pass (a.fits_cell f) e g h
end Seed

end
end YarnI3.Label
