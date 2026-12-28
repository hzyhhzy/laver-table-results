import YarnI3.Synchronized

/-! Discharging arbitrary low-admissible inputs. A violation at the
preceding column is passed once to the head before using the uniform
length result. The trial labels and the final records give the same
answers, including under rejections. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

variable {n : Nat} {C : Nat → Col}

theorem conflict_rank (H : Periods) (b : Bool) : (conflict H b).rank ≤ 3 := by
  cases b
  · exact Nat.le_refl 3
  exact (by decide : 2 ≤ 3)

namespace Seed
variable (a : Seed F i)

theorem outside_error (p : a.Prior U) (t : ¬ a.eligible U x y)
    (e : ((conflict H b).test W).holds i U (a.trial p.fits,x,y)) : False := by
  have v := a.reply_no (b := true) t
  cases b
  · have h : reject i U (a.trial p.fits) false x y := e.2.2
    have l := h _ _ (Step.ident (lower p.column (Nat.le_trans (by decide : 3 ≤ 6) p.six)))
    rw [self,self,self,a.trial_at,a.reply_no t] at l
    exact l rfl
  have s := (a.trial_at (b := true) (x := x) (y := y) p.fits).mp e.2.1
  exact Bool.noConfusion (v.mp s)

theorem conflict_record (f : a.Fits (U 0))
    (h : ((conflict H b).test W).holds i U (a.trial f,x,y)) :
    ((conflict H b).test W).holds i U (a.record f,x,y) := by
  cases b
  · exact ⟨h.1,(a.reject_iff f).mpr h.2.1,(a.reject_iff f).mpr h.2.2⟩
  exact ⟨h.1,(a.record_reply f).mpr ((a.trial_at f).mp h.2.1),
    (a.record_reply f).mpr ((a.trial_at f).mp h.2.2)⟩

theorem eligibility (p : a.Prior U)
    (e : Ray.Edge (W.cap i) W.h U T) (s : Sync a.R U T)
    (g : a.eligible U x y) : Focus a U T x (prolong i (U 0) (T 0) y) :=
  ⟨p,e,s,g.1,g.2.1.extend (edge_slot e),g.2.2.1,
    by rw [stable g.2.1 (edge_slot e)]; exact g.2.2.2⟩

theorem test (p : a.Prior U) (g : Block W i n C) (t : Aligned a.R n C)
    (s : Ray.Edge (W.cap i) W.h U (C 0)) (k : Sync a.R U (C 0))
    (l : F.length ≤ n) (r : n ≤ W.h) (d : n ≤ W.d i) (h : a.active U)
    (e : ((conflict H b).test W).holds i U (a.trial p.fits,x,y)) : False := by
  by_cases q : a.eligible U x y
  · have a' := a.eligibility p s k q
    have c := p.late s
    have one := Nat.le_trans (by decide : 1 ≤ 6) p.six
    have f : low i U x ∧ low i U y := by cases b <;> exact e.1
    have ok : (Triple H W).ok i (U 0) (a.record p.fits,x,y) := ⟨a.record_ok _,q.1,q.2.1⟩
    have v : ((conflict H b).test W).holds i (C 0)
        (move (Route.refl i) (U 0) (C 0 0) (a.record p.fits),
         prolong i (U 0) (C 0 0) x,prolong i (U 0) (C 0 0) y) :=
      ((conflict H b).test W).pass s (Nat.le_trans (conflict_rank H b)
        (Nat.le_trans (by decide : 3 ≤ 6) p.six)) ok (a.conflict_record p.fits e)
    rw [a.record_ext p.fits c.fits (edge_slot s).inc] at v
    exact a'.consistent g r d t l (a.active_pass p.fits (Nat.le_trans F.ranks (Nat.le_trans l r)) s h)
      (pass_low q.1 s one f.1) (pass_low q.2.1 s one f.2)
      (low_send q.1 (k.step s one) f.1) v
  exact a.outside_error p q e

theorem compare (p : a.Prior U) (g : Block W i n C) (t : Aligned a.R n C)
    (s : Ray.Edge (W.cap i) W.h U (C 0)) (k : Sync a.R U (C 0))
    (l : F.length ≤ n) (r : n ≤ W.h) (d : n ≤ W.d i) (h : a.active U)
    (q : a.eligible U x y) (f : full i U x) (fy : full i U y)
    (yes : ((F.origin b).test W).holds i (C 0)
      (a.args (C 0 0),move a.R (U 0) (C 0 0) x,prolong i (U 0) (C 0 0) y))
    (no : value (a.record p.fits) (!b) U x y) : False := by
  have a' := a.eligibility p s k q
  have c := p.late s
  have ok : (Triple H W).ok i (U 0) (a.record p.fits,x,y) := ⟨a.record_ok _,q.1,q.2.1⟩
  have v : value (move (Route.refl i) (U 0) (C 0 0) (a.record p.fits)) (!b) (C 0)
      (prolong i (U 0) (C 0 0) x) (prolong i (U 0) (C 0 0) y) :=
    ((reading H (!b)).test W).pass s W.high ok no
  rw [a.record_ext p.fits c.fits (edge_slot s).inc] at v
  exact a'.consistent_formula g r d t l (a.active_pass p.fits
    (Nat.le_trans F.ranks (Nat.le_trans l r)) s h) (pass_full q.1 s p.six f).1
    (pass_full q.2.1 s p.six fy) (full_send q.1 (k.step s p.six) f) yes v

end Seed

end
end YarnI3.Label
