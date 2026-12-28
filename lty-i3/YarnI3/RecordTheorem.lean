import YarnI3.TestingRecords

/-! Lemma 14.1, uniform admissibility. The tail starts at a column
strictly later than the two source columns. The two signs are
handled simultaneously, independently of the future number domain. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Seed
variable (a : Seed F i) {C : Nat → Col} {n : Nat}

theorem prior_at (h : a.Prior (C 0)) (g : Block W i n C) {k} (p : k ≤ n) :
    a.Prior (C k) := by
  rcases Nat.eq_zero_or_pos k with rfl|l
  · exact h
  exact h.late (g.2 0 k l p)

theorem check_image (h : a.Prior (C 0)) (g : Block W i (n+2) C)
    (t : Aligned a.R (n+2) C) (l : F.length ≤ n) (r : n ≤ W.h) (d : n ≤ W.d i)
    (p : a.active (C 0)) (D : W.Route i j)
    (low : ∀ z, z < C (n+2) 0 → D.go z < W.cap j) (x y : Label W)
    (w : ((conflict H b).test W).holds j (D.go ∘ C 0)
      (move D (C 0 0) (D.go (C 0 0)) (a.trial h.fits),x,y)) : False := by
  have u := Block.earlier (m := n+1) g (Nat.lt_succ_self _) D low
  have live := low _ (g.2 0 _ (Nat.zero_lt_succ _) (Nat.le_refl _)).gap
  have slot := Slot.arrive (D.take live (Scene.below h.column (Nat.zero_le _)))
  let z := a.fits_slot h.fits slot
  let k := a.lift D z
  have prior := h.lift D live z
  have f := t.image D
  have active : k.active (D.go ∘ C 0) := by
    have v := Seed.active_transfer h live (Nat.le_trans F.ranks (Nat.le_trans l r)) p
    have e := ((P W).before a.param h.base slot).symm.trans (a.args_move h.fits slot z)
    rw [e] at v
    exact v
  rw [a.trial_move h.fits slot] at w
  exact k.test (b := b) (C := fun j => D.go ∘ C (1+j)) prior
    (Block.interval u (show 1+n ≤ n+1 by omega))
    (f.tail (show 1+n ≤ n+2 by omega))
    (u.2 0 1 (by decide) (by omega)) (f 0 (by omega))
    l r (Nat.le_trans d D.depth) active w

theorem checks (h : a.Prior (C 0)) (g : Block W i (n+2) C)
    (t : Aligned a.R (n+2) C) (l : F.length ≤ n) (r : n ≤ W.h) (d : n ≤ W.d i)
    (p : a.active (C 0)) (b : Bool) :
    ((Request.forbid (conflict H b)).test W).holds i (C (n+2))
      (a.trial (a.prior_at h g (Nat.le_refl _)).fits) := by
  have e := g.2 0 (n+2) (Nat.zero_lt_succ _) (Nat.le_refl _)
  have m : (conflict H b).rank < W.h :=
    Nat.lt_of_le_of_lt (conflict_rank H b) (Nat.lt_of_lt_of_le (by decide : 3 < 6) h.six)
  rw [← a.trial_ext h.fits (a.prior_at h g (Nat.le_refl _)).fits (edge_slot e).inc]
  intro j' E
  refine Test.compress (P := space H W) (Q := Pair H W) (x := a.trial h.fits)
    ((conflict H b).test W) e m (a.trial_ok h.fits) ?_ E
  intro j D low q _ w
  exact a.check_image (b := b) h g t l r d p D low q.1 q.2 w

theorem full_after (h : a.Prior (C 0)) (g : Block W i (n+3) C)
    (t : Aligned a.R (n+3) C) (l : F.length ≤ n) (r : n ≤ W.h) (d : n ≤ W.d i)
    (p : a.active (C 0)) (e : Cell.free i (C 0) a.c) :
    full i (C (n+3)) (a.record (a.prior_at h g (Nat.le_refl _)).fits) := by
  have b := g.truncate (Nat.le_succ (n+2))
  have s := t.initial (Nat.le_succ (n+2))
  have f := (a.prior_at h b (Nat.le_refl _)).fits
  have u : a.common (C (n+2)) := ⟨f,a.checks h b s l r d p true⟩
  have v : a.passes false (C (n+2)) := ⟨f,a.checks h b s l r d p false⟩
  have c := Cell.pass (a.fits_cell h.fits) (b.2 0 _ (Nat.zero_lt_succ _) (Nat.le_refl _)) h.six e
  obtain ⟨_,a'⟩ := a.enter (g.2 (n+2) _ (Nat.lt_succ_self _) (Nat.le_refl _)) h.six f c u v
  exact a'

end Seed

end
end YarnI3.Label
