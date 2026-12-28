import YarnI3.RelativeEdges

/-! A single scheme of cells for both the low and high cuts. Every band is confined to two columns. Once its endpoint is below the start of a later pair, a block fixing the band carries the old edge to the chosen new one. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open F1PA.Machine.Ray Scene.Route
namespace ArrayRows
variable {a b s t r h : Nat}

def band (H : Periods) (h s : Nat) := Cell.next (relative H h s 0) (relative H h s 1)

theorem origin (H : Periods) (h s : Nat) : relative H h s 0 0 = c H s := by
  simp [relative,deltaAt,first]

theorem limit (h a x : Nat) (p : a < 2) (l : x ≤ h) : deltaAt h a x < step h := by
  have g := delta_bound p (y := 0) l
  have e : deltaAt h 2 0 = step h := by simp [deltaAt,first,Nat.two_mul,step]
  rw [e] at g
  exact g

theorem earlier (p : s+step h ≤ t) (l : 5 ≤ h) :
    (band H h s).below (band H h t) := by
  change relative H h s 1 (min 5 5) < relative H h t 0 0
  rw [origin]
  exact c_strict H (Nat.le_trans (Nat.add_lt_add_left (limit h 1 _ (by decide) l) s) p)

theorem start_band (H : Periods) (h s : Nat) : (band H h s).start = c H s :=
  origin ..

theorem next_pair (H : Periods) (h s a : Nat) :
    relative H h s (a+2) = relative H h (s+step h) a := by
  funext x
  unfold relative
  rw [double,show s+(deltaAt h a x + step h) = s + step h + deltaAt h a x by omega]

theorem low_edge (i : W.Ix) (q : time W.h 0 ≤ s) (p : s+step W.h ≤ t)
    (g : relative H W.h t b W.h < W.cap i) :
    Ray.Edge (W.cap i) W.h (relative H W.h s 1) (relative H W.h t b) := by
  have v := Nat.lt_of_le_of_lt (c_mono H (Nat.add_le_add_right p (deltaAt W.h b W.h))) g
  have z : relative H W.h s (b+2) W.h < W.cap i := by rw [next_pair]; exact v
  have e := ahead_edge i q (by omega : 1 < b+2) z
  rw [next_pair] at e
  let A := window i (s+step W.h) (t-(s+step W.h))
  have u : c H (s+step W.h) ≤ W.cap i := Nat.le_trans (c_mono H (Nat.le_add_right ..))
    (Nat.le_of_lt v)
  have m := up_relative i b p g W.h (Nat.le_refl _)
  have k := carry_edge A e (by unfold A; rw [m]; exact g)
  apply replace_edge k _ (up_relative i b p g)
  intro x l
  exact window_low i _ _ u _ (c_strict H (Nat.add_lt_add_left
    (limit W.h 1 x (by decide) l) s))

theorem fits_band (i : W.Ix) (q : time W.h 0 ≤ s) (p : s+step W.h ≤ t)
    (g : relative H W.h t b W.h < W.cap i) (l : 6 ≤ W.h) :
    Cell.ok W (relative H W.h t b 0) (band H W.h s) ∧
      Cell.free i (relative H W.h t b) (band H W.h s) := by
  have e := low_edge i q p g
  refine ⟨?_,Cell.next_free e l⟩
  have w : W.h < s := Nat.lt_of_lt_of_le (by unfold time; omega) q
  refine ⟨by rw [origin]; exact c_strict H w,prior (by decide) (Nat.le_refl s) (Nat.zero_le _),
    ⟨Nat.lt_of_le_of_lt (Scene.below e.left (show 5 ≤ W.h by omega)) e.gap,?_⟩,?_⟩
  · intro k m r t
    have j := pa_le.mp t
    simp only [Nat.min_eq_left j,Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt r) j)]
    exact e.left.ordered k m r (pa_le.mpr (by omega))
  intro k r
  simp only [Nat.min_eq_right r,Nat.min_self]

end ArrayRows

end
end YarnI3
