import YarnI3.RelativeColumns

/-! Power columns at arbitrary spacing above the current time, plus the edge from a fixed earlier pair to the high columns. Two forms of the same transport supply the witnesses of admissibility. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open F1PA.Machine.Ray Scene.Route
namespace ArrayRows
variable {a b s t r : Nat}

theorem delta_bound {h : Nat} (l : a < b) {x y : Nat} (p : x ≤ h) :
    deltaAt h a x < deltaAt h b y := by
  have k := offset_small p
  have v := Nat.mul_le_mul_right (stride h) l
  rw [Nat.succ_mul] at v
  unfold deltaAt
  omega

theorem delta_mono {h x y : Nat} (l : x ≤ y) :
    deltaAt h a x ≤ deltaAt h a y := by
  have g : dest h x ≤ dest h y := pa_le.mp (dest_mono h (pa_le.mpr l))
  exact Nat.add_le_add_left (Nat.sub_le_sub_right g _) _

theorem prior {h x y : Nat} (l : a < b) (v : s ≤ t) (p : x ≤ h) :
    relative H h s a x < relative H h t b y :=
  c_strict H (Nat.add_lt_add_of_le_of_lt v (delta_bound l p))

theorem origin_edge (i : W.Ix) (l : a < b)
    (g : relative H W.h (time W.h r) b W.h < W.cap i) :
    Ray.Edge (W.cap i) W.h (relative H W.h (time W.h r) a) (relative H W.h (time W.h r) b) := by
  rw [← translated] at g
  rw [← translated,← translated]
  have e : c H = critical W.total := funext (c_eq_v30 H W.total)
  unfold powerColumn at g ⊢
  rw [e] at g ⊢
  exact any_edge W.total (Nat.add_lt_add_left l _) g

theorem up_relative (i : W.Ix) (r : Nat) (p : s ≤ t)
    (g : relative H W.h t r W.h < W.cap i) (m : Nat) (l : m ≤ W.h) :
    (window i s (t-s)).go (relative H W.h s r m) = relative H W.h t r m := by
  have k : relative H W.h t r m < W.cap i :=
    Nat.lt_of_le_of_lt (c_mono H (Nat.add_le_add_left (delta_mono l) _)) g
  unfold relative at k ⊢
  rw [window_clip,push_c H (Nat.le_add_right ..),Nat.add_sub_of_le p,Nat.min_eq_right
    (Nat.le_of_lt k)]

theorem ahead_edge (i : W.Ix) (p : time W.h 0 ≤ t) (l : a < b)
    (g : relative H W.h t b W.h < W.cap i) :
    Ray.Edge (W.cap i) W.h (relative H W.h t a) (relative H W.h t b) := by
  have e := origin_edge i l (Nat.lt_of_le_of_lt
    (c_mono H (Nat.add_le_add_right p (deltaAt W.h b W.h))) g)
  have q := carry_edge (window i (time W.h 0) (t-time W.h 0)) e
    ((up_relative i b p g _ (Nat.le_refl _)).symm ▸ g)
  have f := Nat.lt_trans (prior (H := H) l (Nat.le_refl t) (Nat.le_refl W.h)) g
  exact replace_edge q (up_relative i a p f) (up_relative i b p g)

end ArrayRows

end
end YarnI3
