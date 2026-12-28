import YarnI3.WindowFlow

/-! An exact two-parameter law. The lifted block retains its early action, skips the intervening gap, and acts again by a uniform shift above the current time. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open F1PA.Machine.Ray
namespace Scene.Route
variable (i : W.Ix) {a b s d t : Nat}

theorem basic_crit (p : c H a < W.cap i) : (basic i a).crit = c H a := c_cover H a p

theorem past_above (h : a ≤ s) (k : s ≤ (W.stage i).t) (p : (W.stage i).t ≤ b) :
    (past i s a d).raise (basic i b) = basic i (b+d) := by
  let r := (W.stage i).t - s
  have m : s ≤ b-r := by unfold r; omega
  have e : b-r+r = b := by unfold r; omega
  have q : b-r+d+r = b+d := by unfold r; omega
  have z : (window i s r).raise (basic i (b-r)) = basic i b := by
    rw [basic_app i m,e]
  unfold past
  rw [← z,← Route.distribute,basic_app i (Nat.le_trans h m),
    basic_app i (Nat.le_trans m (Nat.le_add_right _ _))]
  exact congrArg (basic i) q

theorem past_shift (h : a ≤ s) (k : s ≤ (W.stage i).t) (p : (W.stage i).t ≤ b)
    (l : c H (b+d) < W.cap i) : (past i s a d).go (c H b) = c H (b+d) := by
  have z := congrArg Route.crit (past_above i h k p (d := d))
  rw [lift_crit,basic_crit i l,basic_crit i
    (Nat.lt_of_le_of_lt (c_mono H (Nat.le_add_right b d)) l)] at z
  exact z

theorem past_fixes (h : a ≤ s) (p : c H s ≤ W.cap i) :
    (past i s a d).Fixes (c H a) := by
  have e := Nat.le_trans (c_mono H h) p
  have q := (window i s ((W.stage i).t-s)).transport_fix _ (window_low i _ d e) e
  intro x t
  exact q x (Nat.lt_of_lt_of_le t (by
    rw [window_clip, Nat.le_min]
    exact ⟨e,(yarn H).push_ge _ _ _⟩))

theorem past_below (g : a ≤ b) (l : b < s) (p : c H s ≤ W.cap i)
    (k : c H (b+d) < W.cap i) :
    (past i s a d).go (c H b) = (window i s ((W.stage i).t-s)).go (c H (b+d)) := by
  have z := (window i s ((W.stage i).t-s)).raise_go (window i a d) (c H b)
  rw [window_low i _ _ p _ (c_strict H l),window_shift i g d k] at z
  exact z

theorem past_before (g : a ≤ b) (l : b+d < s) (p : c H s ≤ W.cap i) :
    (past i s a d).go (c H b) = c H (b+d) := by
  rw [past_below i g (by omega : b < s) p (Nat.lt_of_lt_of_le (c_strict H l) p)]
  exact window_low i _ _ p _ (c_strict H l)

theorem past_exit {x} (g : a ≤ b) (l : b < s) (p : s ≤ (W.stage i).t)
    (e : b+d = s+x) (v : c H ((W.stage i).t+x) < W.cap i) :
    (past i s a d).go (c H b) = c H ((W.stage i).t+x) := by
  have t := Nat.lt_of_le_of_lt (c_mono H (show b+d ≤ (W.stage i).t+x by omega)) v
  rw [past_below i g l (Nat.le_trans (c_mono H (by omega : s ≤ b+d)) (Nat.le_of_lt t)) t,
    e,window_clip,push_c H (Nat.le_add_right ..),Nat.add_sub_of_le p,
    Nat.min_eq_right (Nat.le_of_lt v)]

end Scene.Route

end
end YarnI3
