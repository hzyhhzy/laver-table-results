import YarnI3.ArrayList

/-! Recenter the power columns at each new time. No divisibility of a new stage time by the stride is assumed. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open F1PA.Machine.Ray Scene.Route
namespace ArrayRows

def offset (h x : Nat) := (dest h x : Nat) - (h+1)
def deltaAt (h a x : Nat) := a * stride h + offset h x
def relative (H : Periods) (h t a x : Nat) := c H (t + deltaAt h a x)

theorem first (h : Nat) : offset h 0 = 0 := by
  have e : dest h 0 = h+1 := by
    change (0 : Nat) + (delta h 0) = _
    rw [Nat.zero_add]
    exact delta_zero h
  rw [offset,e,Nat.sub_self]

theorem offset_small {h x : Nat} (l : x ≤ h) : offset h x < stride h := by
  have a : dest h x ≤ dest h h := pa_le.mp (dest_mono h (pa_le.mpr l))
  change dest h x ≤ h + stride h at a
  have := stride_pos h
  unfold offset
  omega

theorem coordinate (h k a x : Nat) :
    idx h (k+1+a) x = time h k + deltaAt h a x := by
  have l : h < idx h 0 x := idx_high h 0 x
  have e : idx h 0 x = dest h x := idx_zero ..
  rw [e] at l
  change (dest h x : Nat) + (k+1+a)*stride h = _
  rw [Nat.add_mul]
  unfold time deltaAt offset
  omega

theorem translated (H : Periods) (h k a : Nat) :
    powerColumn H h k a = relative H h (time h k) a :=
  funext fun x => congrArg (c H) (coordinate h k a x)

theorem double (h a x : Nat) : deltaAt h (a+2) x = deltaAt h a x + step h := by
  unfold deltaAt step
  rw [Nat.add_mul,Nat.two_mul (stride h)]
  omega

theorem factor_relative (D : W.Route i j) (a x) :
    D.go (relative H W.h (W.stage i).t a x) =
      D.factor.go (relative H W.h (W.stage j).t a x) := by
  rw [as_window]
  unfold relative
  rw [push_c H D.arrow.later]

theorem track_next (D : W.Route i j) (a x) (l : q ≤ W.d j)
    (p : D.go (relative H W.h (W.stage i).t (a+2) x) < W.cap j) :
    ((book i).row D q).go (D.go (relative H W.h (W.stage i).t a x)) =
      D.go (relative H W.h (W.stage i).t (a+2) x) := by
  rw [factor_relative] at p
  have h := D.factor.source p
  rw [factor_relative D a x,factor_relative D (a+2) x]
  unfold relative at h ⊢
  rw [double,← Nat.add_assoc] at h ⊢
  exact (D.factor.raise_go _ _).trans
    (congrArg D.factor.go (high j l (Nat.le_add_right ..) h))

theorem ready {u b : Nat} (t : (W.stage i).t = time W.h u)
    (g : Block W i n (fun a => powerColumn H W.h u (b+2*a))) :
    (book i).Ready n (fun a => powerColumn H W.h u (b+2*a)) := by
  constructor
  · intro j D a p l q v x h
    have r := D.take l (Scene.below (g.1 (a+1) p).column h)
    rw [show b+2*(a+1) = b+2*a+2 by omega,translated,← t] at r
    rw [show b+2*(a+1) = b+2*a+2 by omega,translated,translated,← t]
    exact track_next D _ _ v r
  intro j k D E _ _ l
  exact book_keep D E l

end ArrayRows

end
end YarnI3
