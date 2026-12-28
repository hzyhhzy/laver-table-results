import YarnI3.SingleTower

/-! Local rows made of consecutive shifts. A stage change acts through its stored local factor, even for two distinct formal routes with equal actions. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open F1PA.Machine.Ray

namespace Scene.Route

def basic (i : W.Ix) (a : Nat) : W.Local i := row i _ (vk _ a)
def window (i : W.Ix) (a d : Nat) : W.Local i := row i _ (vb _ a d)
def factor (D : W.Route i j) : W.Local j := row j _ D.arrow.valid

theorem factor_id (i : W.Ix) : (refl i).factor = refl i := ext rfl

theorem window_zero (i : W.Ix) (a : Nat) : window i a 0 = refl i := ext (b0 _ _)

theorem window_comp (i : W.Ix) (a d t : Nat) :
    (window i a d).thenDo (window i (a+d) t) = window i a (d+t) := by
  apply ext
  rw [local_comp]
  exact (Ray.split ..).symm

theorem window_app (i : W.Ix) {a b : Nat} (h : a ≤ b) (s t : Nat) :
    (window i a s).raise (window i b t) = window i (b+s) t := by
  apply ext
  rw [raised_row]
  exact block_shift _ (pa_le.mpr h) _ _

theorem basic_app (i : W.Ix) {a b : Nat} (h : a ≤ b) (s : Nat) :
    (window i a s).raise (basic i b) = basic i (b+s) := by
  apply ext
  rw [raised_row]
  exact block_K _ (pa_le.mpr h) _

def track (_D : W.Route i j) := window j (W.stage i).t ((W.stage j).t - (W.stage i).t)

def rewriteRow (_D : W.Route i j) (L : W.Local i) : W.Local j :=
  row j _ (recode_spec (W.cap j) L.arrow.valid).1

theorem factor_comp (D : W.Route i j) (E : W.Route j k) :
    (D.thenDo E).factor = (E.track.raise (E.rewriteRow D.factor)).thenDo E.factor := by
  apply ext
  rw [local_comp,raised_row]
  rfl

theorem raise_factor (D : W.Route i j) (L : W.Local i) :
    D.raise L = D.factor.raise (D.track.raise (D.rewriteRow L)) := by
  apply ext
  rw [raised_row,raised_row]
  exact comp_act (last _) D.arrow.raw.vl D.arrow.raw.vp (recode_spec _ L.arrow.valid).1

theorem as_window (D : W.Route i j) (x : Nat) :
    D.go x = D.factor.go ((yarn H).push (W.stage i).t (W.stage j).t x) := by
  rw [factor,at_row]
  exact D.arrow.go_eq W.total x

theorem window_clip (i : W.Ix) (a d x : Nat) :
    (window i a d).go x = min (W.cap i) ((yarn H).push a (a+d) x) := by
  rw [window,at_row]
  have r := block_clipped H W.total (Nat.le_add_right a d) (W.cap i) x
  rwa [Nat.add_sub_cancel_left] at r

theorem window_low (i : W.Ix) (a d : Nat) (l : c H a ≤ W.cap i) :
    (window i a d).Fixes (c H a) := by
  intro x t
  rw [window_clip,push_fixed H t,Nat.min_eq_right (Nat.le_trans (Nat.le_of_lt t) l)]

theorem window_shift (i : W.Ix) {a b : Nat} (g : a ≤ b) (d : Nat)
    (h : c H (b+d) < W.cap i) : (window i a d).go (c H b) = c H (b+d) := by
  rw [window_clip]
  have e := push_c H (Nat.le_add_right a d) (b-a)
  rw [Nat.add_sub_of_le g,show a+d+(b-a) = b+d by omega] at e
  rw [e,Nat.min_eq_right (Nat.le_of_lt h)]

end Scene.Route

end
end YarnI3
