import YarnI3.Rosters

/-! A row of the finite Laver table moving the critical endpoints by any prescribed number of steps. The claim applies only to endpoints whose images have not hit the cap. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open F1PA.Machine.Ray

namespace Scene.Route

def jump (i : W.Ix) (t : Nat) : Nat → W.Local i
  | 0 => refl i
  | d+1 => (jump i t d).thenDo (row i _ (vk (W.cap i) t))

theorem jump_low (i : W.Ix) (t d : Nat) (l : c H t < W.cap i) :
    (jump i t d).Fixes (c H t) := by
  intro x h
  induction d with
  | zero => exact same _ (Nat.lt_trans h l)
  | succ d ih =>
    rw [jump,chain,ih,at_row]
    exact fixed (vk _ _) (by rw [c_cover H _ l]; exact h)

theorem jump_shift (i : W.Ix) {t j d : Nat} (h : t ≤ j) (l : c H (j+d) < W.cap i) :
    (jump i t d).go (c H j) = c H (j+d) := by
  induction d with
  | zero => exact same _ l
  | succ d ih =>
    have u := Nat.lt_trans (c_strict_step H (j+d)) l
    have z := c_shift H (Nat.le_trans h (Nat.le_add_right j d))
    rw [jump,chain,ih u,at_row]
    exact (row_read H (show Dyadic.row H t (c H (j+d)) < W.cap i by rw [z]; exact l)).trans z

theorem jump_two (i : W.Ix) (k a x : Nat)
    (l : powerColumn H W.h k (a+2) x < W.cap i) :
    (jump i (time W.h k) (stride W.h + stride W.h)).go (powerColumn H W.h k a x) =
      powerColumn H W.h k (a+2) x := by
  have e : idx W.h (k+1+(a+2)) x = idx W.h (k+1+a) x + (stride W.h + stride W.h) := by
    rw [← Nat.add_assoc (k+1) a,← Nat.add_assoc]
    exact (idx_next W.h (k+1+a+1) x).trans
      (congrArg (· + stride W.h) (idx_next W.h (k+1+a) x))
  have g : time W.h k ≤ idx W.h (k+1+a) x := by
    have p := pa_le.mp (idx_time W.h x (pa_le.mpr (Nat.le_add_right (k+1) a)))
    have w : idx W.h (k+1) 0 ≤ idx W.h (k+1) x :=
      pa_le.mp (idx_mono W.h (k+1) (pa_le.mpr (Nat.zero_le x)))
    have s : idx W.h (k+1) 0 = time W.h k := idx_first ..
    exact Nat.le_trans (Nat.le_of_eq s.symm) (Nat.le_trans w p)
  unfold powerColumn col at *
  rw [e] at l ⊢
  exact jump_shift i g l

end Scene.Route

namespace Roster

def uniform (L : W.Local i) : Roster i := ⟨fun D _ => D.raise L⟩

theorem uniform_now (L : W.Local i) (q) : (uniform L).now q = L := Route.raise_id L

theorem uniform_ready {L : W.Local i}
    (h : ∀ a, a < n → ∀ m, m ≤ W.h → L.go (C a m) = C (a+1) m) :
    (uniform L).Ready n C where
  align := by
    intro j D a l _ _ _ m g
    exact (D.raise_go L _).trans (congrArg D.go (h a l m g))
  keep := by
    intro j k D E _ _ _
    exact (D.raise_chain E L).symm

end Roster

end
end YarnI3
