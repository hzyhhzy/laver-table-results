import YarnI3.Critical
import F1PA.RayClock

/-! Link adaptive jumps to the concrete finite tables of F1Segments.
The clock agrees exactly with AtDigit, including its initial offset. -/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def stride (h : Nat) := h * 2^h + 1
def time (h k : Nat) := h+1 + (k+1) * stride h
def digit (h t : Nat) := (t-(h+1)) / stride h - 1

theorem stride_pos (h) : 0 < stride h := Nat.zero_lt_succ _

theorem digit_ready {h t : Nat} (l : time h 0 ≤ t) :
    AtDigit h t (digit h t) := by
  let s := stride h
  let b := t-(h+1)
  have p : 0 < s := stride_pos h
  have q : h+1 + s ≤ t := by simpa only [time,Nat.zero_add,Nat.one_mul] using l
  have g : 1 ≤ b / s := (Nat.le_div_iff_mul_le p).mpr (by rw [Nat.one_mul]; omega)
  refine ⟨b % s,Nat.mod_lt _ p,?_⟩
  change t = h+1 + (b / s - 1 + 1) * s + b % s
  rw [Nat.sub_add_cancel g,Nat.mul_comm (b / s)]
  have := Nat.div_add_mod b s
  omega

theorem digit_at (h k : Nat) : digit h (time h k) = k := by
  unfold digit time
  rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (stride_pos h)]
  exact Nat.add_sub_cancel _ _

theorem digit_cost {h t : Nat} (l : time h 0 ≤ t) :
    digit h t + 1 ≤ t := by
  have q : h+1 + stride h ≤ t := by simpa only [time,Nat.zero_add,Nat.one_mul] using l
  have := Nat.div_le_self (t - (h+1)) (stride h)
  unfold digit
  omega

theorem late_digit (h t n : Nat) : ∃ v, t < v ∧ n ≤ digit h v := by
  refine ⟨time h (n+t),?_,?_⟩
  · have a := Nat.mul_le_mul_left (n+t+1) (stride_pos h)
    rw [Nat.mul_one] at a
    unfold time
    omega
  rw [digit_at]
  omega

variable (H : Periods)

def budget (h : Nat) : (yarn H).Budget where
  floor := c H
  depth := digit h
  affordable t := by
    have := Nat.div_le_self (t - (h+1)) (stride h)
    have := c_ge H t
    unfold digit
    omega
  arbitrarilyLate := late_digit h
  aligned t := c_shift H (Nat.le_refl t)

variable (a : Total)

theorem push_v30 (i x n : Nat) :
    (yarn H).push i (i+n) x = Ray.push a i x n := by
  induction n with
  | zero =>
    rw [Nat.add_zero,Tower.push_refl]
    exact (walk_zero (value a) (value_def a) i x).symm
  | succ n ih =>
    rw [Nat.add_succ,Tower.push_step _ (Nat.le_add_right _ _),ih]
    change row H (i+n) (Ray.push a i x n) = _
    rw [row_eq_v30 H a]
    exact (walk_succ (value a) (value_def a) i x n).symm

include a in
theorem block_clipped {i v : Nat} (l : i ≤ v) (z x : Nat) :
    act z (Ray.block z i (v-i)) x = min z ((yarn H).push i v x) := by
  have e := push_v30 H a i x (v-i)
  rw [Nat.add_sub_of_le l] at e
  rw [e]
  rcases Nat.le_total z (Ray.push a i x (v-i)) with q | q
  · rw [Nat.min_eq_left q]
    exact block_top a (pa_le.mpr q)
  rw [Nat.min_eq_right q]
  exact block_value a (pa_le.mpr q)

theorem block_clipped_of_wf (wf : WellFounded (yarn H).lt) {i v : Nat} (l : i ≤ v)
    (z x : Nat) : act z (Ray.block z i (v-i)) x = min z ((yarn H).push i v x) :=
  block_clipped H (total_of_wf H wf) l z x

end
end YarnI3.Dyadic
