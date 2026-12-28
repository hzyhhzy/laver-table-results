import YarnI3.Admissible

/-! A well-founded indexing of slots, for the simultaneous definition
of candidates. A later stage overrides all changes of coordinates.
A later time overrides all cell depths. -/
namespace YarnI3.Scene
open YarnI3.Dyadic
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Periods} (W : Scene H)

def peak : Nat → Nat
  | 0 => 0
  | n+1 => max (peak n) (if t : n < W.sys.A.L then W.cap ⟨n,t⟩ else 0)

theorem lt_peak_aux (i : W.Ix) (n : Nat) (e : i.val < n) : W.cap i ≤ W.peak n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with a|a
    · subst n
      simp only [i.isLt, ↓reduceDIte]
      exact Nat.le_max_right ..
    exact Nat.le_trans (ih a) (Nat.le_max_left ..)

def base := W.peak W.sys.A.L + 1

theorem bound (i : W.Ix) : W.cap i < W.base := Nat.lt_succ_of_le (W.lt_peak_aux i _ i.isLt)

def level (i : W.Ix) (u : Nat) := (W.sys.A.L - i.val) * W.base + (W.base - u)
def grade (i : W.Ix) (u : Nat) (x : Cell) := W.level i u * W.base + x.depth

variable {W} {i j k : W.Ix} {u v w : Nat} {D : W.Route i j} {E : W.Route j k}
  {x y : Cell}

def Later (i j : W.Ix) (u v : Nat) := i ≠ j ∨ u ≠ v

theorem Slot.inc (s : Slot D u v) : u ≤ v := Nat.le_trans (D.nondecreasing s.low) s.reach

theorem Slot.drop (s : Slot D u v) (d : Later i j u v) : W.level j v < W.level i u := by
  unfold level
  have b := W.bound i
  have c := W.bound j
  have p := s.source
  have q := s.room
  have t := D.later
  have f := s.inc
  by_cases e : i = j
  · subst j
    have : u ≠ v := d.resolve_left (fun r => r rfl)
    omega
  have a : i.val < j.val := Nat.lt_of_le_of_ne t (fun r => e (Fin.ext r))
  have h : W.sys.A.L - j.val + 1 ≤ W.sys.A.L - i.val := by omega
  have l := Nat.mul_le_mul_right W.base h
  rw [Nat.add_mul,Nat.one_mul] at l
  omega

theorem Slot.decrease (s : Slot D u v) (d : Later i j u v) (g : Cell.ok W v y) :
    W.grade j v y < W.grade i u x := by
  have b := Cell.depth_le g
  have t := W.bound j
  have c := s.room
  have l := Nat.mul_le_mul_right W.base (Nat.succ_le_of_lt (s.drop d))
  rw [Nat.succ_mul] at l
  unfold grade
  omega

theorem grade_lower (g : Cell.ok W u y) (l : x.below y) :
    W.grade i u x < W.grade i u y := Nat.add_lt_add_left (Cell.ordered g l) _

theorem Slot.after (s : Slot D u v) (t : Slot E v w) (d : Later i j u v) :
    Later i k u w := by
  by_cases h : i = k
  · right
    intro a
    have p := D.later
    have q := E.later
    have r := s.inc
    have z := t.inc
    subst k
    exact d.elim (fun e => e (Fin.ext (by omega))) (fun f => f (by omega))
  exact Or.inl h

theorem Slot.after' (s : Slot D u v) (t : Slot E v w) (d : Later j k v w) :
    Later i k u w := by
  by_cases h : i = k
  · right
    intro a
    have p := D.later
    have q := E.later
    have r := s.inc
    have z := t.inc
    subst k
    exact d.elim (fun e => e (Fin.ext (by omega))) (fun f => f (by omega))
  exact Or.inl h
end
end YarnI3.Scene
