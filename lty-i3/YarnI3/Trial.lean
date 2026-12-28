import YarnI3.Comparison
import YarnI3.Schedule

/-! One adaptive finite table system. The last time L is the discarded
stage. All retained stages use the same graph of computation certificates. -/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2400000

structure Trial (H : Periods) (D : Presentation) (h s b : Nat) where
  f : Nat → D.Elem
  L : Nat
  u : Tower.Budget.Tape
  run : (budget H h).Segment D.lt D.need s b f L u
  stop : u.cap L ≤ c H (u.stage L)

variable {H : Periods} {D : Presentation} {h s b : Nat}

theorem trial_iff :
    Nonempty (Trial H D h s b) ↔ (budget H h).Terminal D.lt D.need s b := by
  rw [Tower.Budget.terminal_iff]
  exact ⟨fun ⟨q⟩ => ⟨_,_,_,q.run,q.stop⟩,
    fun ⟨_,_,_,r,k⟩ => ⟨⟨_,_,_,r,k⟩⟩⟩

namespace Trial
variable (A : Trial H D h s b)

def depth (i : Nat) := digit h (A.u.stage i)
def cert (j : Nat) := D.need j (A.f j) (A.f (j+1))

/-- The graph is restricted to the current number domain in both places. -/
def G (i j w : Nat) := j ≤ A.depth i ∧ w ≤ A.depth i ∧ w = A.cert j

variable {i k j w v : Nat}

theorem restrict (p : i ≤ k) (q : k ≤ A.L) (x : j ≤ A.depth i) (y : w ≤ A.depth i) :
    A.G k j w ↔ A.G i j w := by
  have e : A.depth i ≤ A.depth k := A.run.depth_mono p q
  exact ⟨fun l => ⟨x,y,l.2.2⟩,fun l => ⟨Nat.le_trans x e,Nat.le_trans y e,l.2.2⟩⟩

theorem single (p : A.G i j w) (q : A.G k j v) : w = v :=
  p.2.2.trans q.2.2.symm

theorem linked (p : A.G i j w) (q : A.G k (j+1) v) : Presentation.Link w v := by
  rw [p.2.2,q.2.2]
  exact D.need_link _ _ _ _

theorem correct (l : i < A.L) (p : A.G i j w) : D.Match w := by
  rw [p.2.2]
  exact (D.need_ok _ _ _).2.mpr (A.run.good i l j p.1)

theorem next_read (l : i < A.L) (x : j ≤ A.depth i) : A.G (i+1) j (A.cert j) :=
  let p := A.run.tick i l
  ⟨Nat.le_trans x (Nat.le_of_lt p.2.1),p.2.2 j x,rfl⟩

theorem stage_lt (l : i < k) (q : k ≤ A.L) : A.u.stage i < A.u.stage k :=
  Nat.lt_of_lt_of_le (A.run.tick i (Nat.lt_of_lt_of_le l q)).1 (A.run.stage_mono l q)

theorem depth_lt (l : i < k) (q : k ≤ A.L) : A.depth i < A.depth k :=
  Nat.lt_of_lt_of_le (A.run.tick i (Nat.lt_of_lt_of_le l q)).2.1 (A.run.depth_mono l q)

theorem sink (a : Total) (p : i ≤ k) (q : k ≤ A.L) :
    act (A.u.cap k) (Ray.block (A.u.cap k) (A.u.stage i) (A.u.stage k - A.u.stage i))
      (A.u.cap i) = A.u.cap k := by
  rw [block_clipped H a (A.run.stage_mono p q),Nat.min_eq_left (A.run.bound p q)]

theorem usable_next (a : Total) (hh : 2 ≤ h) (clock : time h 0 ≤ s) (l : i < A.L)
    {U : Nat → Nat} (u : Usable H h (A.u.stage i) (A.u.cap i) U) :
    i+1 < A.L ∧ (yarn H).push (A.u.stage i) (A.u.stage (i+1)) (U 1) < A.u.cap (i+1) := by
  cases h with
  | zero => omega
  | succ h =>
    have p := u.protect a (by omega)
      (Nat.le_trans clock (A.run.starts (Nat.le_of_lt l))) (Nat.le_of_lt (A.run.tick i l).1)
    rw [← A.run.move i l] at p
    refine ⟨?_,p.2⟩
    have e := Nat.lt_of_le_of_lt p.1 p.2
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ A.L from l) with eq | lt
    · rw [eq] at e
      exact (Nat.not_le_of_lt e A.stop).elim
    exact lt

/-- Availability is at a genuinely retained time. There is no claim that
every coordinate of the earlier column survives. -/
theorem certificates (a : Total) (hh : 2 ≤ h) (clock : time h 0 ≤ s) (l : i < A.L)
    {U : Nat → Nat} (u : Usable H h (A.u.stage i) (A.u.cap i) U) :
    i+1 < A.L ∧ ∀ j, j ≤ A.depth i → ∃ w, A.G (i+1) j w ∧ D.Match w := by
  have m := (A.usable_next a hh clock l u).1
  exact ⟨m,fun j k => ⟨_,A.next_read l k,A.correct m (A.next_read l k)⟩⟩

end Trial
end
end YarnI3.Dyadic
