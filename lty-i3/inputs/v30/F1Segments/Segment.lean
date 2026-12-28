import F1Segments.Numbering

namespace F1
universe u
variable {X : Type u} [LT X]

/-- Formula (2), expressed positively for a bad sequence. -/
def Desc (κ : Nat → X) (j : Nat → X → X) (m : Nat) (ξ : Nat → X) : Prop :=
  ∀ i, ξ i < κ (i+m) ∧ ξ (i+1) < j i (ξ i)

def NoDesc (κ : Nat → X) (j : Nat → X → X) (m : Nat) : Prop :=
  ∀ ξ, ¬ Desc κ j m ξ

theorem NoDesc.shrink {κ : Nat → X} {j : Nat → X → X} {m r : Nat}
    (h : NoDesc κ j m) (L : Linear X) (incr : ∀ i, κ i < κ (i+1)) (p : r ≤ m) :
    NoDesc κ j r := by
  intro ξ bad
  apply h ξ; intro i
  refine ⟨?_, (bad i).2⟩
  rcases Nat.lt_or_eq_of_le p with q|q
  · exact L.trans (bad i).1 (steps_lt L incr (by omega))
  · subst m; exact (bad i).1

/-- Extend the recursion to all times by an absorbing zero. -/
def next (K : Nat → Nat → Nat) (i b : Nat) :=
  if b = 0 then 0 else K i b - 1

def height (K : Nat → Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => next K i (height K x i)

namespace Trace
open Term
variable (T : Trace X)

/-- The right powers act on the critical orbit as claimed in §1. -/
theorem ld_crit (a b c : Term) :
    T.crit (a ◃ (b ◃ c)) = T.crit ((a ◃ b) ◃ (a ◃ c)) :=
  T.separate (T.dist _ a b c) (T.order.irrefl _)

theorem shift (i n : Nat) (h : i ≤ n) : T.jmap i (T.kappa n) = T.kappa (n+1) := by
  induction i generalizing n with
  | zero => exact (T.appCrit j (right n)).symm
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      change T.act (j ◃ right i) (T.crit (j ◃ right n)) = T.crit (j ◃ right (n+1))
      rw [← T.appCrit, ← T.ld_crit, T.appCrit, T.appCrit, T.appCrit]
      exact congrArg (T.act j) (ih n (by omega))

theorem kappa_lt (n : Nat) : T.kappa n < T.kappa (n+1) := by
  rw [← T.shift n n (Nat.le_refl n)]
  exact T.moves _

theorem start_bound {x m : Nat} (h : x < m) : T.gamma x < T.kappa m := by
  rw [← T.c_spec]
  have := T.c_ge m
  exact T.strict (by omega)

theorem next_lt (i : Nat) {b : Nat} (p : 0 < b) :
    T.gamma (next T.K i b) < T.jmap i (T.gamma b) := by
  rw [← T.K_spec, next, ite_eq_right (by omega)]
  have := T.K_infl i b
  exact T.strict (by omega)

/-- A zero reached anywhere yields a finite run from the start. -/
theorem run_to {x t : Nat} (h : height T.K x t = 0) :
    ∀ i, i ≤ t → ∃ out, Run i (height T.K x i) out := by
  intro i le
  by_cases e : height T.K x i = 0
  · rw [e]; exact ⟨_,.done _⟩
  · have ne : i ≠ t := by intro p; subst i; contradiction
    obtain ⟨out,r⟩ := run_to h (i+1) (by omega)
    refine ⟨out,.step (by omega) (T.first i _) ?_⟩
    rw [height,next,ite_eq_right e] at r
    exact r
termination_by i => t-i
decreasing_by omega

theorem halted {x t : Nat} (h : height T.K x t = 0) : ∃ out, Value x out :=
  T.run_to h 0 (Nat.zero_le _)

theorem nonhalt_desc {x m : Nat} (small : x < m) (no : ¬ ∃ out, Value x out) :
    Desc T.kappa T.jmap m (fun i => T.gamma (height T.K x i)) := by
  have step (i : Nat) :
      T.gamma (height T.K x (i+1)) < T.jmap i (T.gamma (height T.K x i)) := by
    have ne : height T.K x i ≠ 0 := fun h => no (T.halted h)
    rw [height]; exact T.next_lt _ (Nat.pos_of_ne_zero ne)
  intro i
  refine ⟨?_,step i⟩
  induction i with
  | zero => rw [Nat.zero_add]; exact T.start_bound small
  | succ i ih =>
    have v := T.increasing (right i) ih
    change T.jmap i _ < T.jmap i _ at v
    rw [T.shift i (i+m) (by omega)] at v
    rw [show i+1+m = i+m+1 by omega]
    exact T.order.trans (step i) v

/-- Proposition 3.1, mathematical content with the local trace hypotheses explicit. -/
theorem segment_halts {m : Nat} (seg : NoDesc T.kappa T.jmap m)
    {x : Nat} (small : x < m) : ∃ out, Value x out := by
  apply Classical.byContradiction
  exact fun no => seg _ (T.nonhalt_desc small no)

end Trace

/-- No single witness is required to work at all numeral widths. -/
theorem total_of_segments
    (W : ∀ m : Nat, 0 < m → ∃ T : Trace X, NoDesc T.kappa T.jmap m) : Total := by
  intro x
  obtain ⟨T,h⟩ := W (x+1) (by omega)
  exact T.segment_halts h (by omega)
end F1
