import F1Segments.Program

/-! Direct results from the numerical recursion. No embedding, trace,
unbounded period or table-family axiom is used anywhere in this file. -/
namespace F1
namespace Finite

def inc (N a : Nat) := if a < N then a+1 else 1
def red (N a : Nat) := if a ≤ N then a else a-N
def Last (N : Nat) := ∀ a, 0 < a → a ≤ N → table N a N = N

theorem first_col {N a} (u : a ≤ N) : table N a 1 = inc N a := by
  rcases Nat.lt_or_eq_of_le u with h|h
  · rw [table_one h,inc,ite_eq_left h]
  · subst a; rw [table_top,inc,ite_eq_right (by omega)]

theorem cyclic {N a b} (last : Last N) (p : 0 < a) (u : a ≤ N)
    (q : 0 < b) (v : b ≤ N) :
    table N a (inc N b) = table N (table N a b) (inc N a) := by
  rcases Nat.lt_or_eq_of_le u with ha|ha
  · rw [inc,inc,ite_eq_left ha]
    rcases Nat.lt_or_eq_of_le v with hb|hb
    · rw [ite_eq_left hb, table_succ ha q hb]
    · subst b; rw [ite_eq_right (by omega),last a p u,table_top,table_one ha]
  · subst a; rw [table_top,table_top,show inc N N = 1 by simp [inc],first_col v]

theorem red_inc {N a : Nat} (ha : a < N*2) :
    red N (a+1) = inc N (red N a) := by
  unfold red inc; split <;> split <;> split <;> omega

theorem red_bound {N a : Nat} (p : 0 < a) (q : a ≤ N*2) :
    0 < red N a ∧ red N a ≤ N := by unfold red; split <;> omega

/-- Projection of A_{s+1} to A_s, with the last-column law needed only
at the smaller size. -/
theorem project {N a b} (last : Last N) (p : 0 < a) (u : a ≤ N*2)
    (q : 0 < b) (v : b ≤ N*2) :
    red N (table (N*2) a b) = table N (red N a) (red N b) := by
  rcases Nat.lt_or_eq_of_le u with ha|ha
  · have ra := red_bound p u
    cases b with
    | zero => omega
    | succ b =>
      by_cases hb : b = 0
      · subst b
        rw [table_one ha, red_inc ha, show red N 1 = 1 by unfold red; split <;> omega,first_col ra.2]
      have pb : 0 < b := by omega
      have t := table_bound u pb (by omega : b ≤ N*2)
      have gt := t.2.2 ha
      have rb := red_bound pb (by omega : b ≤ N*2)
      have h₁ := project last p u pb (by omega)
      have h₂ := project last t.1 t.2.1 (by omega : 0 < a+1) ha
      rw [table_succ ha pb v,h₂,h₁,red_inc ha,red_inc (by omega : b < N*2),
        cyclic last ra.1 ra.2 rb.1 rb.2]
  · subst a
    rw [table_top,show red N (N*2) = N by unfold red; split <;> omega,table_top]
termination_by (N*2-a,b)
decreasing_by all_goals decreasing_tactic

/-- Iteration of a fixed function, with composition on either side. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem iter_add (f : Nat → Nat) (s t x : Nat) :
    iter f (s+t) x = iter f t (iter f s x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc,iter,ih,iter]

theorem iter_comm (f : Nat → Nat) (s t x : Nat) :
    iter f s (iter f t x) = iter f t (iter f s x) := by
  rw [← iter_add,← iter_add,Nat.add_comm]

theorem iterate_row {N a b} (p : a < N) (q : 0 < b) (v : b ≤ N) :
    iter (fun c => table N c (a+1)) b N = table N a b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : b = 0
    · subst b; simp only [iter,table_top,table_one p]
    · rw [iter,ih (by omega) (by omega),table_succ p (by omega) v]

theorem returns {N a c : Nat} (p : a < N) (u : c ≤ N) :
    ∃ t, iter (fun x => table N x (a+1)) t c = N := by
  rcases Nat.lt_or_eq_of_le u with h|h
  · have v := table_bound u (by omega : 0 < a+1) p
    have b := v.2.2 h
    obtain ⟨t,e⟩ := returns p v.2.1
    exact ⟨1+t,by rw [iter_add]; exact e⟩
  · exact ⟨0,h⟩
termination_by N-c
decreasing_by omega

theorem lift_last {N : Nat} (hn : 0 < N) (last : Last N) : Last (N*2) := by
  intro a p u
  rcases Nat.lt_or_eq_of_le u with h|h
  · let f := fun x => table (N*2) x (a+1)
    have alt (b) (q : 0 < b) (r : b ≤ N*2) (v : red N b = N) :
        iter f b (N*2) = N ∨ iter f b (N*2) = N*2 := by
      have ra := red_bound p u
      have e := project last p u q r
      rw [v,last _ ra.1 ra.2] at e
      unfold f; rw [iterate_row h q r]
      unfold red at e; split at e <;> omega
    have v := alt N hn (by omega) (by simp [red])
    have w := alt (N*2) (by omega) (by omega) (by unfold red; split <;> omega)
    rw [← iterate_row h (by omega) (by omega)]
    change iter f (N*2) (N*2) = N*2
    rw [Nat.mul_two N] at w ⊢
    rw [iter_add] at w ⊢
    rw [Nat.mul_two] at v
    rcases v with e|e
    · rw [e] at w ⊢
      rcases w with k | k
      · obtain ⟨t,ht⟩ := returns (c := N) h (by omega)
        change iter f t N = N*2 at ht
        rw [Nat.mul_two] at ht
        have eq := iter_comm f N t N
        rw [ht,k,ht,e] at eq
        omega
      · exact k
    · rw [e,e]
  · subst a; exact table_top

theorem last (s : Nat) : Last (2^s) := by
  induction s with
  | zero =>
    intro a p q; have e : a = 1 := by simp at q; omega
    subst a; exact table_top
  | succ s ih => rw [Nat.pow_succ]; exact lift_last (Nat.two_pow_pos _) ih

end Finite
end F1
