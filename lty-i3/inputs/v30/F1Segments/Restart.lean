import F1Segments.Finite

namespace F1
namespace Finite

/-- Left distributivity of the concrete program, including the zero row. -/
theorem ld {N a b c : Nat} (l : Last N) (p : 0 < a) (u : a ≤ N)
    (q : 0 < b) (v : b ≤ N) (r : 0 < c) (w : c ≤ N) :
    table N a (table N b c) = table N (table N a b) (table N a c) := by
  rcases Nat.lt_or_eq_of_le u with ha|ha
  · rcases Nat.lt_or_eq_of_le v with hb|hb
    · cases c with
      | zero => omega
      | succ c =>
        by_cases z : c = 0
        · subst c; rw [table_one hb,table_one ha,table_succ ha q hb]
        have pc : 0 < c := by omega
        have ab := table_bound u q v
        have ac := table_bound u pc (by omega : c ≤ N)
        have bc := table_bound v pc (by omega : c ≤ N)
        have ag := ab.2.2 ha
        have bg := bc.2.2 hb
        have e₁ := ld l p u bc.1 bc.2.1 (by omega : 0 < b+1) hb
        have e₂ := ld l p u q v pc (by omega)
        have e₃ := ld l ab.1 ab.2.1 ac.1 ac.2.1 (by omega : 0 < a+1) ha
        rw [table_succ hb pc w,e₁,e₂,table_succ ha q hb,← e₃,table_succ ha pc w]
    · subst b; rw [table_top,l _ p u,table_top]
  · subst a; simp only [table_top]
termination_by (N-a,N-b,c)
decreasing_by all_goals decreasing_tactic

theorem double_zero {N a b} (u : a ≤ N) (p : 0 < b) (v : b*2 ≤ N)
    (e : table N a b = N) : table N a (b*2) = N := by
  rcases Nat.lt_or_eq_of_le u with h|h
  · rw [← iterate_row h (by omega) v,Nat.mul_two,iter_add,iterate_row h p (by omega),e,
      iterate_row h p (by omega),e]
  · subst a; rw [table_top] at e; omega

theorem up_zero {z a b c} (u : a ≤ 2^z) (h : b ≤ c) (l : c ≤ z)
    (e : table (2^z) a (2^b) = 2^z) : table (2^z) a (2^c) = 2^z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  induction n with
  | zero => exact e
  | succ n ih =>
    have bound := Nat.pow_le_pow_right (n := 2) (by decide) l
    rw [← Nat.add_assoc, Nat.pow_succ] at bound ⊢
    exact double_zero u (Nat.two_pow_pos _) bound (ih (by omega) (by omega))

theorem hit_lower {i z b c} (h : hit i b z = true) (l : b ≤ z) (p : c ≤ b) :
    hit i c z = true := by
  simp only [hit,bne_iff_ne] at *
  exact fun e => h (up_zero (row_bound z i).2 p l e)

theorem hit_gt {i z b} (p : b ≤ z) (h : hit i b z = true) : b < z := by
  rcases Nat.lt_or_eq_of_le p with l|l
  · exact l
  · subst b
    have a := row_bound z i
    simp [hit,last z _ a.1 a.2] at h

theorem row_proj (i z : Nat) : red (2^z) (row (z+1) i) = row z i := by
  induction i with
  | zero =>
    have := Nat.two_pow_pos z
    change (if 1 ≤ 2^z then 1 else 1 - 2^z) = 1
    exact ite_eq_left (show 1 ≤ 2^z by omega)
  | succ i ih =>
    have q := row_bound (z+1) i
    rw [Nat.pow_succ] at q
    have p := Nat.two_pow_pos z
    rw [row,row, Nat.pow_succ,project (last z) (by decide : 0 < 1) (by omega) q.1 q.2,
      ih,show red (2^z) 1 = 1 by unfold red; split <;> omega]

theorem hit_up {i b z} (p : b ≤ z) (h : hit i b z = true) : hit i b (z+1) = true := by
  simp only [hit,bne_iff_ne] at *
  intro bad
  have a := row_bound (z+1) i
  rw [Nat.pow_succ] at bad a
  have q := Nat.pow_le_pow_right (n := 2) (by decide) p
  have e := project (last z) a.1 a.2 (Nat.two_pow_pos b) (by omega)
  rw [bad,row_proj,show red (2^z) (2^b) = 2^b by simp [red,q],
    show red (2^z) (2^z*2) = 2^z by unfold red; split <;> omega] at e
  exact h e.symm

theorem first_exists {i b z} (l : b ≤ z) (h : hit i b z = true) :
    ∃ t, t ≤ z ∧ First i b t := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases p : ∃ t, b ≤ t ∧ t < z ∧ hit i b t = true
    · obtain ⟨t,q,r,s⟩ := p
      obtain ⟨w,v,e⟩ := ih t r q s
      exact ⟨w,by omega,e⟩
    · refine ⟨z,Nat.le_refl _,l,h,?_⟩
      intro t q r
      cases e : hit i b t with
      | false => rfl
      | true => exact (p ⟨t,q,r,e⟩).elim

theorem first_smaller {i a z b} (h : First i a z) (p : b ≤ a) :
    ∃ w, w ≤ z ∧ First i b w :=
  first_exists (Nat.le_trans p h.1) (hit_lower h.2.1 h.1 p)

end Finite

/-- Simultaneous monotonicity and change of starting time. -/
theorem Run.restart {i a out} (r : Run i a out) :
    ∀ t d, i ≤ t → t+d ≤ i+a → ∃ y, Run t d y ∧ y ≤ out := by
  induction r with
  | done i =>
    intro t d lo hi
    have : d = 0 := by omega
    subst d; exact ⟨_,.done _,by omega⟩
  | @step i a z y p hz _ ih =>
    intro t d lo hi
    have f := Finite.hit_gt hz.1 hz.2.1
    by_cases u : i = t
    · subst t
      by_cases v : d = 0
      · subst d
        obtain ⟨w,h,b⟩ := ih (i+1) 0 (by omega) (by omega)
        cases h with
        | done => exact ⟨_,.done _,by omega⟩
        | step q => omega
      · obtain ⟨w,l,hw⟩ := Finite.first_smaller hz (by omega : d ≤ a)
        obtain ⟨r',e,s⟩ := ih (i+1) (w-2) (by omega) (by omega)
        exact ⟨_,.step (by omega) hw e,s⟩
    · exact ih t d (by omega) (by omega)

theorem arbitrary_start (tot : Total) (s b : Nat) : ∃ out, Run s b out := by
  obtain ⟨_,r⟩ := tot (s+b)
  obtain ⟨y,h,_⟩ := r.restart s b (by omega) (by omega)
  exact ⟨y,h⟩

theorem total_iff_restart : Total ↔ ∀ i b, ∃ out, Run i b out :=
  ⟨arbitrary_start,fun h x => h 0 x⟩

theorem unbounded_first_row (tot : Total) (b : Nat) :
    ∃ z, b < z ∧ table (2^z) 1 (2^b) ≠ 2^z := by
  obtain ⟨y,r⟩ := tot (b+1)
  cases r with
  | step _ e =>
    have h := Finite.hit_lower e.2.1 e.1 (Nat.le_succ b)
    exact ⟨_,Finite.hit_gt (Nat.le_trans (Nat.le_succ b) e.1) h,(bne_iff_ne.mp h)⟩

end F1
