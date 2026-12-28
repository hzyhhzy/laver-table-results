import Std

/-! Qi, Definition 4.13. Rows and columns are numbered 1,...,N (N denotes zero).
The guard in the recursive program is proved redundant for all legal lookups. -/
namespace F1

def table (N a b : Nat) : Nat :=
  if a < N then
    if 1 < b then
      let c := table N a (b-1)
      if a < c then table N c (a+1) else a+1
    else a+1
  else b
termination_by (N-a, b)
decreasing_by all_goals decreasing_tactic

theorem table_top {N b : Nat} : table N N b = b := by
  rw [table]; simp

theorem table_one {N a : Nat} (ha : a < N) : table N a 1 = a+1 := by
  rw [table]; simp [ha]

theorem table_bound {N a b : Nat} (ha : a ≤ N) (hb : 0 < b) (hb' : b ≤ N) :
    0 < table N a b ∧ table N a b ≤ N ∧ (a < N → a < table N a b) := by
  by_cases h : a < N
  · rw [table, ite_eq_left h]
    split
    · have h₁ := table_bound (a := a) (b := b-1) ha (by omega) (by omega)
      have h₂ := h₁.2.2 h
      dsimp only
      rw [ite_eq_left h₂]
      by_cases he : table N a (b-1) = N
      · rw [he, table_top]; omega
      · have h₃ := table_bound (a := table N a (b-1)) (b := a+1)
          h₁.2.1 (by omega) (by omega)
        have := h₃.2.2 (by omega)
        omega
    · omega
  · have e : a = N := by omega
    subst a; rw [table_top]; omega
termination_by (N-a,b)
decreasing_by all_goals decreasing_tactic

theorem table_succ {N a b : Nat} (ha : a < N) (hb : 0 < b) (hb' : b < N) :
    table N a (b+1) = table N (table N a b) (a+1) := by
  have h := (table_bound (Nat.le_of_lt ha) hb (Nat.le_of_lt hb')).2.2 ha
  rw [table, ite_eq_left ha, ite_eq_left (by omega : 1 < b+1), Nat.add_sub_cancel]
  exact ite_eq_left h

def row (z : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => table (2^z) 1 (row z i)

theorem row_bound (z i : Nat) : 0 < row z i ∧ row z i ≤ 2^z := by
  have p := Nat.two_pow_pos z
  induction i with
  | zero => simp only [row]; omega
  | succ i ih =>
    have h := table_bound (a := 1) (by omega) ih.1 ih.2
    exact ⟨h.1, h.2.1⟩

def hit (i b z : Nat) : Bool := table (2^z) (row z i) (2^b) != 2^z

/-- First success in the inner loop, starting at z = b. -/
def First (i b z : Nat) : Prop :=
  b ≤ z ∧ hit i b z = true ∧ ∀ t, b ≤ t → t < z → hit i b t = false

theorem first_unique {i b z w : Nat} (hz : First i b z) (hw : First i b w) :
    z = w := by
  rcases Nat.lt_trichotomy z w with h | h | h
  · have := hw.2.2 z hz.1 h; simp [hz.2.1] at this
  · exact h
  · have := hz.2.2 w hw.1 h; simp [hw.2.1] at this

/-- Finite executions. i counts completed rounds. The public output counts from one. -/
inductive Run : Nat → Nat → Nat → Prop
  | done (i) : Run i 0 (i+1)
  | step {i b z out} : 0 < b → First i b z → Run (i+1) (z-2) out → Run i b out

def Value (x out : Nat) : Prop := Run 0 x out
def Total : Prop := ∀ x, ∃ out, Value x out

theorem Run.unique {i b out out' : Nat} (a : Run i b out) (d : Run i b out') :
    out = out' := by
  induction a generalizing out' with
  | done i => cases d with
    | done => rfl
    | step h => omega
  | step hb hz _ ih => cases d with
    | done => omega
    | step _ hw r => cases first_unique hz hw; exact ih r

/-- A bounded verifier for the entire computation. Each list entry records a first hit. -/
def verify (i b out : Nat) : List Nat → Bool
  | [] => b == 0 && out == i+1
  | z::zs => decide (0 < b) && decide (b ≤ z) && hit i b z &&
      (List.range z).all (fun t => decide (t < b) || !(hit i b t)) &&
      verify (i+1) (z-2) out zs

theorem verify_cons (i b out z : Nat) (zs : List Nat) :
    verify i b out (z::zs) = true ↔
    0 < b ∧ First i b z ∧ verify (i+1) (z-2) out zs = true := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', First]
  constructor
  · rintro ⟨⟨⟨⟨p,q⟩,r⟩,s⟩,t⟩
    exact ⟨p,⟨q,r,fun n l u => (s n u).resolve_left (by omega)⟩,t⟩
  · rintro ⟨p,⟨q,r,s⟩,t⟩
    exact ⟨⟨⟨⟨p,q⟩,r⟩,fun n u => if h : n < b then .inl h else .inr (s n (by omega) u)⟩,t⟩

theorem run_iff_record (i b out : Nat) : Run i b out ↔ ∃ zs, verify i b out zs = true := by
  constructor
  · intro h
    induction h with
    | done i => exact ⟨[], by simp [verify]⟩
    | @step i b z out p q _ ih =>
      obtain ⟨zs,hz⟩ := ih
      exact ⟨z::zs, (verify_cons ..).mpr ⟨p,q,hz⟩⟩
  · rintro ⟨zs,hz⟩
    induction zs generalizing i b with
    | nil =>
      simp [verify] at hz
      rcases hz with ⟨rfl,rfl⟩
      exact .done _
    | cons z zs ih =>
      obtain ⟨p,q,r⟩ := (verify_cons ..).mp hz
      exact .step p q (ih _ _ r)

theorem total_iff_records : Total ↔ ∀ x, ∃ out zs, verify 0 x out zs = true := by
  simp only [Total, Value, run_iff_record]

end F1
