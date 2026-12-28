import YarnI3.Laver
import F1Segments.Actions

/-! Identify the numerical table recurrence with the independent executable Laver table from the v30 archive. -/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray
open scoped LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7600
variable {d a b z i x y : Nat}

theorem concrete_look {d a b : Nat} (ha : a ≤ d) (p : 0 < a) (hb : b ≤ d) (q : 0 < b) :
    Look d a b (F1.table d a b) := by
  generalize z : d - a = m
  induction m using Nat.strongRecOn generalizing a b with
  | ind m ih =>
    rcases Nat.lt_or_eq_of_le ha with k|rfl
    · induction b with
      | zero => omega
      | succ b j =>
        by_cases g : b = 0
        · subst b
          rw [F1.table_one k]
          exact look_one p k
        have e : b < d := by omega
        have l : 0 < b := by omega
        rw [F1.table_succ k l e]
        have t := F1.table_bound ha l (Nat.le_of_lt e)
        have u := t.2.2 k
        have byrow : Look d (F1.table d a b) (a+1) (F1.table d (F1.table d a b) (a+1)) :=
          ih _ (show d-F1.table d a b < m by omega) t.2.1 t.1 k (Nat.zero_lt_succ _) rfl
        exact look_step k e (j (Nat.le_of_lt e) l) byrow
    rw [F1.table_top]
    exact look_top ⟨q,pa_le.mpr hb⟩

theorem table_eq (p : 0 < a) (ha : a ≤ d) (q : 0 < b) (hb : b ≤ d) :
    star d a b = F1.table d a b :=
  (lookup ⟨p,pa_le.mpr ha⟩ ⟨q,pa_le.mpr hb⟩).unique (concrete_look ha p hb q)

theorem K_eq_row (z i : Nat) : K z i = F1.row z i := by
  induction i with
  | zero => exact k_zero z
  | succ i ih =>
    have h : K z (i+1) = star (2^z) 1 (K z i) := KS z i
    rw [h,ih,F1.row]
    exact table_eq (by decide) (Nat.two_pow_pos _) (F1.row_bound z i).1 (F1.row_bound z i).2

theorem concrete_query (i : Nat) (l : b ≤ z) :
    Query i b z (F1.table (2^z) (F1.row z i) (2^b)) := by
  have h : Query i b z (star (2^z) (K z i) (2^b)) := K_query i (pa_le.mpr l)
  rw [K_eq_row,table_eq (F1.row_bound z i).1 (F1.row_bound z i).2 (Nat.two_pow_pos _)
    (Nat.pow_le_pow_right (by decide) l)] at h
  exact h

theorem concrete_first (i b z : Nat) : First i b z ↔ F1.First i b z := by
  constructor
  · rintro ⟨⟨p,q⟩,c,t,k⟩
    have l := pa_le.mp p
    refine ⟨l,?_,?_⟩
    · have u := (concrete_query i l).unique t
      have w : c < 2^z := k
      simp [F1.hit,u,Nat.ne_of_lt w]
    intro s g e
    have h : F1.table (2^s) (F1.row s i) (2^b) = 2^s :=
      (concrete_query i g).unique (q s (pa_le.mpr g) e)
    simp [F1.hit,h]
  rintro ⟨p,t,q⟩
  refine ⟨⟨pa_le.mpr p,?_⟩,_,concrete_query i p,?_⟩
  · intro s l e
    have u := concrete_query i (pa_le.mp l)
    have k := q s (pa_le.mp l) e
    simp [F1.hit] at k
    rwa [k] at u
  simp [F1.hit] at t
  exact Nat.lt_of_le_of_ne (F1.table_bound (F1.row_bound z i).2
    (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) p)).2.1 t

end
end YarnI3.Dyadic
