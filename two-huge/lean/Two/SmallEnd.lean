import Two.SmallPeriod
import Two.A17

/-! A strictly smaller finite endpoint for the entire reflection proof.
The q(5) entrance remains independent of this order-17 computation. -/
set_option autoImplicit false
namespace Q5Bounds.Q5
open FiniteTable Lower Two.Small

theorem q13_exists_of_q5 (h : ∃ d, 32 ≤ period d 1) :
    ∃ d, 2^17 ≤ period d 13 :=
  from_q5_for_13 (A17.thirteen (tables 17)) h

theorem q13_lt_q5 (k : ∃ d, 2^17 ≤ period d 13) (h : ∃ d, 32 ≤ period d 1) :
    q13_17 k < q5 h := by
  have a := below_q5 (A17.thirteen (tables 17)) h k
  exact a.1.trans_lt a.2

theorem strictly_below_13 (h : ∃ d, 2^17 ≤ period d 13) :
    ∃ c, c < bound tables (q13_17 h) ∧ bound tables (q13_17 h) + 1 < q13_17 h ∧
      ∀ {n s}, n ≤ gridLimit → 2 ≤ s → s < n → Two.Diagram tables c n s :=
  early_windows (A17.thirteen (tables 17)) h

/-- In each witnessing table the action endpoint is one below
the least table order. The auxiliary term B(6) is strictly smaller. -/
theorem compare13 (h : ∃ d, 32 ≤ period d 1) (k : ∃ d, 2^17 ≤ period d 13) :
    let m := q5 h
    let F := act tables m
    F 13 2 = 16 ∧ F 13 16 + 1 = q13_17 k ∧
    bound tables m < F 13 16 ∧ F 13 16 < F 11 4 ∧ F 11 4 < F 1 4 ∧ F 1 4 < m := by
  let e := A17.thirteen (tables 17)
  obtain ⟨r,t⟩ := thirteenChain tables _ e (first_row_at_q5 h)
  have low := row13_size tables _ r
  exact ⟨(act13 tables _ e).trans (Nat.min_eq_right (by omega)),
    row13_min k r,t⟩

#print axioms q13_lt_q5
#print axioms strictly_below_13
#print axioms compare13
end Q5Bounds.Q5
