import Two.SmallThreshold
import Q5Bounds.Q5.Index

/-!
The least order whose thirteenth row has period at least 2^17.
This module only needs the one indicated entry of A₁₇. In particular
the comparison between thresholds does not presuppose I3.
-/
set_option autoImplicit false
namespace Q5Bounds.Q5
open FiniteTable Lower Two.Small

noncomputable def q13_17 (h : ∃ d, 2^17 ≤ period d 13) : Nat := by
  classical
  exact Nat.find h

theorem q13_17_spec (h : ∃ d, 2^17 ≤ period d 13) :
    2^17 ≤ period (q13_17 h) 13 ∧ ∀ d, d < q13_17 h → period d 13 < 2^17 := by
  classical
  exact ⟨Nat.find_spec h,fun _ hd => Nat.lt_of_not_ge (Nat.find_min h hd)⟩

theorem q13_17_row (h : ∃ d, 2^17 ≤ period d 13) : Row13 tables (q13_17 h) :=
  fun _ hp => Nat.le_trans (q13_17_spec h).1
    ((tables (q13_17 h)).firstZero_le_of_zero (period_spec _ _) hp.1 hp.2.1)

theorem row13_period {m : Nat} (h : Row13 tables m) : 2^17 ≤ period m 13 :=
  h _ (period_spec _ _)

theorem row13_min {m : Nat} (h : ∃ d, 2^17 ≤ period d 13)
    (r : Row13 tables m) : act tables m 13 16 + 1 = q13_17 h := by
  obtain ⟨hit,before⟩ := threshold tables m ((row13_live tables m).mp r)
  apply Nat.le_antisymm
  · by_contra bad
    exact (row13_iff _ _).mp (q13_17_row h) (before _ (by omega))
  · by_contra bad
    exact Nat.not_le_of_gt ((q13_17_spec h).2 _ (by omega : act tables m 13 16 + 1 < q13_17 h))
      (row13_period ((row13_iff tables _).mpr hit))

theorem first_row_at_q5 (h : ∃ d, 32 ≤ period d 1) :
    PeriodAtLeast32 (tables (q5 h)) :=
  fun _ hp => Nat.le_trans (q5_spec h).1
    ((tables (q5 h)).firstZero_le_of_zero (period_spec _ _) hp.1 hp.2.1)

variable (cert : (tables 17).mul 13 4 = 65536)
include cert

theorem from_q5_for_13 (h : ∃ d, 32 ≤ period d 1) :
    ∃ d, 2^17 ≤ period d 13 :=
  ⟨q5 h,row13_period (thirteenChain tables _ cert (first_row_at_q5 h)).1⟩

theorem below_q5 (h : ∃ d, 32 ≤ period d 1) (k : ∃ d, 2^17 ≤ period d 13) :
    q13_17 k ≤ act tables (q5 h) 11 4 ∧ act tables (q5 h) 11 4 < q5 h := by
  obtain ⟨r,_,b,c,d⟩ := thirteenChain tables _ cert (first_row_at_q5 h)
  rw [← row13_min k r]
  exact ⟨b,c.trans d⟩

theorem early_windows (h : ∃ d, 2^17 ≤ period d 13) :
    ∃ c, c < bound tables (q13_17 h) ∧ bound tables (q13_17 h) + 1 < q13_17 h ∧
      ∀ {n s}, n ≤ gridLimit → 2 ≤ s → s < n → Two.Diagram tables c n s := by
  have r := q13_17_row h
  obtain ⟨c,a,b,d,w⟩ := thirteenWindow tables _ cert r
  exact ⟨c,a, Nat.lt_of_le_of_lt b d, w⟩

#print axioms below_q5
#print axioms early_windows
end Q5Bounds.Q5
