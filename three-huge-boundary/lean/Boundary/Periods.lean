import Almost
import ThirdPeriods

/-!
Both conclusions concern the very same ordinary finite Laver tables.
We transport the upper proof by the uniqueness of the operation. This
also reconciles the least order for exact period 32 with the first
crossing used by the syntax of the short-proof theorem.
-/
set_option autoImplicit false
universe u
namespace Q5Bounds.Boundary
open Q5 ThirdBarrier

def present {s : Nat} (T : FiniteTable s) : LaverLowerBounds.FiniteTable s :=
  ⟨T.positive, T.op, T.left_distrib, T.right_one⟩

theorem entries (n a b : Nat) :
    (ThreeHuge.tables n).mul a b = (tables n).mul a b :=
  (ThreeHuge.tables n).mul_unique (present (tables n)) a b

theorem full_period (n : Nat) :
    ThreeHuge.Period32 n ↔ period n 1 = 2^5 := by
  have z : ThreeHuge.Period32 n ↔ (tables n).FirstZero 1 32 := by
    unfold ThreeHuge.Period32 LaverLowerBounds.FiniteTable.FirstZero FiniteTable.FirstZero
    simp only [entries]
  rw [z]
  constructor
  · intro h
    exact Nat.le_antisymm ((tables n).firstZero_le_of_zero (period_spec n 1) h.1 h.2.1)
      ((tables n).firstZero_le_of_zero h (period_spec n 1).1 (period_spec n 1).2.1)
  · intro e
    have h : period n 1 = 32 := e
    rw [← h]
    exact period_spec n 1

theorem q5_same (n : Nat) : ThreeHuge.Q5 n ↔ FirstAt 1 (2^5) n := by
  constructor
  · rintro ⟨p,l⟩
    have e := (full_period n).mp p
    have ok : ∃ d, 32 ≤ period d 1 := ⟨n,e.ge⟩
    have q := q5_spec ok
    have hit : period (q5 ok) 1 = 2^5 := threshold_exact (k:=5) q.1 q.2
    have nt : n ≤ q5 ok := le_of_not_gt fun lt => l _ lt ((full_period _).mpr hit)
    exact ⟨e,fun d hd => q.2 _ (hd.trans_le nt)⟩
  · rintro ⟨e,l⟩
    exact ⟨(full_period n).mpr e,fun m lt h => (l m lt).ne ((full_period m).mp h)⟩

theorem five_of_almost (h : ThreeHuge.AH3.{u}) : ∃ n, FirstAt 1 (2^5) n := by
  obtain ⟨n,w⟩ := ThreeHuge.q5_of_AH3 h
  exact ⟨n,(q5_same n).mp w⟩

#print axioms entries
#print axioms q5_same
#print axioms five_of_almost
end Q5Bounds.Boundary
