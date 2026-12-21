import Q5Bounds.Q5.Lower

/-!
# The proof-theoretic lower bound for q(5)

Let T be ZFC with unboundedly many cofinal 2-huge cardinals. Consider the
sentences ∃ n, δ(n) with δ bounded arithmetic that admit a T-proof of at
most f_{ε₀}(120) symbols. Each has a standard witness by `q5_witness_bound`.
The least natural upper bound of their least witnesses is `maxLeastWitness`.

Assuming the first-row period ever reaches 32, that maximum lies strictly
below the first index where this happens.
-/

namespace Q5Bounds
open Q5 Q5.Lower

theorem q5_theory_bound (h : ∃ d, 32 ≤ period d 1) :
    maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon 120) < q5 h := by
  apply WitnessBound.leastWitnesses_lt (q5_witness_bound h)
  -- The table at index zero has period one.
  apply Nat.pos_of_ne_zero
  intro zero
  have big := (q5_spec h).1
  rw [zero] at big
  exact (by decide : ¬32 ≤ 1) (Nat.le_trans big
    ((tables 0).firstZero_le_of_zero (period_spec 0 1) Nat.one_pos rfl))

/-- The length allowance is strictly greater than a tower of ten 2s. -/
theorem q5_twohuge (h : ∃ d, 32 ≤ period d 1) :
    Two.tower 10 1 < symbolLimit ∧ maxLeastWitness ZFCsuperTwo symbolLimit < q5 h :=
  ⟨Two.aboveTower, theory_bound_of_funded (Two.fromPeriod (firstTable h))⟩

end Q5Bounds

#print axioms Q5Bounds.q5_theory_bound
#print axioms Q5Bounds.q5_twohuge
#print axioms Q5Bounds.Q5.witness_limit_of_funded
