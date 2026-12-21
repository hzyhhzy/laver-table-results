import Two.Tight

/-!
The order of the first crossing is the first exact period, on either row.
All numerical inferences in this file are separate from the construction of
the bounded reflection proof.
-/
set_option autoImplicit false
namespace Q5Bounds.Q5
open FiniteTable Lower Two.Small
open LaverWA0 WholenessProof RawEndpoint

theorem threshold_exact {a d k : Nat} (v : 2^k ≤ period d a)
    (u : ∀ e, e < d → period e a < 2^k) : period d a = 2^k := by
  apply Nat.le_antisymm _ v
  cases d with
  | zero =>
    have hv := (tables 0).firstZero_le_of_zero (period_spec 0 a) (by decide : 0 < 2^0)
      (by rw [← (tables 0).mul_mod_right a (2^0), Nat.mod_self, (tables 0).mul_zero])
    exact hv.trans (Nat.one_le_pow _ _ (by decide))
  | succ d =>
    have small := u d (Nat.lt_succ_self d)
    obtain ⟨j,_,hj⟩ := period_is_power_two tables d a _ (period_spec d a)
    rw [hj] at small
    have h : j < k := lt_of_not_ge (fun r => Nat.not_le_of_gt small
      (Nat.pow_le_pow_right (by decide) r))
    rcases period_stays_or_doubles (tables (d+1)) (tables d)
      (period_spec (d+1) a) (period_spec d a) with eq | dbl
    · exact (v.not_gt (eq.trans_lt (u _ (Nat.lt_succ_self _)))).elim
    · rw [dbl,hj,Nat.mul_comm,← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) h

theorem q13_exact (h : ∃ d, 2^17 ≤ period d 13) : period (q13_17 h) 13 = 2^17 :=
  threshold_exact (q13_17_spec h).1 (q13_17_spec h).2

theorem q5_exact (h : ∃ d, 32 ≤ period d 1) : period (q5 h) 1 = 32 :=
  threshold_exact (k:=5) (q5_spec h).1 (q5_spec h).2

namespace Tight
variable (paid : ∀ {m : Nat}, Two.Funded m → WitnessBound ZFCsuperTwo m symbolLimit)
include paid

theorem fast13 (h : ∃ d, 2^17 ≤ period d 13) :
    maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon 120) < q13_17 h := by
  obtain ⟨c,low,_,r,w⟩ := lowWitness paid h
  have hpos : 0 < q13_17 h := by omega
  exact WitnessBound.leastWitnesses_lt
    (WitnessBound.mono (rowWitness paid h) le_rfl epsilon_le_limit) hpos

theorem longProof5 (h : ∃ d, 32 ≤ period d 1)
    {p : Matrix} (bp : Bounded p) (d : Request ZFCsuperTwo p)
    (spec : ∀ n, witnessed p n → 32 ≤ period n 1) : symbolLimit < proofSize d := by
  by_contra short
  let k := q13_exists_of_q5 h
  obtain ⟨n,lt,v⟩ := rowWitness paid k bp d (Nat.le_of_not_lt short)
  exact Nat.not_le_of_gt ((q5_spec h).2 _ (lt.trans (q13_lt_q5 k h))) (spec n v)

theorem chain (h : ∃ d, 32 ≤ period d 1) :
    ∃ k : ∃ d, 2^17 ≤ period d 13,
      period (q13_17 k) 13 = 2^17 ∧ period (q5 h) 1 = 32 ∧
      maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon 120) < q13_17 k ∧
      q13_17 k < q5 h :=
  let k := q13_exists_of_q5 h
  ⟨k,q13_exact k,q5_exact h,fast13 paid k,q13_lt_q5 k h⟩

end Tight
#print axioms q13_exact
#print axioms q5_exact
#print axioms Tight.chain
#print axioms Tight.longProof5
end Q5Bounds.Q5
