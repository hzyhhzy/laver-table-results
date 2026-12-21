import Q5Bounds
import Two.SmallLiteral

/-! A lower endpoint for the 2-huge witness theorem. -/
set_option autoImplicit false
namespace Q5Bounds
open Q5 Q5.Lower Q5.Lower.Two.Small
open LaverWA0 WholenessProof RawEndpoint

/-- A nonzero value of the explicitly parenthesized word
    ((((13 * 14) * 12) * 7) * 64) in A_d suffices on its own.
    No first-row hypothesis is used here. -/
theorem entry_twohuge {d : Nat} (h : word d ≠ 0) :
    ∃ c, WitnessBound ZFCsuperTwo c symbolLimit ∧
      maxLeastWitness ZFCsuperTwo symbolLimit < c ∧ c + 1 < d := by
  obtain ⟨c,lt,f⟩ := word_funding h
  have a : WitnessBound ZFCsuperTwo c symbolLimit := witness_limit_of_funded f
  exact ⟨c,a,WitnessBound.leastWitnesses_lt a (Two.Funded.pos f),lt⟩

/-- A numerical certificate may encode more than the order, provided that
    the witnessing order does not exceed the code. The argument needs only
    one nonzero occurrence of the word, not a first-row hypothesis. -/
theorem word_request_length (e : ∃ d, word d ≠ 0)
    {p : Matrix} (bp : Bounded p) (d : Request ZFCsuperTwo p)
    (spec : ∀ n, witnessed p n → ∃ k ≤ n, word k ≠ 0) : symbolLimit < proofSize d := by
  obtain ⟨c,w,_,s⟩ := entry_twohuge (wordIndex_spec e).1
  by_contra short
  obtain ⟨n,lt,truth⟩ := w bp d (Nat.le_of_not_lt short)
  obtain ⟨k,t,b⟩ := spec n truth
  exact b ((wordIndex_spec e).2 k (by omega))

/-- The short proof bound is achieved strictly before both row thresholds. -/
theorem full_threshold_chain (h : ∃ d, 32 ≤ period d 1) :
    let k := q13_exists_of_q5 h
    let w := word_of_13 k
    Two.tower 10 1 < Hierarchy.fastEpsilon 120 ∧
    maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon 120) < wordIndex w ∧
    wordIndex w < q13_17 k ∧ q13_17 k < q5 h := by
  let k := q13_exists_of_q5 h
  let w := word_of_13 k
  obtain ⟨c,t,f⟩ := word_funding (wordIndex_spec w).1
  have a : WitnessBound ZFCsuperTwo c (Hierarchy.fastEpsilon 120) :=
    WitnessBound.mono (witness_limit_of_funded f) le_rfl epsilon_le_limit
  have b := WitnessBound.leastWitnesses_lt a (Two.Funded.pos f)
  exact ⟨tower_lt_fast, b.trans ((Nat.le_succ _).trans_lt t),
    wordIndex_lt_13 w k,q13_lt_q5 k h⟩

theorem q13_17_twohuge (h : ∃ d, 2^17 ≤ period d 13) :
    Two.tower 10 1 < symbolLimit ∧ maxLeastWitness ZFCsuperTwo symbolLimit < q13_17 h :=
  Q5.Tight.strict13 witness_limit_of_funded h

theorem q13_17_twohuge_strict (h : ∃ d, 2^17 ≤ period d 13) :
    ∃ c, WitnessBound ZFCsuperTwo c symbolLimit ∧
      maxLeastWitness ZFCsuperTwo symbolLimit < c ∧
      c < bound tables (q13_17 h) ∧ bound tables (q13_17 h) + 1 < q13_17 h :=
  Q5.Tight.lowWitness witness_limit_of_funded h

theorem q5_twohuge_chain (h : ∃ d, 32 ≤ period d 1) :
    let m := q5 h
    let F := FiniteTable.act tables m
    ∃ c, WitnessBound ZFCsuperTwo c symbolLimit ∧
      maxLeastWitness ZFCsuperTwo symbolLimit < c ∧
      c < bound tables m ∧ bound tables m < F 13 16 ∧
      F 13 16 < F 11 4 ∧ F 11 4 < F 1 4 ∧ F 1 4 < m :=
  Q5.Tight.highWitness witness_limit_of_funded h

theorem q13_17_request_length (h : ∃ d, 2^17 ≤ period d 13)
    {p : Matrix} (bp : Bounded p) (d : Request ZFCsuperTwo p)
    (spec : ∀ n, witnessed p n → 2^17 ≤ period n 13) : symbolLimit < proofSize d :=
  Q5.Tight.longProof13 witness_limit_of_funded h bp d spec

theorem q13_17_short_witness (h : ∃ d, 2^17 ≤ period d 13) :
    WitnessBound ZFCsuperTwo (q13_17 h) symbolLimit :=
  Tight.rowWitness witness_limit_of_funded h

theorem q13_17_bound (h : ∃ d, 2^17 ≤ period d 13) :
    maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon 120) < q13_17 h :=
  Tight.fast13 witness_limit_of_funded h

theorem q5_and_q13_bounds (h : ∃ d, 32 ≤ period d 1) :
    ∃ k : ∃ d, 2^17 ≤ period d 13,
      period (q13_17 k) 13 = 2^17 ∧ period (q5 h) 1 = 32 ∧
      maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon 120) < q13_17 k ∧
      q13_17 k < q5 h :=
  Tight.chain witness_limit_of_funded h

theorem q5_request_length (h : ∃ d, 32 ≤ period d 1)
    {p : Matrix} (bp : Bounded p) (d : Request ZFCsuperTwo p)
    (spec : ∀ n, witnessed p n → 32 ≤ period n 1) : symbolLimit < proofSize d :=
  Tight.longProof5 witness_limit_of_funded h bp d spec

#print axioms entry_twohuge
#print axioms full_threshold_chain
#print axioms word_request_length
#print axioms q13_17_short_witness
#print axioms q13_17_bound
#print axioms q5_and_q13_bounds
#print axioms q5_request_length
#print axioms q13_17_twohuge
#print axioms q13_17_twohuge_strict
#print axioms q5_twohuge_chain
#print axioms q13_17_request_length
end Q5Bounds
