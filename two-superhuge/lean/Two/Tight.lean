import Two.Bound
import Two.SmallFunding

/-!
The last numerical deductions use only the uniform supply of finite grids.
They are instantiated with the Hilbert reflection derivation in SmallResult.
-/
set_option autoImplicit false
namespace Q5Bounds.Q5.Tight
open FiniteTable Lower Two.Small
open LaverWA0 WholenessProof RawEndpoint

variable (paid : ∀ {m : Nat}, Two.Funded m → WitnessBound ZFCsuperTwo m symbolLimit)

include paid

theorem lowWitness (h : ∃ d, 2^17 ≤ period d 13) :
    ∃ c, WitnessBound ZFCsuperTwo c symbolLimit ∧
      maxLeastWitness ZFCsuperTwo symbolLimit < c ∧
      c < bound tables (q13_17 h) ∧ bound tables (q13_17 h) + 1 < q13_17 h := by
  obtain ⟨c,r,t,s⟩ := row13_funding h
  exact ⟨c,paid s,WitnessBound.leastWitnesses_lt (paid s) (Two.Funded.pos s),r,t⟩

theorem rowWitness (h : ∃ d, 2^17 ≤ period d 13) :
    WitnessBound ZFCsuperTwo (q13_17 h) symbolLimit := by
  obtain ⟨c,w,_,r,t⟩ := lowWitness paid h
  exact w.mono (r.le.trans ((Nat.le_succ _).trans t.le)) le_rfl

theorem highWitness (h : ∃ d, 32 ≤ period d 1) :
    let m := q5 h
    let F := act tables m
    ∃ c, WitnessBound ZFCsuperTwo c symbolLimit ∧
      maxLeastWitness ZFCsuperTwo symbolLimit < c ∧
      c < bound tables m ∧ bound tables m < F 13 16 ∧
      F 13 16 < F 11 4 ∧ F 11 4 < F 1 4 ∧ F 1 4 < m := by
  obtain ⟨c,a,b,k,l,r,s⟩ := first_row_funding h
  exact ⟨c,paid s,WitnessBound.leastWitnesses_lt (paid s) (Two.Funded.pos s),a,b,k,l,r⟩

theorem strict13 (h : ∃ d, 2^17 ≤ period d 13) :
    Two.tower 10 1 < symbolLimit ∧ maxLeastWitness ZFCsuperTwo symbolLimit < q13_17 h := by
  obtain ⟨c,_,a,b,k⟩ := lowWitness paid h
  exact ⟨Two.aboveTower, (a.trans b).trans_le ((Nat.le_succ _).trans k.le)⟩

/-- Any bounded specification whose standard witnesses yield orders with
a long thirteenth-row period faces the same proof-length obstruction. -/
theorem longProof13 (h : ∃ d, 2^17 ≤ period d 13)
    {p : Matrix} (bp : Bounded p) (d : Request ZFCsuperTwo p)
    (spec : ∀ n, witnessed p n → 2^17 ≤ period n 13) : symbolLimit < proofSize d := by
  by_contra bad
  obtain ⟨n,lt,t⟩ := rowWitness paid h bp d (Nat.le_of_not_lt bad)
  exact Nat.not_le_of_gt ((q13_17_spec h).2 n lt) (spec n t)

#print axioms lowWitness
#print axioms highWitness
#print axioms longProof13
end Q5Bounds.Q5.Tight
