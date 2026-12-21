import Two.Endpoint
import Two.SmallEnd

/-! Supply one fixed finite order to the proof-theoretic result, uniformly
in all the proof parameters. -/
set_option autoImplicit false
namespace Q5Bounds.Q5
open FiniteTable Lower Two.Small

theorem row13_funding (h : ∃ d, 2^17 ≤ period d 13) :
    ∃ c, c < bound tables (q13_17 h) ∧ bound tables (q13_17 h) + 1 < q13_17 h ∧
      Two.Funded c := strictly_below_13 h

theorem first_row_funding (h : ∃ d, 32 ≤ period d 1) :
    let m := q5 h
    let F := act tables m
    ∃ c, c < bound tables m ∧ bound tables m < F 13 16 ∧
      F 13 16 < F 11 4 ∧ F 11 4 < F 1 4 ∧ F 1 4 < m ∧ Two.Funded c := by
  have Q := first_row_at_q5 h
  obtain ⟨r,_,big,j,k⟩ := thirteenChain tables _ (A17.thirteen _) Q
  obtain ⟨c,a,b,_,w⟩ := thirteenWindow _ _ (A17.thirteen _) r
  exact ⟨c,a,b,big,j,k,w⟩

/-- The short first-row route through J₁₁(4) needs no evaluation in A₁₇. -/
theorem below_eleven_funding {m : Nat} (h9 : 9 ≤ m)
    (hlive : act tables m 11 4 < m) :
    ∃ c, c < bound tables m ∧ bound tables m < act tables m 11 4 ∧ Two.Funded c := by
  have s := belowTheta tables m h9 hlive
  have b := (lower tables m h9 (s.trans hlive)).trans s
  obtain ⟨c,a,w⟩ := belowBound (F:=tables) h9 (b.trans hlive)
  exact ⟨c,a,b,w⟩

#print axioms row13_funding
#print axioms first_row_funding
#print axioms below_eleven_funding
end Q5Bounds.Q5
