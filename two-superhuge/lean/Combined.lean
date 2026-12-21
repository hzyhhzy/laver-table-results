import SuperConclusion
import CombinedBase
import MeasurePresentation
import AxiomReading
import StandardMeasure
import StandardProjection
import CertMaxima
import CertResults
import CertEndpoints
import CertMembershipSemantics
import Two.SmallResult

/-!
The large-cardinal hypothesis enters only through the proof that the two
finite thresholds are defined. The strict numerical comparison is obtained
in Two.SmallResult without invoking that hypothesis.
-/
set_option autoImplicit false
universe u
namespace Q5Bounds
open Q5 Q5.Lower SameThreshold

/-- The lower bound under only a finite-table premise, with all indices
expressed as first occurrences. The extra row-11 threshold is included
to make the comparison with the action at the fourth coordinate explicit. -/
theorem ordered_crossings (h : ∃ d, 32 ≤ period d 1) :
    ∃ i m l n, (word i ≠ 0 ∧ ∀ d < i, word d = 0) ∧
    FirstAt 13 (2^17) m ∧ FirstAt 11 32 l ∧ FirstAt 1 32 n ∧
    WitnessBound ZFCsuperTwo (i - 1) (Hierarchy.fastEpsilon 120) ∧
    maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon 120) < i - 1 ∧
    i < m ∧ m < l ∧ l < n := by
  let k := q13_exists_of_q5 h
  let w := word_of_13 k
  let i := wordIndex w
  let l := FiniteTable.act tables (q5 h) 11 4 + 1
  obtain ⟨_,_,fl,_,lt,mt,nt⟩ := first_actions h
  obtain ⟨c,s,t,f⟩ := entry_twohuge (wordIndex_spec w).1
  have low : c ≤ i - 1 := Nat.le_pred_of_lt (Nat.lt_of_succ_lt f)
  have pos : 0 < i - 1 := (Nat.zero_le _).trans_lt (t.trans_le low)
  have b : WitnessBound ZFCsuperTwo (i - 1) (Hierarchy.fastEpsilon 120) :=
    s.mono low epsilon_le_limit
  exact ⟨i,q13_17 k,l,q5 h,wordIndex_spec w,⟨q13_exact k,(q13_17_spec k).2⟩,
    fl,⟨q5_exact h,(q5_spec h).2⟩,b,b.leastWitnesses_lt pos,lt,mt,nt⟩

/-- Both proof conventions give actual maxima. The calibration works
already at a single nonzero evaluation, before assuming a period bound. -/
theorem maxima_at_word {d : Nat} (hw : word d ≠ 0) :
    ∃ a b c,
      IsGreatest (insert 0 (leastWitnesses ZFCsuperTwo (Hierarchy.fastEpsilon 119))) a ∧
      IsGreatest (insert 0 (Shared.lineWitnesses ZFCsuperTwo (Hierarchy.fastEpsilon 119))) b ∧
      IsGreatest (insert 0 (leastWitnesses ZFCsuperTwo (Hierarchy.fastEpsilon 120))) c ∧
      a ≤ b ∧ b ≤ c ∧ c < d - 1 := by
  obtain ⟨m,w,lo,lt⟩ := entry_twohuge hw
  have pos : 0 < m := (Nat.zero_le _).trans_lt lo
  obtain ⟨a,b,ta,tb,tc,u,v,s⟩ := Shared.witness_maxima (w.mono le_rfl epsilon_le_limit) pos
  exact ⟨a,b,_,ta,tb,tc,u,v,s.trans_le (Nat.le_pred_of_lt (Nat.lt_of_succ_lt lt))⟩

/-- Both costs and all Hilbert derivations in this statement use the
literal pure membership language, with no function symbols. -/
theorem pure_ordered_crossings (h : ∃ d, 32 ≤ period d 1) :
    ∃ i m l n c a b,
      (word i ≠ 0 ∧ ∀ d < i, word d = 0) ∧
      FirstAt 13 (2^17) m ∧ FirstAt 11 32 l ∧ FirstAt 1 32 n ∧
      Membership.Covers (Membership.treeAt (Hierarchy.fastEpsilon 120)) c ∧
      Membership.Covers (Membership.linesAt (Hierarchy.fastEpsilon 119)) c ∧
      IsGreatest (insert 0 (Membership.minima (Membership.treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (Membership.minima (Membership.linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      max a b < c ∧ c < i - 1 ∧ i < m ∧ m < l ∧ l < n := by
  obtain ⟨i,m,l,n,w,r,s,t,_,_,chain⟩ := ordered_crossings h
  obtain ⟨c,a,b,ta,tb,ma,mb,ac,bc,ci⟩ := Membership.from_word w.1
  exact ⟨i,m,l,n,c,a,b,w,r,s,t,ta,tb,ma,mb,max_lt ac bc,by omega,chain⟩

#print axioms pure_ordered_crossings
#print axioms maxima_at_word
#print axioms ordered_crossings

theorem three_huge_super_two (h : ThreeHuge.H3.{u}) :
    ∃ m n : ℕ, (period m 13 = 2^17 ∧ ∀ d < m, period d 13 < 2^17) ∧
      ThreeHuge.FirstPeriod32 family n ∧
      WitnessBound ZFCsuperTwo m symbolLimit ∧
      Two.tower 10 1 < symbolLimit ∧
      maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon 120) < m ∧ m < n := by
  let g := existence h
  let k := q13_exists_of_q5 g
  exact ⟨q13_17 k,q5 g,⟨q13_exact k,(q13_17_spec k).2⟩,exact_first g,
    q13_17_short_witness k,Two.aboveTower,q13_17_bound k,q13_lt_q5 k g⟩

/-- All three least orders and the proof-theoretic bound, in one statement.
The first-row conclusion holds across all ordinary binary table families. -/
theorem three_huge_full_chain (h : ThreeHuge.H3.{u}) :
    ∃ i m n : ℕ, (word i ≠ 0 ∧ ∀ d < i, word d = 0) ∧
      (period m 13 = 2^17 ∧ ∀ d < m, period d 13 < 2^17) ∧
      (∀ F, ThreeHuge.FirstPeriod32 F n) ∧
      WitnessBound ZFCsuperTwo i symbolLimit ∧
      Two.tower 10 1 < Hierarchy.fastEpsilon 120 ∧
      maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon 120) < i ∧ i < m ∧ m < n := by
  let g := existence h
  let k := q13_exists_of_q5 g
  let w := word_of_13 k
  have nr := wordIndex_spec w
  obtain ⟨c,wit,_,lt⟩ := entry_twohuge nr.1
  refine ⟨wordIndex w,q13_17 k,q5 g,nr,⟨q13_exact k,(q13_17_spec k).2⟩,?_,
    wit.mono ((Nat.le_succ c).trans lt.le) le_rfl,full_threshold_chain g⟩
  intro F
  exact ThreeHuge.explicit_of_q5 F ((ThreeHuge.independent F _).mpr
    ((ThreeHuge.independent family _).mp (same g)))

/-- The large-cardinal hypothesis supplies the three existence assertions.
The statement-size and proof-size inequalities are simultaneous. -/
theorem three_huge_obstructions (h : ThreeHuge.H3.{u}) :
    Cert.Obstruction Cert.first (fun d => 32 ≤ period d 1) ∧
    Cert.Obstruction Cert.thirteen (fun d => 2^17 ≤ period d 13) ∧
    Cert.Obstruction Cert.closedWord (fun d => word d ≠ 0) := by
  let g := existence h
  let k := q13_exists_of_q5 g
  exact ⟨Cert.explicit_first g,Cert.explicit_thirteen k,Cert.explicit_word (word_of_13 k)⟩

/-- A 3-huge measure gives all three events. The obstruction uses only
their arithmetical truth. No assertion that the ambient universe has a
proper class of large cardinals is needed. -/
theorem three_huge_pure (h : ThreeHuge.H3.{u}) :
    ((Membership.statement Cert.first).TrueIn Membership.V.{u} ∧ Membership.Long Cert.first) ∧
    ((Membership.statement Cert.thirteen).TrueIn Membership.V.{u} ∧ Membership.Long Cert.thirteen) ∧
    ((Membership.statement Cert.closedWord).TrueIn Membership.V.{u} ∧ Membership.Long Cert.closedWord) := by
  have g := existence h
  have k := q13_exists_of_q5 g
  have w := word_of_13 k
  exact ⟨⟨Membership.first_in_sets.mpr g,Membership.first g⟩,
    ⟨Membership.thirteen_in_sets.mpr k,Membership.thirteen k⟩,
    ⟨Membership.word_in_sets.mpr w,Membership.closed_word w⟩⟩

/-- All thresholds, both witness bounds, both proof costs and the exact
meaning of the theory. The implication from H3 is confined to existence. -/
theorem super_two_and_three_huge (h : ThreeHuge.H3.{u}) :
    (Membership.Theory2.Models Membership.V.{u} ↔ Targets.ManyFirst.{u}) ∧
    ∃ r i m l n c, Begins r ∧ (word i ≠ 0 ∧ ∀ d < i, word d = 0) ∧
      FirstAt 13 (2^17) m ∧ FirstAt 11 32 l ∧ FirstAt 1 32 n ∧
      r < c ∧ Membership.Below r c ∧ Membership.ThreeBarriers r ∧
      c < i - 1 ∧ i < m ∧ m < l ∧ l < n := by
  exact ⟨Membership.theory_in_sets,Membership.super_two_lower_bound (existence h)⟩

#print axioms super_two_and_three_huge
#print axioms three_huge_pure
#print axioms three_huge_obstructions
#print axioms three_huge_full_chain
#print axioms three_huge_super_two
end Q5Bounds
