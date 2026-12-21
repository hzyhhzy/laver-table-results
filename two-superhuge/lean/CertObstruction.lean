import CertCosts

/-!
# A statement cost and a proof cost

The object-language statement is the translation of a single existential
quantifier over a concrete bounded arithmetic matrix. The proof-length
comparison uses the precise ZFCsuperTwo request and cost from the main theorem.
-/
set_option autoImplicit false
namespace Q5Bounds.Cert
open LaverWA0.RawEndpoint Q5 Q5.Lower

theorem cost_room : 2^64 < Two.tower 10 1 := by
  have step (i : Nat) : Two.tower i 1 < Two.tower (i+1) 1 := by
    rw [Two.tower]
    exact Nat.lt_two_pow_self
  have inc : StrictMono (fun i => Two.tower i 1) := strictMono_nat_of_lt_succ step
  have cap : 64 < Two.tower 4 1 := by decide
  have grow (i : Nat) (h : 64 < Two.tower i 1) : 2^64 < Two.tower (i+1) 1 := by
    rw [Two.tower]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) h
  exact (grow 4 cap).trans (inc (by decide : 4+1 < 10))

structure Obstruction (p : Matrix) (goal : Nat → Prop) : Prop where
  bounded : Bounded p
  statementSize : cost p < 2^64
  fits : 2^64 < Two.tower 10 1
  budget : Two.tower 10 1 < Hierarchy.fastEpsilon 120
  meaning : (∃ w, witnessed p w) ↔ ∃ d, goal d
  trueSentence : ∃ w, witnessed p w
  proofLength : ∀ d : Request ZFCsuperTwo p, symbolLimit < proofSize d

theorem protect {p : Matrix} {goal : Nat → Prop} {c : Nat}
    (small : WitnessBound ZFCsuperTwo c symbolLimit)
    (spec : Specifies p goal) (bd : Bounded p) (size : cost p < 2^64)
    (occurs : ∃ d, goal d) (minimum : ∀ d, goal d → c ≤ d) : Obstruction p goal := by
  refine ⟨bd,size,cost_room,tower_lt_fast,spec.iff,spec.iff.mpr occurs,?_⟩
  intro d
  by_contra fail
  obtain ⟨w,low,yes⟩ := small bd d (Nat.le_of_not_lt fail)
  obtain ⟨m,b,hit⟩ := spec.sound w yes
  exact low.not_ge ((minimum m hit).trans b)

theorem Obstruction.fast {p : Matrix} {goal : Nat → Prop}
    (o : Obstruction p goal) (d : Request ZFCsuperTwo p) :
    cost p < Two.tower 10 1 ∧ Two.tower 10 1 < Hierarchy.fastEpsilon 120 ∧
      Hierarchy.fastEpsilon 120 < proofSize d :=
  ⟨o.statementSize.trans o.fits,o.budget,epsilon_le_limit.trans_lt (o.proofLength d)⟩

theorem protectFirst (h : ∃ d, 32 ≤ period d 1)
    (w : WitnessBound ZFCsuperTwo (q5 h) symbolLimit) :
    Obstruction first (fun d => 32 ≤ period d 1) :=
  protect w first_spec (bounded _) first_cost h
    (fun d v => le_of_not_gt fun lt => v.not_gt ((q5_spec h).2 d lt))

theorem protectThirteen (h : ∃ d, 2^17 ≤ period d 13)
    (w : WitnessBound ZFCsuperTwo (q13_17 h) symbolLimit) :
    Obstruction thirteen (fun d => 2^17 ≤ period d 13) :=
  protect w thirteen_spec (bounded _) thirteen_cost h
    (fun d v => le_of_not_gt fun lt => v.not_gt ((q13_17_spec h).2 d lt))

theorem protectWord (h : ∃ d, word d ≠ 0)
    (w : WitnessBound ZFCsuperTwo (wordIndex h) symbolLimit) :
    Obstruction closedWord (fun d => word d ≠ 0) :=
  protect w word_spec (bounded _) word_cost h
    (fun d v => le_of_not_gt fun lt => v ((wordIndex_spec h).2 d lt))

#print axioms protectFirst
#print axioms protectThirteen
#print axioms protectWord
end Q5Bounds.Cert