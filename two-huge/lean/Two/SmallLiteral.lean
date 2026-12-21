import Two.Consequences

/-!
## A single closed table entry below both row thresholds

The side condition on the table order used to construct the diagram is
eliminated by lifting an arbitrary nonzero entry to a larger table. Neither
the premise nor the definition of the new threshold mentions a diagram,
an infinite embedding or the table action on critical-point indices.
-/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.Q5
open FiniteTable Lower Two.Small

/-- The left-associated word 13, 14, 12, 7, 64 evaluated in the order-d table. -/
def word (d : Nat) : Nat :=
  let T := tables d
  T.mul (T.mul (T.mul (T.mul 13 14) 12) 7) 64

theorem word_projection (d m : Nat) (h : d ≤ m) :
    (tables d).mul ((tables m).mul (inner tables m) 7) 64 = word d := by
  have p := (tables m).projection (tables d) (Nat.pow_dvd_pow 2 h)
  have step (a b z : Nat) :
      (tables d).mul ((tables m).mul a b) z = (tables d).mul ((tables d).mul a b) z := by
    rw [← (tables d).mul_mod_left ((tables m).mul a b) z,p]
  unfold inner word
  rw [step,step,step]

theorem word_test (d m : Nat) (h : d ≤ m) :
    d ≤ bound tables m ↔ word d = 0 := by
  unfold bound
  rw [le_act_iff tables m _ _ d h,show 2^6 = (64 : Nat) by decide,word_projection d m h]

/-- A nonzero value anywhere is enough. Its predecessor already bounds a
single fixed funded order, regardless of the particular request. -/
theorem word_funding {d : Nat} (w : word d ≠ 0) :
    ∃ c, c + 1 < d ∧ Two.Funded c := by
  have h : bound tables (d+9) < d :=
    Nat.lt_of_not_le (fun k => w ((word_test d (d+9) (by omega)).mp k))
  obtain ⟨c,s,t⟩ := belowBound (F:=tables) (m:=d+9) (by omega) (h.trans_le (by omega))
  exact ⟨c, Nat.lt_of_le_of_lt s h, t⟩

/-- The order threshold for the closed word. -/
def wordIndex (h : ∃ d, word d ≠ 0) : Nat := by
  classical
  exact Nat.find h

theorem wordIndex_spec (h : ∃ d, word d ≠ 0) :
    word (wordIndex h) ≠ 0 ∧ ∀ k < wordIndex h, word k = 0 := by
  classical
  exact ⟨Nat.find_spec h,fun _ k => Classical.byContradiction (Nat.find_min h k)⟩

theorem word_of_13 (h : ∃ d, 2^17 ≤ period d 13) : ∃ d, word d ≠ 0 := by
  obtain ⟨_,_,lt,_⟩ := row13_funding h
  have s : bound tables (q13_17 h) < q13_17 h := by omega
  exact ⟨q13_17 h, fun a => s.not_ge ((word_test _ _ le_rfl).mpr a)⟩

theorem wordIndex_eq (e : ∃ d, word d ≠ 0) {m : Nat} (h : bound tables m < m) :
    wordIndex e = bound tables m + 1 := by
  have hit : word (bound tables m+1) ≠ 0 :=
    fun a => (Nat.not_succ_le_self _) ((word_test _ m h).mpr a)
  apply Nat.le_antisymm
  · exact le_of_not_gt (fun t => hit ((wordIndex_spec e).2 _ t))
  · by_contra t
    have a : wordIndex e ≤ bound tables m := by omega
    exact (wordIndex_spec e).1 ((word_test _ m (a.trans h.le)).mp a)

theorem wordIndex_lt_13 (e : ∃ d, word d ≠ 0) (h : ∃ d, 2^17 ≤ period d 13) :
    wordIndex e < q13_17 h := by
  obtain ⟨_,_,lt,_⟩ := row13_funding h
  rw [wordIndex_eq e (m:=q13_17 h) (by omega)]
  exact lt

theorem tower_lt_fast : Two.tower 10 1 < Hierarchy.fastEpsilon 120 := by
  have bigger (n : Nat) : Two.tower n 1 < Two.tower (n+1) 1 := by
    rw [Two.tower]
    exact Nat.lt_two_pow_self
  have h (n : Nat) (hn : 10 ≤ n) : Two.tower 11 1 ≤ Hierarchy.fastEpsilon n := by
    rw [← Hierarchy.level_eq]
    have mono : Monotone (fun i => Hierarchy.level i n) :=
      monotone_nat_of_le_succ (fun i => Two.level_le_next i n)
    exact (Two.tower_le_level hn).trans (mono (by omega : 1 ≤ n))
  exact (bigger 10).trans_le (h _ (by decide))

#print axioms word_funding
#print axioms wordIndex_lt_13
#print axioms tower_lt_fast
end Q5Bounds.Q5
end
