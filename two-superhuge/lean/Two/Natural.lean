import Two.SmallResult

/-! # An intrinsic bound on proof length

The same table row B = ((13 * 14) * 12) * 7 is read twice. The first
nonzero entry in column 4 sets the proof budget. A nonzero entry in
column 64 gives a strict upper bound on the least standard witnesses.
All occurrences of B are evaluated in the table in question.
-/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.Q5
open FiniteTable Lower Two.Small

def early (d : Nat) : Nat :=
  let T := tables d
  T.mul (T.mul (T.mul (T.mul 13 14) 12) 7) 4

/-- The zero tests use the same row, even under projection to a smaller table. -/
theorem early_test {d m : Nat} (h : d ≤ m) :
    d ≤ act tables m ((tables m).mul (inner tables m) 7) 2 ↔ early d = 0 := by
  have p := (tables m).projection (tables d) (Nat.pow_dvd_pow 2 h)
  have step (a b z : Nat) :
      (tables d).mul ((tables m).mul a b) z = (tables d).mul ((tables d).mul a b) z := by
    rw [← (tables d).mul_mod_left ((tables m).mul a b) z,p]
  rw [le_act_iff tables m _ _ d h]
  unfold inner early
  rw [step,step,step]

def Begins (r : Nat) : Prop := early r ≠ 0 ∧ ∀ d < r, early d = 0

theorem Begins.unique {r s : Nat} (a : Begins r) (b : Begins s) : r = s :=
  Nat.le_antisymm (le_of_not_gt fun t => b.1 (a.2 _ t))
    (le_of_not_gt fun t => a.1 (b.2 _ t))

theorem early_at {m : Nat} (h : act tables m ((tables m).mul (inner tables m) 7) 2 < m) :
    Begins (act tables m ((tables m).mul (inner tables m) 7) 2 + 1) := by
  refine ⟨fun bad => (Nat.not_succ_le_self _) ((early_test h).mpr bad),?_⟩
  intro k hk
  exact (early_test ((Nat.le_of_lt hk).trans h)).mp (Nat.le_of_lt_succ hk)

private theorem payment {c r : Nat} (h : Two.Pays c (2^budget r)) :
    WitnessBound ZFCsuperTwo c (2^budget r) := by
  have a : symbolLimit ≤ 2^budget r := (budget_fixed r).trans Nat.lt_two_pow_self.le
  intro p hp
  exact witness_budget h (allowance_le_limit.trans a) hp

theorem scales_of_word {d : Nat} (hw : word d ≠ 0) :
    ∃ r c, Begins r ∧ r < c ∧ c + 1 < d ∧ WitnessBound ZFCsuperTwo c (2^budget r) := by
  let m := d+9
  have md : d ≤ m := by unfold m;omega
  have hit : bound tables m < d :=
    Nat.lt_of_not_le (fun k => hw ((word_test d m md).mp k))
  obtain ⟨p,e⟩ := makeCoreAt tables m (by unfold m;omega) (hit.trans_le md)
  have step : p.ξ < roof p :=
    ((p.bounds.1.trans p.bounds.2.1).trans p.bounds.2.2).trans_le
      (le_act tables m p.R _ (p.lastν.trans p.live).le)
  have one : p.ξ+1 < roof p :=
    (Nat.succ_le_of_lt p.bounds.1).trans_lt
      ((p.bounds.2.1.trans p.bounds.2.2).trans_le
        (le_act tables m p.R _ (p.lastν.trans p.live).le))
  have pin : Begins (p.ξ+1) := by
    rw [e]
    exact early_at (e.symm.trans_lt (step.trans (p.roofLt.trans p.cm)))
  have haveIt : Two.Pays (roof p) (2^budget (p.ξ+1)) :=
    fun hn lo hi => p.projectAt (p.roofLt.trans p.cm).le le_rfl hn lo hi
  exact ⟨_,_,pin,one,Nat.succ_le_of_lt p.roofLt |>.trans_lt hit,payment haveIt⟩

#print axioms scales_of_word
end Q5Bounds.Q5
end