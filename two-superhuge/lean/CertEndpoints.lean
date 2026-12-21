import Two.SmallLiteral

/-! # All three row crossings in a single ordinary finite table -/
set_option autoImplicit false
namespace Q5Bounds.Q5
open FiniteTable Lower Two.Small

def FirstAt (a p d : Nat) := period d a = p ∧ ∀ r < d, period r a < p

theorem nonzero_iff_cross (a k d : Nat) :
    (tables d).mul a (2^k) ≠ 0 ↔ 2^(k+1) ≤ period d a := by
  obtain ⟨m,_,eq⟩ := period_is_power_two tables d a _ (period_spec d a)
  constructor
  · intro w
    have high : k < m := lt_of_not_ge (fun t => w
      (((tables d).firstZero_iff_mod (period_spec d a) _).mpr
        (Nat.mod_eq_zero_of_dvd (eq.symm ▸ Nat.pow_dvd_pow 2 t))))
    rw [eq]
    exact Nat.pow_le_pow_right (by decide) high
  · intro h z
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)).not_ge
      (h.trans ((tables d).firstZero_le_of_zero (period_spec d a) (Nat.one_le_pow _ _ (by decide)) z))

theorem cross_action {a k m : Nat} (h : act tables m a k < m) :
    FirstAt a (2^(k+1)) (act tables m a k + 1) := by
  obtain ⟨top,prev⟩ := threshold tables m h
  have b := (nonzero_iff_cross a k _).mp top
  have low (r : Nat) (l : r < act tables m a k + 1) : period r a < 2^(k+1) :=
    lt_of_not_ge fun t => (nonzero_iff_cross a k _).mpr t (prev _ l)
  exact ⟨threshold_exact b low,low⟩

theorem FirstAt.unique {a p s t : Nat} (x : FirstAt a p s) (y : FirstAt a p t) : s = t :=
  Nat.le_antisymm (le_of_not_gt fun w => (x.2 _ w).ne y.1)
    (le_of_not_gt fun w => (y.2 _ w).ne x.1)

theorem first_actions (h : ∃ d, 32 ≤ period d 1) :
    let F := act tables (q5 h)
    let v := q13_exists_of_q5 h
    let w := word_of_13 v
    wordIndex w = bound tables (q5 h) + 1 ∧
    q13_17 v = F 13 16 + 1 ∧
    FirstAt 11 32 (F 11 4 + 1) ∧ q5 h = F 1 4 + 1 ∧
    wordIndex w < q13_17 v ∧ q13_17 v < F 11 4 + 1 ∧ F 11 4 + 1 < q5 h := by
  let v := q13_exists_of_q5 h
  let w := word_of_13 v
  obtain ⟨_,eq,b,c,d,e⟩ := compare13 h v
  have top : FirstAt 1 32 (q5 h) := ⟨q5_exact h,(q5_spec h).2⟩
  have z := top.unique (cross_action e)
  exact ⟨wordIndex_eq w (b.trans (c.trans (d.trans e))),eq.symm,
    cross_action (d.trans e),z,wordIndex_lt_13 w v,eq ▸ Nat.succ_lt_succ c,Nat.lt_of_lt_of_eq (Nat.succ_lt_succ d) z.symm⟩

#print axioms first_actions
end Q5Bounds.Q5