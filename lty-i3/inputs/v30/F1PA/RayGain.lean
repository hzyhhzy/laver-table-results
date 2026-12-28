import F1PA.RayValues
/-! One change of tables loses at most one unit of clearance. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}

variable (H : sat (Internal.empty (M:=M)) Tot)

variable {x y d : M}

theorem value_order (i : M) (l : le x y) : le (value H i x) (value H i y) := by
  let z := S (add (value H i x) (value H i y))
  have p : lt (value H i x) z := lt_succ.mpr (le_add_right ..)
  have q : lt (value H i y) z := lt_succ.mpr (le_add_left ..)
  have f := monotone (vk z i) l (le_trans (value_above H i y) (le_of_lt q))
  rwa [stabilized (value_spec H i x) p,stabilized (value_spec H i y) q] at f

theorem value_crit (i : M) : value H i (critical H i) = critical H (S i) := by
  let z := S (add (value H i (critical H i)) (critical H (S i)))
  have p : lt (value H i (critical H i)) z := lt_succ.mpr (le_add_right ..)
  have q : lt (critical H (S i)) z := lt_succ.mpr (le_add_left ..)
  exact (stabilized (value_spec H i _) p).symm.trans (acts_K H (le_refl _) (le_of_lt q))

theorem value_gain (i : M) (p : lt (add x d) y) :
    lt (add (value H i x) d) (value H i y) := by
  let z := S (value H i y)
  have q : lt (value H i y) z := lt_succ_self _
  have l := le_trans (value_above H i y) (le_of_lt q)
  have s := stabilized (value_spec H i y) q
  have m := strict (vk z i) p l (by rw [s]; exact q)
  rw [s] at m
  have u := distance (vk z i) (le_trans (le_of_lt p) l) (lt_trans m q)
  have v := lt_of_le_of_lt (value_order H i (le_trans (le_add_right x d) (le_of_lt p))) q
  rw [stabilized (value_spec H i x) v] at u
  exact lt_of_le_of_lt u m

theorem next_value (i : M) (p : lt (num 0) b) :
    value H i b = S (next H i b) := by
  obtain ⟨w,e⟩ := pos_is_succ (lt_of_lt_of_le p (value_above H i b))
  have k : next H i b = w := dec_iff.mpr (.inl e)
  rwa [k]

theorem change (p : le (critical H i) x) (q : lt (add x (S d)) b) :
    le (critical H (S i)) (value H i x) ∧ lt (add (value H i x) d) (next H i b) := by
  have e := lt_of_le_of_lt (zero_le _) q
  have m := value_gain H i q
  rw [next_value H i e,add_succ] at m
  rw [← value_crit H]
  exact ⟨value_order H i p,lt_of_lt_of_le (lt_succ_self _) (lt_succ.mp m)⟩
end
end F1PA.Machine.Ray
