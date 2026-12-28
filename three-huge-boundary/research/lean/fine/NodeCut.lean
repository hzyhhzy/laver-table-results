import FiniteHead
import Q5Bounds.Tables.TermBounds

set_option autoImplicit false
namespace Q5Bounds.FiniteTable.Horizon

variable {F : BinaryFamily} {A B : Nat → Nat} {m a b x t e n : Nat}

theorem Vacant.dead (vac : Vacant A) (F : BinaryFamily) : ¬ Bounded F A := by
  rintro ⟨k,h⟩
  have hh := (dead_at F _ (k+1) k).mp (h (k+1))
  rw [← (F _).mul_mod_left, vac, (F _).zero_mul, Nat.mod_eq_of_lt
    (Nat.pow_lt_pow_succ (by decide : 1 < 2))] at hh
  exact (Nat.two_pow_pos _).ne' hh

theorem leftClosure (Aok : Stable F A) (Bok : Stable F B)
    (h : Vacant A ∨ Bounded F A) (g : Vacant B ∨ Bounded F B) :
    Vacant (Prod F A B) ∨ Bounded F (Prod F A B) := by
  classical
  rcases h with v|c
  · have eq (i) : Prod F A B i = B i % 2^i := by
      unfold Prod
      rw [← (F i).mul_mod_left,v,(F i).zero_mul]
    rcases g with z|⟨d,bh⟩
    · exact .inl fun i => by rw [eq,z,Nat.zero_mod]
    · right
      refine ⟨d,fun i => ?_⟩
      rw [eq,dead_at,(F i).mul_mod_left, ← dead_at]
      exact bh i
  · by_cases hole : Vacant (Prod F A B)
    · exact .inl hole
    obtain ⟨e,he⟩ := capacity Aok c
    exact .inr ⟨_,he B Bok hole⟩

def rows (F : BinaryFamily) (z : LDTerm) (m : Nat) := z.tableEval (F m)

theorem rowsStable (F : BinaryFamily) (z : LDTerm) : Stable F (rows F z) := by
  intro m n h
  unfold rows
  rw [LDTerm.tableEval_project F h z, Nat.mod_eq_of_lt (z.tableEval_lt (F m))]

theorem all_terms (h : Bounded F (fun _ => 1)) (z : LDTerm) :
    Vacant (rows F z) ∨ Bounded F (rows F z) := by
  induction z with
  | gen =>
    obtain ⟨d,hd⟩ := h
    right
    refine ⟨d,fun i => ?_⟩
    change act F i (1 % 2^i) d = _
    rw [dead_at, (F i).mul_mod_left, ← dead_at]
    exact hd i
  | app a b ha hb => exact leftClosure (rowsStable F a) (rowsStable F b) ha hb

/-- A terminal input realizes the optimal capacity for this node, at all heights.
    Wording avoids any choice of a noncanonical number representative. -/
theorem sharp (F : BinaryFamily) (m a t : Nat)
    (stop : act F m a (t+1) = m) (live : act F m a t < m) :
    let b := (F m).mul a (2^t)
    b ≠ 0 ∧
    act F m b (act F m a t) = m ∧
    (∀ x < act F m a t, act F m b x = x) ∧
    ∀ c, (F m).mul a c ≠ 0 → act F m ((F m).mul a c) (act F m a t) = m := by
  have nz : (F m).mul a (2^t) ≠ 0 := fun h => live.ne ((dead_at ..).mpr h)
  exact ⟨nz,bounded_descendant F a _ m _ stop nz,
    fun x h => fixes_below_signature F m _ x h,
    fun _ => bounded_descendant F a _ m _ stop⟩

/-- A possible failure of q(6) makes the limit algebra, away from zero,
    finitely branching. In particular, unboundedness of *one* nonzero
    word suffices to rule out a permanent period-32 plateau. -/
theorem reverseWord (F : BinaryFamily) (z : LDTerm)
    (nonzero : ¬ Vacant (rows F z))
    (unbounded : ∀ k, ∃ n, act F n (rows F z n) k < n) :
    ∀ k, ∃ n, act F n 1 k < n := by
  intro k
  apply Classical.byContradiction
  intro bad
  have cap : Bounded F (fun _ => 1) := by
    refine ⟨k,fun n => ?_⟩
    exact Nat.le_antisymm (act_le _ _ _ _) (Nat.le_of_not_lt fun l => bad ⟨_,l⟩)
  obtain ⟨e,he⟩ := (all_terms cap z).resolve_left nonzero
  obtain ⟨n,hn⟩ := unbounded e
  exact hn.ne (he n)

#print axioms all_terms
#print axioms sharp
#print axioms reverseWord
end Q5Bounds.FiniteTable.Horizon
