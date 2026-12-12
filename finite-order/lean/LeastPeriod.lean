import Unprovable
/-! The canonical least positive period, defined for each order independently
    of unboundedness. -/
set_option autoImplicit false
namespace ZOmega.LT
open LaverConstruction

noncomputable def p (m : Nat) : Nat :=
  Classical.choose ((family m).exists_firstZero 1)

theorem firstZero (m : Nat) : (family m).FirstZero 1 (p m) :=
  Classical.choose_spec ((family m).exists_firstZero 1)

theorem least (m : Nat) (T : LaverLowerBounds.FiniteTable (2^m)) :
    0 < p m ∧ (∀ b, T.mul 1 (p m+b) = T.mul 1 b) ∧
    ∀ a, 0 < a → (∀ b, T.mul 1 (a+b) = T.mul 1 b) → p m ≤ a := by
  have h : T.FirstZero 1 (p m) := by
    have e : T.mul = (family m).mul := funext fun _ => funext fun _ => T.mul_unique (family m) _ _
    unfold LaverLowerBounds.FiniteTable.FirstZero
    rw [e]
    exact firstZero m
  exact ⟨h.1,T.firstZero_is_period h⟩

theorem reading : FiniteTypes.truth (compile unbounded) empty ↔
    ∀ x : Nat, ∃ m : Nat, x < p m := by
  rw [standard_meaning]
  constructor
  · intro h x
    obtain ⟨m,T,z⟩ := h x
    exact ⟨m,z _ (least m T).1 (least m T).2.1⟩
  intro h x
  obtain ⟨m,u⟩ := h x
  exact ⟨m,family m,fun a z r => Nat.lt_of_lt_of_le u ((least m (family m)).2.2 a z r)⟩

#print axioms least
#print axioms reading
end ZOmega.LT
