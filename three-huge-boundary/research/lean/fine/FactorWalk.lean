import BlockClass
import Mathlib.Order.Basic
import Mathlib.Tactic.ByContra
set_option autoImplicit false
set_option maxHeartbeats 2800000

namespace Q5Bounds.FiniteTable.JWindow

/-- Arbitrarily many compositional factors, each a product with a short left row.
    The right argument is unrestricted. -/
inductive Walk (F : BinaryFamily) (m : Nat) : Nat → Prop
  | nil : Walk F m 0
  | step {i b c : Nat} : 1 ≤ i → i ≤ 32 → Walk F m c →
      Walk F m ((F m).comp ((F m).mul i b) c)

variable {F : BinaryFamily} {m c d : Nat}
local notation "f" => act F m
local notation "s" => signature m
set_option quotPrecheck false
local infixl:65 " ⊚ " => (F m).comp
local infixl:70 " ⋆ " => (F m).mul

theorem firstMover (chain : Walk F m c) (live : s c < m) :
    ∃ i b, 1 ≤ i ∧ i ≤ 32 ∧ s (i ⋆ b) = s c ∧ ∀ t, f (i ⋆ b) t ≤ f c t := by
  induction chain with
  | nil => exact False.elim (live.ne (signature_zero m))
  | @step i b c l h _ ih =>
    let a := i ⋆ b
    have comp (t : Nat) : f (a ⊚ c) t = f a (f c t) := act_composition F m a c t
    have cut : s (a ⊚ c) = min (s a) (s c) := by
      have mv (t : Nat) (lt : t < m) : f (a ⊚ c) t > t ↔ min (s a) (s c) ≤ t := by
        rw [comp]
        constructor
        · intro z
          by_contra! e
          rw [fixes_below_signature F m c _ (lt_of_lt_of_le e (min_le_right ..)),
              fixes_below_signature F m a _ (lt_of_lt_of_le e (min_le_left ..))] at z
          exact lt_irrefl _ z
        intro z
        rcases le_total (s a) (s c) with g|g
        · rw [min_eq_left g] at z
          exact (act_gt_input F m a _ z lt).trans_le (act_mono F m a (le_act F m c t lt.le))
        rw [min_eq_right g] at z
        exact (act_gt_input F m c _ z lt).trans_le (le_act F m a _ (act_le ..))
      have e := (mv _ live).mp (signature_lt_act F m _ live)
      refine le_antisymm ?_ e
      by_contra! r
      have z := (mv _ (r.trans live)).mpr le_rfl
      rw [fixes_below_signature F m _ _ r] at z
      exact lt_irrefl _ z
    rcases le_total (s a) (s c) with g|g
    · rw [min_eq_left g] at cut
      refine ⟨i,b,l,h,cut.symm,fun t => ?_⟩
      rw [comp]
      by_cases y : t ≤ m
      · exact act_mono F m a (le_act F m c t y)
      apply (act_le ..).trans
      have z := (le_act F m c m le_rfl).trans (act_mono F m c ((lt_of_not_ge y).le))
      exact (le_act F m a m le_rfl).trans (act_mono F m a z)
    rw [min_eq_right g] at cut
    obtain ⟨i',b',lo,hi,e,ub⟩ := ih (cut ▸ live)
    refine ⟨i',b',lo,hi,e.trans cut.symm,fun t => ?_⟩
    rw [comp]
    exact (ub t).trans (le_act F m a _ (act_le ..))

#print axioms firstMover
end Q5Bounds.FiniteTable.JWindow
