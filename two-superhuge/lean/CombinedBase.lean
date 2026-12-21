import ThreeHuge
import Two.Tight

/-!
The two projects present the same ordinary tables in different namespaces.
Transport preserves every entry by reduction. This module is optional and
keeps the lower theorem independent of the large-cardinal assumption.
-/
set_option autoImplicit false
universe u
namespace Q5Bounds.SameThreshold
open Q5 Q5.Lower Q5.Lower.Two.Small

def present {s : Nat} (T : FiniteTable s) : LaverLowerBounds.FiniteTable s :=
  ⟨T.positive, T.op, T.left_distrib, T.right_one⟩

noncomputable def family : LaverLowerBounds.FiniteTable.BinaryFamily :=
  fun n => present (tables n)

theorem preserve (n x y : Nat) : (family n).mul x y = (tables n).mul x y := rfl

theorem period_iff (n : Nat) :
    LaverLowerBounds.FiniteTable.PeriodAtLeast32 (family n) ↔ 32 ≤ period n 1 := by
  constructor
  · exact fun a => a _ (period_spec n 1)
  · intro big p hp
    exact big.trans ((tables n).firstZero_le_of_zero (period_spec n 1) hp.1 hp.2.1)

theorem existence (h : ThreeHuge.H3.{u}) : ∃ d, 32 ≤ period d 1 := by
  obtain ⟨n,a,_⟩ := ThreeHuge.exists_q5 h family
  exact ⟨n,(period_iff n).mp a⟩

theorem same (h : ∃ d, 32 ≤ period d 1) :
    LaverLowerBounds.FiniteTable.Q5At family (q5 h) := by
  refine ⟨(period_iff _).mpr (q5_spec h).1,?_⟩
  intro k low v
  exact Nat.not_le_of_gt ((q5_spec h).2 _ low) ((period_iff k).mp v)

theorem exact_first (h : ∃ d, 32 ≤ period d 1) :
    ThreeHuge.FirstPeriod32 family (q5 h) := ThreeHuge.explicit_of_q5 family (same h)

theorem exact_period (h : ∃ d, 32 ≤ period d 1) : period (q5 h) 1 = 32 := by
  have h₁ := (exact_first h).1 0
  have h₂ : (tables (q5 h)).mul 1 32 = 0 := by
    change (tables (q5 h)).mul 1 (32+0) = (tables (q5 h)).mul 1 0 at h₁
    exact h₁.trans ((tables (q5 h)).mul_zero 1)
  exact Nat.le_antisymm ((tables _).firstZero_le_of_zero (period_spec _ _) (by decide) h₂)
    (q5_spec h).1

#print axioms existence
#print axioms exact_period
end Q5Bounds.SameThreshold
