import AstraDoubling
import ThirdPeriods

/-!
AstraDoubling's inverse periods and the repository's first attainments.
Here the two tables are built independently. Uniqueness of a finite
Laver operation identifies even their entries, at every order.
-/
set_option autoImplicit false
namespace Q5Bounds.Boundary
open ThirdBarrier

/-- AstraDoubling's operation, presented on the carrier used for our ordinary tables. -/
def astraTable (s : Nat) : FiniteTable (2^s) where
  positive := Nat.two_pow_pos s
  op x y := ⟨Laver.table s x.val y.val, Laver.table_lt ..⟩
  left_distrib x y z := Fin.ext (Laver.ld s x.val y.val z.val)
  right_one x := by
    apply Fin.ext
    change Laver.table s x.val (1 % 2^s) = (x.val + 1) % 2^s
    rw [Laver.table_mod_right, Laver.table_one]

theorem astra_entries (s x y : Nat) : (tables s).mul x y = Laver.table s x y := by
  rw [(tables s).mul_unique (astraTable s)]
  change Laver.table s (x % 2^s) (y % 2^s) = _
  rw [Laver.table_mod_left, Laver.table_mod_right]

theorem astra_period (s x : Nat) : period s x = Laver.rowPeriod s x := by
  have f := Laver.period_spec s x
  have t : (tables s).FirstZero x (Laver.rowPeriod s x) := by
    unfold FiniteTable.FirstZero
    simp only [astra_entries]
    exact ⟨f.pos, f.at_p, f.before⟩
  have u := period_spec s x
  exact Nat.le_antisymm ((tables s).firstZero_le_of_zero u t.1 t.2.1)
    ((tables s).firstZero_le_of_zero t u.1 u.2.1)

/-- Only the positive indices are shared. The one-element table is
allowed here, while IsQ minimizes over positive orders. -/
theorem astra_iff {k s : Nat} (pos : 0 < k) :
    Laver.IsQ k s ↔ FirstAt 1 (2^k) s := by
  have zero : period 0 1 < 2^k := by
    have h : period 0 1 = 1 := by rw [astra_period]; decide
    rw [h]
    exact Nat.one_lt_two_pow pos.ne'
  unfold Laver.IsQ Laver.period
  simp only [← astra_period]
  constructor
  · rintro ⟨_, hit, prev⟩
    have p (i : Nat) (hi : i < s) : period i 1 < 2^k := by
      cases i with
      | zero => exact zero
      | succ i => exact prev _ (Nat.succ_pos i) hi
    exact ⟨threshold_exact hit p, p⟩
  · rintro ⟨hit, prev⟩
    have spos : 0 < s := Nat.pos_of_ne_zero fun e => by
      subst s
      exact zero.ne hit
    exact ⟨spos, hit.ge, fun i _ hi => prev i hi⟩

/-- All three formulas include minimality and equality at the target. -/
theorem first_six_seven_eight {s : Nat} (q : FirstAt 1 (2^5) s) :
    FirstAt 1 (2^6) (2*s-1) ∧
    FirstAt 1 (2^7) (4*s-3) ∧
    FirstAt 1 (2^8) (8*s-7) := by
  obtain ⟨x,y,z⟩ := Laver.inverse_doublings ((astra_iff (by decide)).mpr q)
  exact ⟨(astra_iff (by decide)).mp x, (astra_iff (by decide)).mp y,
    (astra_iff (by decide)).mp z⟩

/-- A crossing at order d supplies every smaller threshold, including
order zero for the target 1. -/
theorem lower_first {d k i : Nat} (q : FirstAt 1 (2^k) d) (hi : i ≤ k) :
    ∃ e, FirstAt 1 (2^i) e := by
  classical
  have h : ∃ e, 2^i ≤ period e 1 :=
    ⟨d, (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans q.1.ge⟩
  have p (x : Nat) (lt : x < Nat.find h) : period x 1 < 2^i :=
    Nat.lt_of_not_ge (Nat.find_min h lt)
  exact ⟨_, threshold_exact (Nat.find_spec h) p, p⟩

theorem five_iff_eight :
    (∃ s, FirstAt 1 (2^5) s) ↔ ∃ t, FirstAt 1 (2^8) t := by
  constructor
  · rintro ⟨_, s⟩
    exact ⟨_, (first_six_seven_eight s).2.2⟩
  · rintro ⟨_, t⟩
    exact lower_first t (by decide)

#print axioms astra_entries
#print axioms astra_period
#print axioms astra_iff
#print axioms first_six_seven_eight
#print axioms five_iff_eight
end Q5Bounds.Boundary
