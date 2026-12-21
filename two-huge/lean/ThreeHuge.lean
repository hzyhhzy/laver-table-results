import ThreeHuge.Standard

/-!
# A 3-huge cardinal suffices for q(5) to exist

'ThreeHuge.H3' is defined entirely in terms of cardinals and a normal,
fine, complete ultrafilter on a powerset. 'FiniteTable.Q5At' is the
least-threshold predicate from the ordinary binary table development.
The same least index works for every presentation of the tables.
-/
universe u
namespace ThreeHuge
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem period_at {n : ℕ} (h : Period32 n) : PeriodAtLeast32 (tables n) := by
  intro p hp
  exact (tables n).firstZero_le_of_zero h hp.1 hp.2.1

/-- Equivalence of least exact period and least period threshold.
No large-cardinal condition is needed for the equivalence. -/
theorem q5_iff (n : ℕ) : Q5 n ↔ Q5At tables n := by
  constructor
  · rintro ⟨v,w⟩
    refine ⟨period_at v,?_⟩
    intro k hk high
    obtain ⟨s,sk,exact_period⟩ := exact32 ((periodAtLeast32_iff tables k).mp high)
    exact w s (sk.trans_lt hk) exact_period
  · rintro ⟨v,w⟩
    obtain ⟨s,sn,e⟩ := exact32 ((periodAtLeast32_iff tables n).mp v)
    have l : s = n := sn.eq_or_lt.resolve_right (fun lt => w s lt (period_at e))
    exact ⟨l ▸ e,fun k hk hp => w k hk (period_at hp)⟩

theorem independent (F : BinaryFamily) (n : ℕ) : Q5At F n ↔ Q5At tables n := by
  have e (m : ℕ) : PeriodAtLeast32 (F m) ↔ PeriodAtLeast32 (tables m) := by
    rw [periodAtLeast32_iff,periodAtLeast32_iff,(F m).mul_unique (tables m)]
  exact and_congr (e n)
    (forall_congr' (fun k => forall_congr' (fun _ => not_congr (e k))))

/-- Direct bridge to the lower-bound project's predicate. -/
theorem exists_q5 (h : H3.{u}) (F : BinaryFamily) : ∃ n, Q5At F n := by
  obtain ⟨n,e⟩ := q5_of_H3 h
  exact ⟨n,(independent F n).mpr ((q5_iff n).mp e)⟩

/-- The first occurrence, stated without using a name for the threshold.
The shift 32 works. No smaller positive shift works there, and every
earlier table has a smaller positive period. -/
def FirstPeriod32 (F : BinaryFamily) (n : ℕ) : Prop :=
  (∀ b, (F n).mul 1 (32+b) = (F n).mul 1 b) ∧
  (∀ p, 0 < p → (∀ b, (F n).mul 1 (p+b) = (F n).mul 1 b) → 32 ≤ p) ∧
  (∀ m < n, ∃ p, 0 < p ∧ p < 32 ∧ ∀ b, (F m).mul 1 (p+b) = (F m).mul 1 b)

theorem explicit_of_q5 {n : ℕ} (F : BinaryFamily) (v : Q5At F n) : FirstPeriod32 F n := by
  have hp := ((q5_iff n).mpr ((independent F n).mp v)).1
  have hh : (F n).FirstZero 1 32 := by
    change (tables n).FirstZero 1 32 at hp
    unfold FirstZero at hp ⊢
    simpa only [(F n).mul_unique (tables n)] using hp
  obtain ⟨per,least⟩ := (F n).firstZero_is_period hh
  refine ⟨per,least,?_⟩
  intro m hm
  obtain ⟨p,hp⟩ := (F m).exists_firstZero 1
  have lt : p < 32 := by
    apply lt_of_not_ge
    intro he
    apply v.2 m hm
    intro q hq
    exact he.trans ((F m).firstZero_le_of_zero hp hq.1 hq.2.1)
  exact ⟨p,hp.1,lt,((F m).firstZero_is_period hp).1⟩

/-- Main theorem. Existence and uniqueness are simultaneous across all
ordinary presentations, and the least period there is exactly 32. -/
theorem three_huge_q5 (h : H3.{u}) :
    ∃! n, ∀ F : BinaryFamily, Q5At F n ∧ FirstPeriod32 F n := by
  obtain ⟨n,hn⟩ := exists_q5 h tables
  refine ⟨n,fun F => ?_,?_⟩
  · have e := (independent F n).mpr hn
    exact ⟨e,explicit_of_q5 F e⟩
  · intro m hm
    have he := (hm tables).1
    exact le_antisymm (le_of_not_gt fun l => he.2 n l hn.1)
      (le_of_not_gt fun l => hn.2 m l he.1)

/-- Equivalent test used by the ordinary-table calculators. -/
theorem three_huge_entry (h : H3.{u}) :
    ∃ n, (tables n).mul 1 16 ≠ 0 ∧ ∀ k < n, (tables k).mul 1 16 = 0 := by
  obtain ⟨n,v,w⟩ := exists_q5 h tables
  refine ⟨n,(periodAtLeast32_iff _ _).mp v,?_⟩
  intro k l
  exact Classical.byContradiction fun e => w k l ((periodAtLeast32_iff _ _).mpr e)

#print axioms ThreeHuge.three_huge_q5
#print axioms ThreeHuge.three_huge_entry
end ThreeHuge
