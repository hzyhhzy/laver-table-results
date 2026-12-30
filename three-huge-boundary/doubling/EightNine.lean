import Boundary
import EightBridge

/-!
# The adjacent thresholds 8 and 9

The first comparison is an existence theorem from the almost tower.
The middle comparison is about the least cardinals. The last is a
lower bound on proof length in the specified membership calculus.
-/
set_option autoImplicit false
universe u
namespace Q5Bounds.Boundary
open ThreeHuge Q5 Q5.Lower Q5Bounds.Membership ThirdBarrier

/-- The same witness s determines all four least orders. -/
theorem four_of_almost (h : AH3.{u}) :
    ∃ s, FirstAt 1 (2^5) s ∧ FirstAt 1 (2^6) (2*s-1) ∧
      FirstAt 1 (2^7) (4*s-3) ∧ FirstAt 1 (2^8) (8*s-7) := by
  obtain ⟨s,p⟩ := five_of_almost h
  exact ⟨s,p,first_six_seven_eight p⟩

theorem eight_of_almost (h : AH3.{u}) : ∃ d, FirstAt 1 (2^8) d :=
  five_iff_eight.mp (five_of_almost h)

theorem through_eight (h : AH3.{u}) {k : Nat} (hk : k ≤ 8) :
    ∃ d, FirstAt 1 (2^k) d := by
  obtain ⟨_,p⟩ := eight_of_almost h
  exact lower_first p hk

/-- The same encoded predicate as in the obstruction theorem. -/
theorem encoded_through_eight (h : AH3.{u}) {k : Nat} (pos : 0 < k) (hk : k ≤ 8) :
    (statement (Cert.reach k)).TrueIn Membership.V.{u} :=
  (exact_reading pos).mpr (through_eight h hk)

/-- State the three comparisons in increasing order, with separate hypotheses. -/
theorem boundary_eight :
    (AH3.{u} → ∃ d, FirstAt 1 (2^8) d) ∧
    (H3.{u} → ∃ a b, IsLeast almostPoints.{u} a ∧ IsLeast fullPoints.{u} b ∧ a < b) ∧
    (H3.{u} → Long (Cert.reach 9)) :=
  ⟨eight_of_almost, least_points, q9_threehuge_barrier⟩

/-- Under one common hypothesis, retain the weaker premise for the upper bound. -/
theorem comparison_eight (h : H3.{u}) :
    (AH3.{u} → ∃ d, FirstAt 1 (2^8) d) ∧
    (∃ a b, IsLeast almostPoints.{u} a ∧ IsLeast fullPoints.{u} b ∧ a < b) ∧
    Long (Cert.reach 9) :=
  ⟨eight_of_almost, least_points h, q9_threehuge_barrier h⟩

/-- Also supply the tower, so the first implication is nonvacuous. -/
theorem both_ends_eight (h : H3.{u}) :
    AH3.{u} ∧ (∃ d, FirstAt 1 (2^8) d) ∧ Long (Cert.reach 9) := by
  obtain ⟨a,_,z⟩ := both_ends h
  exact ⟨a,eight_of_almost a,z⟩

/-- No gap in the indices between the two ranges of the results. -/
theorem adjacent_ranges :
    (AH3.{u} → ∀ k : Nat, k ≤ 8 → ∃ d, FirstAt 1 (2^k) d) ∧
    (H3.{u} → ∀ k : Nat, 9 ≤ k →
      (∀ r : Proof (Cert.reach k), Hierarchy.fastEpsilon 120 < cost r) ∧
      (∀ l, Written (Cert.reach k) l → Hierarchy.fastEpsilon 119 < l)) :=
  ⟨fun h _ le => through_eight h le, fun h _ le => all_ge_nine_threehuge h le⟩

#print axioms four_of_almost
#print axioms eight_of_almost
#print axioms encoded_through_eight
#print axioms boundary_eight
#print axioms comparison_eight
#print axioms both_ends_eight
#print axioms adjacent_ranges
end Q5Bounds.Boundary
