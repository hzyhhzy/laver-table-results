import Boundary.Minima
import Boundary.Periods
import FinalNine

/-!
# The interval between q(5) and q(9)

All three statements use the same set-sized 3-huge hypothesis. The last
statement is about proof cost in the specified membership calculus. The
first two are implications in Lean and assign no cost to a proof there.
-/
set_option autoImplicit false
universe u
namespace Q5Bounds.Boundary
open ThreeHuge Q5 Q5.Lower Q5Bounds.Membership ThirdBarrier

/-- Even though the input sentence checks a crossing (≥), its truth is
equivalent to attaining the exact period for the first time. -/
theorem exact_reading {k : Nat} (pos : 0 < k) :
    (statement (Cert.reach k)).TrueIn Membership.V.{u} ↔
      ∃ d, FirstAt 1 (2^k) d := by
  classical
  rw [threshold_reading pos]
  constructor
  · intro h
    have small (e : Nat) (he : e < Nat.find h) : period e 1 < 2^k :=
      Nat.lt_of_not_ge (Nat.find_min h he)
    exact ⟨_,ThirdBarrier.threshold_exact (Nat.find_spec h) small,small⟩
  · rintro ⟨d,p,_⟩
    exact ⟨d,p.ge⟩

/-- The full measure gives strictly smaller parameters for the tower,
the tower gives q(5), and 3-huge does not have a short proof of q(9).
In the third conjunct the background hypothesis is the soundness route.
No occurrence of period 512 is assumed in that conjunct. -/
theorem boundary :
    (H3.{u} → ∃ δ κ μ ν τ : Cardinal.{u}, τ.IsInaccessible ∧ ν < τ ∧
      ∃ W, AlmostThreeHugeMeasure δ κ μ ν W) ∧
    (AH3.{u} → ∃ d, FirstAt 1 (2^5) d) ∧
    (H3.{u} → Long (Cert.reach 9)) :=
  ⟨H3_implies_bounded_AH3, five_of_almost, q9_threehuge_barrier⟩

theorem both_ends (h : H3.{u}) :
    AH3.{u} ∧ (∃ d, FirstAt 1 (2^5) d) ∧ Long (Cert.reach 9) := by
  obtain ⟨δ,κ,μ,ν,_,_,_,w⟩ := boundary.{u}.1 h
  have a : AH3.{u} := ⟨δ,κ,μ,ν,w⟩
  exact ⟨a,boundary.{u}.2.1 a,boundary.{u}.2.2 h⟩

/-- The three comparisons, in order. The middle one is an inequality
of genuine cardinals. The other two use proof lengths and implications,
respectively. -/
theorem comparison (h : H3.{u}) :
    Long (Cert.reach 9) ∧
    (∃ a b, IsLeast almostPoints.{u} a ∧ IsLeast fullPoints.{u} b ∧ a < b) ∧
    (AH3.{u} → ∃ d, FirstAt 1 (2^5) d) :=
  ⟨q9_threehuge_barrier h, least_points h, five_of_almost⟩

/-- Independent of the large-cardinal hypothesis if the finite event is
given. No assumption about the consistency of the theory is used here. -/
theorem finite_end (occ : ∃ d, FirstAt 1 (2^9) d) : Long (Cert.reach 9) := by
  obtain ⟨d,e,_⟩ := occ
  exact q9_finite_barrier ⟨d,e.ge⟩

#print axioms comparison
#print axioms boundary
#print axioms both_ends
#print axioms exact_reading
#print axioms finite_end
#check ThreeHuge.least_points
#check ThreeHuge.ThreeHugeMeasure.lower_towers
#check ThirdBarrier.q9_maxima
#check ThirdBarrier.all_ge_nine_threehuge
#check ThirdBarrier.all_ge_nine_finite
end Q5Bounds.Boundary
