import NineWrapper
import Q5Bounds.Q5.Lower

/-!
# A 3-huge proof-length obstruction at the ninth first-row threshold

This file discharges the extraction argument of NineCert. The purely
finite formulation takes any one occurrence of a crossing at 512.
The alternative formulation assumes the truth of 3-huge and needs no
prior occurrence, since each putative proof supplies its own.
-/
set_option autoImplicit false
universe u
namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower Q5Bounds.Membership

theorem extractNine : Cert.Extraction := fun h => witness_limit_of_funded h

theorem q9_finite_barrier (occ : ∃ i, 2^9 ≤ period i 1) :
    Long (Cert.reach 9) :=
  reach9_long (no_short_from_nine extractNine occ le_rfl)

theorem q9_threehuge_barrier (h : ThreeHuge.H3.{u}) :
    Long (Cert.reach 9) :=
  reach9_long (no_short_under_three extractNine h le_rfl)

theorem all_ge_nine_finite (occ : ∃ i, 2^9 ≤ period i 1) {k : Nat} (high : 9 ≤ k) :
    (∀ r : Proof (Cert.reach k), Hierarchy.fastEpsilon 120 < cost r) ∧
    (∀ l, Written (Cert.reach k) l → Hierarchy.fastEpsilon 119 < l) :=
  no_short_from_nine extractNine occ high

theorem all_ge_nine_threehuge (h : ThreeHuge.H3.{u}) {k : Nat} (high : 9 ≤ k) :
    (∀ r : Proof (Cert.reach k), Hierarchy.fastEpsilon 120 < cost r) ∧
    (∀ l, Written (Cert.reach k) l → Hierarchy.fastEpsilon 119 < l) :=
  no_short_under_three extractNine h high

theorem q9_maxima {m : Nat} (occ : 2^9 ≤ period m 1) :
    ∃ a b n,
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      FirstAt 1 (2^9) n ∧ a < n ∧ b < n :=
  nine_extrema extractNine occ

#print axioms extractNine
#print axioms q9_finite_barrier
#print axioms q9_threehuge_barrier
#print axioms all_ge_nine_finite
#print axioms all_ge_nine_threehuge
#print axioms q9_maxima
#print axioms threshold_reading
end Q5Bounds.ThirdBarrier
