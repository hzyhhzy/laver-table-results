import NineCert

set_option autoImplicit false
namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower Q5Bounds.Membership

theorem reach9_long (r :
    (∀ p : Proof (Cert.reach 9), Hierarchy.fastEpsilon 120 < cost p) ∧
    (∀ l, Written (Cert.reach 9) l → Hierarchy.fastEpsilon 119 < l)) :
    Long (Cert.reach 9) := by
  refine ⟨?_,r.1,fun k h => ⟨Shared.shared_budget_large,r.2 k h⟩⟩
  rw [←sameF,statement_lift]
  exact Cert.nine_cost

#print axioms reach9_long
end Q5Bounds.ThirdBarrier
