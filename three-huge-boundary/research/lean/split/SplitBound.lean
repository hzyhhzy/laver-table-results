import Q5Bounds.Q5.Lower
import SplitGrid

set_option autoImplicit false
namespace Q5Bounds.Q5
open Lower
theorem splitWitness {m : Nat} (h : Third.SplitPaid tables m) :
    WitnessBound ZFCthreeHuge m symbolLimit ∧ maxLeastWitness ZFCthreeHuge symbolLimit < m :=
  ⟨witness_limit_of_funded h, theory_bound_of_funded h⟩

#print axioms splitWitness
end Q5Bounds.Q5
