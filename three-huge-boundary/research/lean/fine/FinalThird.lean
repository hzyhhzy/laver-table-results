import CertMembershipSemantics
import Q5Bounds.Q5.Lower

/-! Final results about literal membership-only proofs. -/
set_option autoImplicit false
namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower Membership
universe u

theorem extract : Cert.Extraction := fun h => witness_limit_of_funded h

theorem finite {d : Nat} (hit : word d ≠ 0) :
    Covers (treeAt (Hierarchy.fastEpsilon 120)) d ∧
    Covers (linesAt (Hierarchy.fastEpsilon 119)) d :=
  covers (Cert.entry_threehuge extract hit)

theorem no_short_word (h : ThreeHuge.H3.{u}) : Long Cert.closedWord :=
  Membership.no_short_proofs extract h

theorem no_short_word_of_hit {d : Nat} (hit : word d ≠ 0) : Long Cert.closedWord :=
  closed_word extract ⟨_,hit⟩

theorem no_short_seventeen {m : Nat}
    (lt : Third.cut tables m < FiniteTable.act tables m 1 16)
    (ok : FiniteTable.act tables m 1 16 < m) : Long Cert.seventeen :=
  seventeen extract lt ok

#print axioms finite
#print axioms no_short_word
#print axioms no_short_word_of_hit
#print axioms no_short_seventeen
end Q5Bounds.ThirdBarrier
