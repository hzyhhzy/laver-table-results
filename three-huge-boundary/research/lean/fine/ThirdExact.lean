import FinalThird
import ThirdPeriods

/-!
All conclusions are conditional on the displayed comparison at one finite order.
No consistency assertion or large cardinal is part of this implication.
-/
set_option autoImplicit false
namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower FiniteTable Membership

theorem exact_seventeen {m : Nat}
    (lt : Third.cut tables m < act tables m 1 16)
    (ok : act tables m 1 16 < m) :
    ∃ a b d e,
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      IsLeast {i | word i ≠ 0} d ∧ FirstAt 1 (2^17) e ∧
      a < d ∧ b < d ∧ d < e ∧ Long Cert.closedWord ∧ Long Cert.seventeen := by
  have f := first_word (lt.trans ok)
  have hit : word (Third.cut tables m + 1) ≠ 0 := f.1
  obtain ⟨a,b,_,_,u,v,l,r⟩ := Membership.from_word extract hit
  exact ⟨a,b,_,_,u,v,f,cross_action ok,l,r,Nat.succ_lt_succ lt,
    no_short_word_of_hit hit,no_short_seventeen lt ok⟩

theorem between_sixteen_seventeen {m : Nat}
    (lo : act tables m 1 15 < Third.cut tables m)
    (lt : Third.cut tables m < act tables m 1 16)
    (ok : act tables m 1 16 < m) :
    ∃ c d e, FirstAt 1 (2^16) c ∧ IsLeast {i | word i ≠ 0} d ∧
      FirstAt 1 (2^17) e ∧ c < d ∧ d < e := by
  exact ⟨_,_,_,cross_action (lo.trans (lt.trans ok)),first_word (lt.trans ok),
    cross_action ok,Nat.succ_lt_succ lo,Nat.succ_lt_succ lt⟩

#print axioms exact_seventeen
#print axioms between_sixteen_seventeen
end Q5Bounds.ThirdBarrier
