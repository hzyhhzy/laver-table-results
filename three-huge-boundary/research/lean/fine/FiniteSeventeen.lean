import FinalThird
import ThirdPeriods
import R7Funding

/-!
# Pure finite-table input to the 3-huge length bound

An occurrence of the ordinary first-row crossing for 2^17 supplies all
the required data. A proof of existence supplies its own occurrence by
soundness under the *same* H3 hypothesis. No assumption of H4 occurs.
-/
set_option autoImplicit false
namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower Q5.Lower.Third FiniteTable Q5Bounds.Membership
universe u

theorem direct_crossing {d : Nat} (h : 2^17 ≤ period d 1) :
    act tables d 1 16 < d :=
  Nat.lt_of_not_le fun a => (nonzero_iff_cross 1 16 d).mpr h
    ((le_act_iff tables d 1 16 d le_rfl).mp a)

theorem pure17 {m : Nat} (ok : act tables m 1 16 < m) :
    ∃ a b r d,
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      IsLeast {i | r7word i ≠ 0} r ∧ FirstAt 1 (2^17) d ∧
      a < r ∧ b < r ∧ r < d := by
  obtain ⟨p,q,t⟩ := r7cap ok
  have v := p.trans (q.trans t)
  have c := r7first (v.trans ok)
  have hit : r7word (act tables m 6 (act tables m 3 7)+1) ≠ 0 := c.1
  have f : Two.Funded _ := r7funding hit
  obtain ⟨a,b⟩ := covers (extract f)
  obtain ⟨x,h,l⟩ := a.maximum f.pos
  obtain ⟨y,k,u⟩ := b.maximum f.pos
  exact ⟨x,y,_,_,h,k,c,cross_action ok,l,u,Nat.succ_lt_succ v⟩

theorem finite_obstruction (h : ∃ d, 2^17 ≤ period d 1) :
    Cert.Obstruction Cert.seventeen (fun d => 2^17 ≤ period d 1) := by
  obtain ⟨m,hm⟩ := h
  have ok := direct_crossing hm
  obtain ⟨p,q,t⟩ := r7cap ok
  have l := p.trans (q.trans t)
  have c := r7first (l.trans ok)
  have hit : r7word (act tables m 6 (act tables m 3 7)+1) ≠ 0 := c.1
  have first : FirstAt 1 (2^17) (act tables m 1 16 + 1) := cross_action ok
  exact Cert.protect (extract (r7funding hit)) Cert.seventeen_spec (Cert.bounded _) Cert.seventeen_cost
    ⟨m,hm⟩ (fun d cross => (Nat.succ_lt_succ l).le.trans
      (Nat.le_of_not_gt fun small => cross.not_gt (first.2 d small)))

/-- No large-cardinal parameter at all. This form assumes just
    the actual finite crossing, at any order. -/
theorem long_if_exists (h : ∃ d, 2^17 ≤ period d 1) :
    Long Cert.seventeen :=
  Membership.protect (finite_obstruction h)

open private Q5Bounds.Membership.transfer from CertMembershipResult

/-- The measured theory and the ambient large-cardinal assumption
    both ask for just one 3-huge cardinal. No prior existence of
    the seventeenth crossing is needed here. -/
theorem long_under_three (h : ThreeHuge.H3.{u}) :
    Long Cert.seventeen :=
  Q5Bounds.Membership.transfer Cert.seventeen_cost
    (Cert.sound_barrier h StandardReading.seventeen_iff finite_obstruction)

#print axioms pure17
#print axioms long_if_exists
#print axioms long_under_three
end Q5Bounds.ThirdBarrier
