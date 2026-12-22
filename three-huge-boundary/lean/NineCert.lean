import CertMembershipSemantics
import PureNine
import Two.Bound

/-!
# A uniform length bound from crossing 512

All arithmetic input is supplied by a single classical finite Laver table.
The quantified extractor is discharged in FinalNine.
-/

set_option autoImplicit false
universe u

namespace Q5Bounds.Cert
open Q5 Q5.Lower Item1IntrinsicQuantified

def reach (k : Nat) : Matrix := matrix (check (crossing 1 k))

theorem reach_spec {k : Nat} (pos : 0 < k) :
    Specifies (reach k) (fun d => 2^k ≤ period d 1) := by
  have l : 1 < 2^k := Nat.pow_lt_pow_right (by decide : 1 < 2) pos
  exact crossing_spec 1 k l l

theorem nine_cost : cost (reach 9) < 2^64 :=
  price (reach 9) (by decide +kernel)

end Q5Bounds.Cert

namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower Q5Bounds.Membership

theorem reach_true {k : Nat} (pos : 0 < k) :
    StandardReading.TrueInV.{u} (Cert.reach k) ↔ ∃ d, 2^k ≤ period d 1 :=
  (StandardReading.translation_iff (Cert.bounded _)).trans (Cert.reach_spec pos).iff

theorem threshold_reading {k : Nat} (pos : 0 < k) :
    (statement (Cert.reach k)).TrueIn Membership.V.{u} ↔ ∃ d, 2^k ≤ period d 1 :=
  (Membership.true_in_sets _).trans (reach_true pos)

theorem nine_budget {m : Nat} (ok : 2^9 ≤ period m 1) :
    ∃ d, Two.Funded d ∧ ∀ r, 2^9 ≤ period r 1 → d < r := by
  obtain ⟨d,n,hd,lt,first⟩ := pureNine ok
  exact ⟨d,hd,fun r hr => lt.trans_le (Nat.le_of_not_gt fun l => hr.not_gt (first.2 r l))⟩

/-- No hypothesis about existence at k beyond one observed crossing at 9. -/
theorem no_short_from_nine (ex : Cert.Extraction) (occ : ∃ i, 2^9 ≤ period i 1)
    {k : Nat} (high : 9 ≤ k) :
    (∀ r : Proof (Cert.reach k), Hierarchy.fastEpsilon 120 < cost r) ∧
    (∀ l, Written (Cert.reach k) l → Hierarchy.fastEpsilon 119 < l) := by
  obtain ⟨i,h⟩ := occ
  obtain ⟨d,pay,gt⟩ := nine_budget h
  have notLow : ¬ ∃ n < d, witnessed (Cert.reach k) n := by
    rintro ⟨n,lt,v⟩
    obtain ⟨r,b,c⟩ := (Cert.reach_spec (by omega : 0 < k)).sound n v
    exact (b.trans_lt lt).not_ge (gt r ((Nat.pow_le_pow_right (by decide) high).trans c)).le
  have a := covers (ex pay)
  constructor
  · intro r
    exact Nat.lt_of_not_ge fun l => notLow (a.1 _ (Cert.bounded _) ⟨r,l⟩)
  · intro l r
    exact Nat.lt_of_not_ge fun z => notLow (a.2 _ (Cert.bounded _) ⟨l,z,r⟩)

theorem event_under_three (h : ThreeHuge.H3.{u}) {k : Nat} (high : 9 ≤ k)
    (r : Request ZFCthreeHuge (Cert.reach k)) :
    ∃ i, 2^9 ≤ period i 1 := by
  obtain ⟨i,w⟩ := Cert.request_event h (reach_true (by omega : 0 < k)) r
  exact ⟨i,(Nat.pow_le_pow_right (by decide) high).trans w⟩

theorem no_short_under_three (ex : Cert.Extraction) (h : ThreeHuge.H3.{u})
    {k : Nat} (high : 9 ≤ k) :
    (∀ r : Proof (Cert.reach k), Hierarchy.fastEpsilon 120 < cost r) ∧
    (∀ l, Written (Cert.reach k) l → Hierarchy.fastEpsilon 119 < l) := by
  constructor
  · intro p
    obtain ⟨r,_⟩ := Membership.tree p
    exact (no_short_from_nine ex (event_under_three h high r) high).1 p
  · intro l p
    obtain ⟨r,_⟩ := Shared.to_request (written p)
    exact (no_short_from_nine ex (event_under_three h high r) high).2 l p

theorem nine_extrema (ex : Cert.Extraction) {m : Nat} (ok : 2^9 ≤ period m 1) :
    ∃ a b n,
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      FirstAt 1 (2^9) n ∧ a < n ∧ b < n := by
  obtain ⟨d,n,pay,lt,first⟩ := pureNine ok
  obtain ⟨a,b⟩ := covers (ex pay)
  obtain ⟨x,h,l⟩ := a.maximum (Two.Funded.pos pay)
  obtain ⟨y,k,u⟩ := b.maximum (Two.Funded.pos pay)
  exact ⟨x,y,n,h,k,first,l.trans lt,u.trans lt⟩

#print axioms nine_budget
#print axioms no_short_from_nine
#print axioms no_short_under_three
#print axioms nine_extrema
#print axioms threshold_reading

end Q5Bounds.ThirdBarrier
