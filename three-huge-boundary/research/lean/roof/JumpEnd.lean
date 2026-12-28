import FinalNine
import JumpBudget
import JumpEndpoint
set_option autoImplicit false
universe u
namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower Q5.Lower.Third Q5Bounds.Membership FiniteTable
open FiniteTable.JWindow.Reserve
open Q5.Lower.Hierarchy
open private Q5Bounds.Q5.decoder_fits from Q5Bounds.Q5.Lower

theorem paidBound {d w : Nat} (h : BigSupply tables d w) :
    WitnessBound ZFCthreeHuge d (allowanceAt w) :=
  Frontend.Source.Forcing.Realize.Critical.positiveBig (k:=decoderBudget+101) h
    (le_max_left ..) Q5Bounds.Q5.decoder_fits bounded_reflection

theorem largeRequest {a : Nat} (ex : ∃ i, 2^9 ≤ period i 1) (first : FirstAt 1 (2^8) a)
    {k : Nat} (high : 9 ≤ k) (r : Request ZFCthreeHuge (Cert.reach k)) :
    2^(fastEpsilon a) < proofSize r := by
  obtain ⟨i,hi⟩ := ex
  obtain ⟨z,b,d,hz,hb,lt,_,pay⟩ := billCross hi
  have eq : a = z := le_antisymm
    (Nat.le_of_not_gt fun l => hz.1.ge.not_gt (first.2 z l))
    (Nat.le_of_not_gt fun l => first.1.ge.not_gt (hz.2 a l))
  by_contra! small
  rw [eq] at small
  obtain ⟨n,l,v⟩ := paidBound pay (Cert.bounded _) r (small.trans (le_max_right ..))
  obtain ⟨j,w,fit⟩ := (Cert.reach_spec (by omega : 0 < k)).sound n v
  have chk : 2^9 ≤ period j 1 := (Nat.pow_le_pow_right (by decide) high).trans fit
  exact chk.not_gt (hb.2 j (w.trans_lt (l.trans lt)))

theorem largeBoth {a : Nat} (ex : ∃ i, 2^9 ≤ period i 1) (first : FirstAt 1 (2^8) a)
    {k : Nat} (high : 9 ≤ k) :
    (∀ p : Proof (Cert.reach k), 2^(fastEpsilon a) < cost p) ∧
    ∀ l, Written (Cert.reach k) l → fastEpsilon a < l := by
  constructor
  · intro p
    obtain ⟨r,c⟩ := tree p
    exact (largeRequest ex first high r).trans_eq c
  · intro l p
    obtain ⟨r,c⟩ := Shared.to_request (written p)
    exact Nat.lt_of_not_ge fun b => (largeRequest ex first high r).not_ge
      (c.le.trans (Nat.pow_le_pow_right (by decide) b))

theorem largeUnderThree (h : ThreeHuge.H3.{u}) {a : Nat} (first : FirstAt 1 (2^8) a)
    {k : Nat} (high : 9 ≤ k) :
    (∀ p : Proof (Cert.reach k), 2^(fastEpsilon a) < cost p) ∧
    ∀ l, Written (Cert.reach k) l → fastEpsilon a < l := by
  constructor
  · intro p
    obtain ⟨r,_⟩ := tree p
    exact (largeBoth (event_under_three h high r) first high).1 p
  · intro l p
    obtain ⟨r,_⟩ := Shared.to_request (written p)
    exact (largeBoth (event_under_three h high r) first high).2 l p
#print axioms largeBoth
#print axioms largeUnderThree
end Q5Bounds.ThirdBarrier
