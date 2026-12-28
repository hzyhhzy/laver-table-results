import StripRows
import GapThreshold
set_option maxHeartbeats 4200000
namespace Q5Bounds.ThirdBarrier
open FiniteTable
universe u

/-- A simultaneous flat interval for rows six through sixteen. -/
theorem plateau (h : ThreeHuge.H4.{u}) :
    ∃ a b, FirstAt 1 (2^5) a ∧ FirstAt 1 (2^16) b ∧ a < b ∧
    ∀ i, 6 ≤ i → i ≤ 16 → ∀ r, a-1 ≤ r → r ≤ b →
      period r i = period (a-1) i := by
  apply h.suffices
  intro O i₀ l₀ k₀ d₀ x g
  let w : ThreeHuge.Tree.State O := ⟨x,g.valid⟩
  obtain ⟨m,p⟩ := (ThreeHuge.Tree.algebra O).orderAt w
  let C : ThreeHuge.Tree.Chart O := ⟨w,m,p,g⟩
  obtain ⟨p1,p2,p3,p4⟩ := C.locate
  have h15 := p1.trans (p2.trans (p3.trans p4))
  have le : C.K < act tables m 1 15 :=
    act_strict_below_cap tables m 1 _ _ (by decide : 4 < 15) h15
  refine ⟨_,_,cross_action C.hK,cross_action h15,Nat.succ_lt_succ le,?_⟩
  intro i il iu r
  simp only [Nat.add_sub_cancel]
  intro lo hi
  obtain ⟨e,_,pe⟩ := period_is_power_two tables C.K i _ (period_spec C.K i)
  change period r i = period C.K i
  rw [pe]
  apply exponent_iff (m:=m) (hi.trans h15)
  have t := exponent_at C.hK.le pe
  intro k
  refine ⟨fun s => (t k).mp (lo.trans s), fun s => hi.trans ?_⟩
  exact (C.strips il iu k).resolve_left ((t k).mpr s).not_gt

#print axioms plateau
end Q5Bounds.ThirdBarrier
