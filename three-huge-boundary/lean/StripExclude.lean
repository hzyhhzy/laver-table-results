import StripWide
import GapThreshold
import PurePivot
import BlockClass
set_option maxHeartbeats 3400000

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

open Q5Bounds.FiniteTable
namespace Chart
variable (C : Chart O)
local notation "J" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m
local notation "δ" => C.pt
set_option quotPrecheck false

open Q5Bounds Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul
local notation "H" => (J 1 15)
local notation "σ" => signature C.m

theorem diffOne {b : Nat} (l : 0 < σ b) (h : σ b < 4) : 16 ≤ J b 4 := by
  apply le_of_not_gt
  intro u
  have t := (classify (C.earlier (by decide : 16 ≤ 17)).le (u : J b 4 < 16)).2.2.2.1
  have e := fixes_below_signature Q5Bounds.tables C.m b 0 l
  have d := act_gt_input Q5Bounds.tables C.m b 3 (show σ b ≤ 3 from Nat.le_of_lt_succ h)
    (C.earlier (by decide))
  omega

theorem obstructFirst {a b : Nat} (z : J a 0 ≤ 2) (y : J a 4 = C.K)
    (h : H < J a 16) (l : 2 < σ (a ⋆ b)) (u : σ (a ⋆ b) < C.K) :
    H < J (a ⋆ b) C.K := by
  rw [signature_mul] at l u
  have low : 0 < σ b := lt_of_not_ge fun q =>
    l.not_ge ((act_mono Q5Bounds.tables C.m a q).trans z)
  have hi : σ b < 4 :=
    lt_of_not_ge fun q => u.not_ge (y.ge.trans (act_mono Q5Bounds.tables C.m a q))
  rw [←y,act_application]
  exact h.trans_le (act_mono Q5Bounds.tables C.m a (C.diffOne low hi))

theorem obstruct {a b : Nat} (lo : 1 ≤ a) (hi : a ≤ 32)
    (l : 2 < σ (a ⋆ b)) (u : σ (a ⋆ b) < C.K) : H < J (a ⋆ b) C.K := by
  rcases lt_or_ge a 6 with sm|big
  · have t := C.locate.2.2.2
    obtain ⟨_,_,_,dx,df,dr,db⟩ := top17 t
    have hu : H < J 4 16 := C.six_high.1.trans
      (C.six_high.2.1.trans_lt ((act_mono Q5Bounds.tables C.m 5
        (show 4 ≤ C.mu from (show 4 ≤ 17 by decide).trans C.lt_mu)).trans_lt dx))
    have hr := hu.trans df
    have hb := hr.trans dr
    have h1 := hb.trans db
    have hm := C.h17.le
    obtain ⟨k3,k4,k5⟩ := commonK (F:=Q5Bounds.tables) hm
    have z : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases z with rfl|rfl|rfl|rfl|rfl
    · exact C.obstructFirst ((C.low17 (i:=1) (k:=0) (y:=1)
        (by decide) (by decide) (by decide +kernel) (by decide)).le.trans (by decide))
        rfl h1 l u
    · have d : J 1 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
      have p2 : J 2 4 = C.K := by
        have k := next_small Q5Bounds.tables C.m 1 2 C.h9 (by decide)
        rw [d] at k
        exact k
      exact C.obstructFirst ((C.low17 (i:=2) (k:=0) (y:=0)
        (by decide) (by decide) (by decide +kernel) (by decide)).le.trans (by decide))
        p2 hb l u
    · exact C.obstructFirst (C.low17 (i:=3) (k:=0) (y:=2)
        (by decide) (by decide) (by decide +kernel) (by decide)).le k3 hr l u
    · exact C.obstructFirst ((C.low17 (i:=4) (k:=0) (y:=0)
        (by decide) (by decide) (by decide +kernel) (by decide)).le.trans (by decide))
        k4 hu l u
    · rw [signature_mul] at u
      have e : J 5 3 = C.K := k5
      have cut : σ b < 3 :=
        lt_of_not_ge fun q => u.not_ge (e.ge.trans (act_mono Q5Bounds.tables C.m 5 q))
      have act3 := act_gt_input Q5Bounds.tables C.m b 3 cut.le (C.earlier (by decide))
      rw [←e,act_application]
      exact C.six_high.1.trans_le
        (C.six_high.2.1.trans_le (act_mono Q5Bounds.tables C.m 5 act3))
  · exact strip_relay C.belowH C.afterK.le (C.allStrips big hi) u

#print axioms obstruct

end Chart
end ThreeHuge.Tree
