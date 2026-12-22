import NineTilt
import ThirdPeriods
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

open Q5.Lower Q5.Lower.Two Q5.Lower.Two.Small Q5.Lower.Third
local infixl:65 " ⊚ " => (F m).comp
local notation "S" => ((3:Nat) ⋆ 2)
local notation "P" => (S ⋆ 3)
local notation "C" => (P ⋆ 1)
local notation "K" => (j 4)
local notation "A" => (f 7 2)
local notation "X" => (8 ⋆ 8)
local notation "D" => (f C A)
local notation "B" => ((C ⊚ 7) ⋆ (2^A-1))
local notation "M" => ((C ⊚ 7) ⊚ 11)
local notation "G" => ((C ⊚ X) ⋆ 8)
local notation "Y" => (7 ⋆ (8 ⋆ 3))
local notation "Z" => (Y ⋆ 9)
local notation "R" => (B ⋆ Z)

theorem pureBudget (hm : 17 ≤ m) (paid : PeriodAtLeast32 (F m)) (live : j 8 < m) :
    f R 0 = 1 ∧ f R 1 = 2 ∧ f M 2 < f R 2 ∧ f R (f 9 3) ≤ f C (f 7 (A+1)) ∧
    f C (f 7 (A+1)) < j 8 := by
  have a70 : f 7 0 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a71 : f 7 1 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a10 : f 1 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have reserve := reserveFivePure paid hm
  have data := higherData F m paid
  have aw : A < K := data.mu_lt_five.trans (data.five_lt_six.trans
    (data.six_lt_seven.trans (data.seven_lt_eight.trans data.eight_lt_upper)))
  obtain ⟨z0,z1,z2,upper⟩ := tiltNine hm paid
  obtain ⟨c3,c4,ck⟩ := fiveHead (F:=F) hm
  have c0 : f (C ⊚ 7) 0 = 5 := by rw [act_composition,a70,c3]
  have c1 : f (C ⊚ 7) 1 = K := by rw [act_composition,a71,c4]
  have v := (fiveMoves (F:=F) (m:=m) paid hm).2.2.2.2
  have a : 5 < A := (show 5 < 9 by decide).trans_le data.mu_lower
  have am : A < m := aw.trans data.upper_below
  have e0 := headAt (F:=F) (m:=m) (show 0 < A by omega) am.le
  have e1 := boundary am a10
  have s0 : signature m (2^A-1) = 0 :=
    (LaverWA0.MoveExactCutoffAction.exactHit F (show 0 < A by omega) am.le).1
  have sb : signature m B = 5 := by rw [signature_mul,s0,c0]
  have fix (i : Nat) (h : i < 5) : f B i = i := fixes_below_signature F m B i (by omega)
  have bs : f B 5 = f M 2 := by rw [←c0,act_application,e0,act_composition,v]
  have bl : f B K = f C (f 7 (A+1)) := by rw [←c1,act_application,e1,act_composition]
  have cost := (act_strict_below_cap F m C _ _ reserve (ck.trans_lt live)).trans_eq ck
  have top := bl.trans_lt (cost.trans live)
  have lift : K ≤ f B 5 := by
    rw [bs,v,←c4]
    exact act_mono F m C ((show 4 ≤ A by omega).trans
      (le_act F m 7 _ am.le))
  refine ⟨?_,?_,?_,?_,cost⟩
  · exact (application_at F m B Z (fix 0 (by decide)) z0).trans (fix 1 (by decide))
  · exact (application_at F m B Z (fix 1 (by decide)) z1).trans (fix 2 (by decide))
  · rw [application_at F m B Z (fix 2 (by decide)) rfl]
    exact bs.symm.trans_lt (act_strict_below_cap F m B _ _ z2
      ((act_mono F m B ((act_mono F m Z (by decide : 2 ≤ 5)).trans upper.le)).trans_lt top))
  · have l := (act_mono F m 9 (by decide : 3 ≤ 4)).trans (data.eight_lt_upper.le.trans lift)
    exact ((act_mono F m R l).trans_eq (act_application F m B Z 5)).trans
      ((act_mono F m B upper.le).trans_eq bl)

/-- A table witnessing q(9) by itself supplies the diagram.
    The cost is strictly less than the least such order. -/
theorem pureCut (live : j 8 < m) :
    ∃ d, d < j 8 + 1 ∧ Narrow F d := by
  have t : K < m := (act_mono F m 1 (by decide : 4 ≤ 8)).trans_lt live
  have paid : PeriodAtLeast32 (F m) := aliveShort le_rfl t
  have hm : 17 ≤ m := by
    by_contra e
    have h : (F 17).mul 1 (2^4) = 0 :=
      (A17.correct (F 17) A17.verified 1 (by decide) (by decide) 16).trans (by decide +kernel)
    have k := (F 17).projection (F m) (Nat.pow_dvd_pow 2 (by omega : m ≤ 17)) 1 (2^4)
    rw [h,Nat.zero_mod] at k
    exact (periodAtLeast32_iff F m).mp paid k.symm
  have hit := hitFivePure hm live
  obtain ⟨sg,jump,m0,cross,_⟩ := fiveMoves paid hm
  obtain ⟨r0,r1,r2,cap,low⟩ := pureBudget hm paid live
  exact ⟨f C (f 7 (A+1)) + 1, Nat.succ_lt_succ low,
    projectShort (c:=f C (f 7 (A+1))+1) (low.trans live) paid sg jump hit m0 cross.le
      r0 r1 r2 (Nat.lt_succ_of_le cap)⟩

end Q5Bounds.FiniteTable.JWindow

namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower Q5.Lower.Third FiniteTable

theorem pureNine {i : Nat} (h : 2^9 ≤ period i 1) :
    ∃ d n, Two.Funded d ∧ d < n ∧ FirstAt 1 (2^9) n := by
  have live : act tables i 1 8 < i :=
    Nat.lt_of_not_le fun a => (nonzero_iff_cross 1 8 i).mpr h
      ((le_act_iff tables i 1 8 i le_rfl).mp a)
  obtain ⟨d,lt,h⟩ := JWindow.pureCut live
  exact ⟨d,_,h,lt,cross_action live⟩

#print axioms pureNine
end Q5Bounds.ThirdBarrier
