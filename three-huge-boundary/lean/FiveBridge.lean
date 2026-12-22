import FiveMoves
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
local notation "R" => (B ⋆ 9)


theorem fiveBridge (paid : PeriodAtLeast32 (F m)) (h17 : 17 ≤ m)
    (upper : f 9 5 < K) (reserve : f 7 (A+1) < K)
    (live : j 8 < m) :
    f R 0 = 1 ∧ f R 1 = 2 ∧ f M 2 < f R 2 ∧ f R (f 9 3) ≤ f C (f 7 (A+1)) ∧
    f C (f 7 (A+1)) < j 8 := by
  have data := higherData F m paid
  have hm : 17 ≤ m := h17
  have a70 : f 7 0 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a71 : f 7 1 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a90 : f 9 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a91 : f 9 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a82 : f 8 2 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a12 : f 1 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a10 : f 1 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a92 : f 9 2 = A := by
    simpa only [a82,a12,data.p84] using Two.Small.step F m 8 2 (by omega) (by decide)
  obtain ⟨c3,c4,ck⟩ := fiveHead (F:=F) hm
  have c0 : f (C ⊚ 7) 0 = 5 := by rw [act_composition,a70,c3]
  have c1 : f (C ⊚ 7) 1 = K := by rw [act_composition,a71,c4]
  have v := (fiveMoves (F:=F) (m:=m) paid hm).2.2.2.2
  have a : 5 < A := by
    have t := act_strict_below_cap F m 9 2 5 (by decide) (upper.trans_le (act_le ..))
    have z := (liftRows paid).lower
    omega
  have am : A < m := (a92.symm.trans_le (act_mono F m 9 (by decide : 2 ≤ 5))).trans_lt
    (upper.trans_le (act_le ..))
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
  have amk := a92.symm.trans_le (act_mono F m 9 (show 2 ≤ 5 by decide))
  have aw := amk.trans_lt upper
  have lift : K ≤ f B 5 := by
    rw [bs,v,←c4]
    exact act_mono F m C ((show 4 ≤ A by omega).trans
      (le_act F m 7 _ am.le))
  refine ⟨?_,?_,?_,?_,cost⟩
  · exact (application_at F m B 9 (fix 0 (by decide)) a90).trans (fix 1 (by decide))
  · exact (application_at F m B 9 (fix 1 (by decide)) a91).trans (fix 2 (by decide))
  · rw [application_at F m B 9 (fix 2 (by decide)) a92]
    exact bs.symm.trans_lt (act_strict_below_cap F m B _ _ a
      ((act_mono F m B aw.le).trans_lt top))
  · have l := (act_mono F m 9 (by decide : 3 ≤ 5)).trans (upper.le.trans lift)
    exact ((act_mono F m R l).trans_eq (act_application F m B 9 5)).trans
      ((act_mono F m B upper.le).trans_eq bl)

#print axioms fiveBridge

end Q5Bounds.FiniteTable.JWindow
