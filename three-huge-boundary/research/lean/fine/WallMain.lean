import WallStep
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
local notation "F" => C.row

set_option quotPrecheck false

local notation "j" => (F 1).act
local notation "B" => (F 2).act
local notation "R" => (F 3).act
local notation "U" => (F 4).act
local notation "V" => (F 5).act
local notation "P" => (F 6).act
local notation "Y" => (F 7).act
local notation "A" => δ C.mu
local notation "L" => δ C.K


open Q5Bounds Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul

local notation "H" => (J 1 15)
local notation "σ" => signature C.m


/-- When the left input already moves 8, an auxiliary row with a jump
from 8 to at least 16 cannot act on K below the sixteenth threshold. -/
theorem twiceObstruct {z b : Nat}
    (early : σ b < 8) (sign : σ ((1 ⋆ z) ⋆ b) = 8)
    (jump : 16 ≤ J ((1 ⋆ z) ⋆ b) 8) : H < J ((1 ⋆ z) ⋆ b) C.K := by
  let s := σ b
  let l := 1 ⋆ z
  have y : J l s = 8 := by rw [signature_mul] at sign; exact sign
  have e := wallShape («F»:=Q5Bounds.tables) C.h17.le C.kTop.le early y
  have w : s=1 ∨ s=2 ∨ s=4 := by
    change wShape _ s at e
    unfold wShape at e
    omega
  obtain ⟨i,i2,r,t,_,c,n⟩ := C.wallNum w
  obtain ⟨hi,h1⟩ := C.wallBasic e
  have k := C.wallCross y r t
  have small : J l (2*s-1) < 16 := C.wallPrem e
  change H < J (l ⋆ b) C.K
  change H < J l 16 at hi
  change C.K ≤ J l (2*s) at k
  have hm := (C.earlier (by decide : 16 ≤ 17)).le
  have ek : 8 < C.K := (by decide : 8<16).trans C.kTop
  have h : J (l ⋆ b) 8 = J l (J b s) := by rw [←act_application, y]
  have fwd : 2*s ≤ J b s := by
    apply le_of_not_gt; intro a
    have p := act_mono Q5Bounds.tables C.m l (Nat.le_sub_one_of_lt a)
    exact (not_lt_of_ge (show 16 ≤ J (l ⋆ b) 8 from jump)) (h.trans_lt (p.trans_lt small))
  rcases lt_or_eq_of_le k with big|eq
  · apply lt_of_not_ge
    intro bad
    have cap := (act_mono Q5Bounds.tables C.m (l ⋆ b) ek.le).trans_lt (bad.trans_lt C.belowH)
    have sLive : J b s < C.m := (le_act Q5Bounds.tables C.m l _ (act_le ..)).trans_lt (h.symm.trans_lt cap)
    obtain ⟨d,ds,dec⟩ := wallDecompose («F»:=Q5Bounds.tables) hm c
      (wallRun («F»:=Q5Bounds.tables) (s:=s) rfl (by omega) fwd sLive)
    have d' : C.K < σ (l ⋆ d) := by
      rw [signature_mul]; exact big.trans_le (act_mono _ _ _ ds)
    have left : σ (1 ⋆ (z ⋆ 2^i)) = 8 := by
      rw [(Q5Bounds.tables C.m).mul_distrib,signature_mul,signature_mul,
        signature_pow _ i (by omega),r]
      exact y
    have h0 := C.obstruct (a:=1) (b:=z ⋆ 2^i) (by decide) (by decide)
      (by rw [left];decide) (by rw [left];exact ek)
    have w0 := act_application Q5Bounds.tables C.m (l ⋆ d) (l ⋆ (1 ⋆ 2^i)) C.K
    rw [fixes_below_signature _ _ _ _ d'] at w0
    have q0 : H < J (l ⋆ (d ⋆ (1 ⋆ 2^i))) C.K := by
      rw [(Q5Bounds.tables C.m).mul_distrib,w0]
      have tmp : H < J (l ⋆ (1 ⋆ 2^i)) C.K := by
        rw [(Q5Bounds.tables C.m).mul_distrib] at h0
        exact h0
      exact tmp.trans_le (le_act _ _ _ _ (act_le ..))
    have dq : congruent C.m 16 b (d ⋆ (1 ⋆ 2^i)) :=
      congruent_trans dec (congruent_mul Q5Bounds.tables C.m (a:=d) (b:=d) rfl n)
    have x := congruent_read Q5Bounds.tables C.m (congruent_transport Q5Bounds.tables C.m dq l) (bad.trans_lt hi)
    exact q0.not_ge (x.symm.trans_le bad)
  · rw [eq,act_application]
    rcases w with w|w|w
    · rw [w]
      exact (h1 w).trans_le (act_mono _ _ _ (wallAt2 C.h17.le w))
    · have hh : 16 ≤ J b 4 := C.diffOne (by change 0<s;omega) (by change s<4;omega)
      rw [w]; exact hi.trans_le (act_mono _ _ _ hh)
    · have hh : 16 ≤ J b 8 := by
        apply le_of_not_gt; intro q
        have a := (classify hm ((act_mono Q5Bounds.tables C.m b (by decide : 4≤8)).trans_lt q)).2.2.2.2 q
        have g := act_gt_input Q5Bounds.tables C.m b 7 (by change s≤7;omega) (by omega)
        omega
      rw [w]; exact hi.trans_le (act_mono _ _ _ hh)
#print axioms twiceObstruct

end Chart
end ThreeHuge.Tree
