import PureNine
import GridJump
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
open Q5Bounds.Q5.Lower.Hierarchy
namespace Reserve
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


theorem jumpSeven (hm : 17 ≤ m) (live : j 8 < m) : j 7 < D := by
  have low := hingeHighPure hm live
  have low7 : j 7 < m := (act_mono F m 1 (by decide : 7 ≤ 8)).trans_lt live
  have h16 := sixteenPastSeven hm low7
  have c := doubleNear (F:=F) hm 1
  rw [mul_next_small F m 1 (by omega) (by decide)] at c
  have ne : j 7 < f C 16 := by
    by_contra! e
    have r := congruent_read F m c (e.trans_lt low)
    exact h16.not_ge (r.symm.trans_le e)
  exact ne.trans_le (act_mono F m C ((by decide : 16 ≤ 17).trans (ge17 hm)))

theorem highWindow (hm : 17 ≤ m) (paid : PeriodAtLeast32 (F m)) (live : j 8 < m) :
    j 7 + 1 ≤ f G 5 ∧ f G K < f M 2 ∧ f M 2 < j 8 := by
  obtain ⟨_,entry,_,cross,mid⟩ := fiveMoves paid hm
  have a := (jumpSeven hm live).trans_eq entry.symm
  have b := (act_mono F m 1 (show 4 ≤ 7 by decide)).trans_lt (jumpSeven hm live)
  have reserve := reserveFivePure paid hm
  have ck := (fiveHead (F:=F) hm).2.2
  have top : f M 2 < j 8 := mid.trans_lt
    ((act_mono F m 7 (Nat.le_succ A)).trans_lt reserve |>
      fun le => (act_strict_below_cap F m C _ _ le (ck.trans_lt live)).trans_eq ck)
  have midle : f G D ≤ f M 2 := cross.trans_le (act_mono F m M (by decide))
  exact ⟨a,(act_strict_below_cap F m G _ _ b (midle.trans_lt (top.trans live))).trans_le midle,top⟩

theorem nineMargin (hm : 17 ≤ m) (paid : PeriodAtLeast32 (F m)) (live : j 8 < m)
    (n : Nat) (small : n ≤ j 7 + 1) :
    fastEpsilon n < f G K ∧ f G K < j 8 := by
  obtain ⟨entry,mid,top⟩ := highWindow hm paid live
  have high := mid.trans top
  have sg := (fiveMoves paid hm).1
  exact ⟨jumpK paid (by rw [sg]; decide) (high.trans live)
    (small.trans (entry.trans (act_mono F m G (by decide)))),high⟩
#print axioms nineMargin

end Reserve
end Q5Bounds.FiniteTable.JWindow
