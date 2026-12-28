import EarlyMark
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


open Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul


variable {i t n : Nat}
theorem mark_interval (hi : i+2 < C.m) (ip : 0 < i) (ht : t ≤ C.m) :
    δ t < C.mark i ↔ t ≤ i := by
  constructor
  · intro a
    have := C.LT ht (a.trans (C.mark_high ip hi))
    omega
  · intro a
    exact lt_of_le_of_lt (C.inc a (by omega)) (C.mark_low (by omega))

theorem mark12 : C.mark 1 = C.s ∧ C.mark 2 = C.u := by
  have h1 : C.mark 1 = C.s := rfl
  have a11 : J 1 1 = 2 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have u := C.mark_shift (n:=1) (i:=1) (by decide) (by rw [a11]; exact C.earlier (by decide))
  rw [a11] at u
  exact ⟨h1,u.symm⟩

theorem mark4 : bar (F 1) C.u = C.mark 4 := by
  have a12 : J 1 2 = 4 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have u := C.mark_shift (n:=1) (i:=2) (by decide) (by rw [a12]; exact C.earlier (by decide))
  rwa [C.mark12.2,a12] at u

theorem jBuffer : J 1 8 + 2 < C.m := by
  have h := C.locate.2.2.2
  have r := (act_mono Q5Bounds.tables C.m 1 (by decide : 10 ≤ 16)).trans_lt h
  have l := (act_mono Q5Bounds.tables C.m 1 (by decide : 9 ≤ 10)).trans_lt r
  have t := act_strict_below_cap Q5Bounds.tables C.m 1 8 9 (by decide) l
  have q := act_strict_below_cap Q5Bounds.tables C.m 1 9 10 (by decide) r
  omega

theorem kBuffer : 0 < C.K ∧ C.K + 2 < C.m := by
  have h := (C.LT (C.earlier (by decide : 0 ≤ 17)).le ((C.cmp (by decide : 0 < 4)
    (by decide)).trans (C.sm (by decide : 4 < 17) |>.trans C.ptMu)))
  refine ⟨h,?_⟩
  exact (Nat.add_le_add_right (act_mono _ _ _ (by decide : 4 ≤ 8)) 2).trans_lt C.jBuffer

theorem markK : bar (F 1) (bar (F 1) C.u) = C.mark C.K := by
  rw [C.mark4]
  exact C.mark_shift (n:=1) (i:=4) (by decide) (Nat.lt_of_succ_lt C.kBuffer.2)

theorem markCutoff (tk : t ≤ C.m) :
    δ t < bar (F 1) (bar (F 1) C.u) ↔ t ≤ C.K := by
  rw [C.markK]
  exact C.mark_interval C.kBuffer.2 C.kBuffer.1 tk

local notation "D" => (((3:Nat) ⋆ 2) ⋆ 3)
local notation "W" => (D ⋆ 2)
local notation "Q" => (D ⋆ 3)
local notation "Z" => (Q ⋆ 1)

theorem markBridge :
    bar (F W) (C.mark C.K) = C.mark (J 1 8) ∧
    bar (F Q) (C.mark C.K) = C.mark (J 1 8) ∧
    bar (F Z) (C.mark C.K) = C.mark (J D 3) ∧
    bar (F Z) (C.mark (J D 3)) = C.mark (J 1 8) := by
  have h := (hinge («F»:=Q5Bounds.tables) C.h17.le).2.2
  obtain ⟨_,_,_,k,_,_,_,t,u⟩ := crossRows («F»:=Q5Bounds.tables) C.h17.le
  have a := (stepFour («F»:=Q5Bounds.tables) C.h17.le).2.2.2
  have b := (act_mono Q5Bounds.tables C.m D (by decide : 3 ≤ 4)).trans_eq a
  have c := (le_act Q5Bounds.tables C.m 1 7 (C.earlier (by decide)).le).trans_lt C.hingeThree
  have l := Nat.lt_of_succ_lt C.jBuffer
  change J W C.K = _ at h
  change J Q C.K = _ at k
  change J Z C.K = _ at t
  have one (r : Nat) (g : J r C.K = J 1 8) :
      bar (F r) (C.mark C.K) = C.mark (J 1 8) :=
    (C.mark_shift (n:=r) C.kBuffer.1 (by rwa [g])).trans (congrArg C.mark g)
  have buf : J D 3 + 1 < C.m := (Nat.succ_le_succ b).trans_lt l
  exact ⟨one W h,one Q k,
    (C.mark_shift (n:=Z) C.kBuffer.1 (by rwa [t])).trans (congrArg C.mark t),
    (C.mark_shift (n:=Z) (show 0 < J D 3 by omega) (by rwa [u])).trans (congrArg C.mark u)⟩

#print axioms markCutoff
#print axioms markBridge

end Chart
end ThreeHuge.Tree
