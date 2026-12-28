import WallShape
import WindowLow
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


theorem wallH : H < J 1 16 := by
  have g := C.move 1 (C.cmp (by decide : 15 < 16) (by decide)) (C.smallJ (by decide))
  rw [C.read,C.read] at g
  exact C.LT (act_le ..) g

theorem wallKm : C.K ≤ H := act_mono _ _ 1 (by decide : 4 ≤ 15)

theorem wallTransfer {x z : Nat} (u : WCase 4 x) (r : z%16=x)
    (hi : H < J (1 ⋆ x) 16) : H < J (1 ⋆ z) 16 := by
  obtain ⟨D,lo,g⟩ := wallDecompose («F»:=Q5Bounds.tables) (C.earlier (by decide : 16 ≤ 17)).le u r
  have l : 16 < σ (1 ⋆ D) := by
    rw [signature_mul]
    exact C.kTop.trans_le (act_mono _ _ 1 lo)
  have b := act_application Q5Bounds.tables C.m (1 ⋆ D) (1 ⋆ x) 16
  rw [fixes_below_signature _ _ _ _ l,←(Q5Bounds.tables C.m).mul_distrib] at b
  have e := hi.trans_le (le_act Q5Bounds.tables C.m (1 ⋆ D) _ (act_le ..))
  rw [←b] at e
  by_contra h
  have q := congruent_read Q5Bounds.tables C.m (congruent_transport Q5Bounds.tables C.m g 1)
    ((le_of_not_gt h).trans_lt C.wallH : J (1 ⋆ z) 16 < J 1 16)
  exact h (e.trans_eq q.symm)

theorem wallEarly {z x : Nat} (u : WCase 4 x) (r : z%16=x)
    (hi : 16 ≤ J x 2) : H < J (1 ⋆ z) 4 := by
  obtain ⟨D,lo,g⟩ := wallDecompose («F»:=Q5Bounds.tables) (C.earlier (by decide : 16 ≤ 17)).le u r
  have b := act_application Q5Bounds.tables C.m D x 2
  rw [fixes_below_signature _ _ _ _ ((by decide : 2<4).trans_le lo)] at b
  have z2 : 16 ≤ J z 2 := congruent_action_ge _ _ (congruent_symm g)
    ((hi.trans (le_act _ _ D _ (act_le ..))).trans_eq b.symm)
  have i : J 1 2 = 4 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have p := act_application Q5Bounds.tables C.m 1 z 2
  rw [i] at p
  exact C.wallH.trans_le ((act_mono _ _ 1 z2).trans_eq p.symm)

theorem wallBasic {z s : Nat} (e : wShape (z%16) s) :
    H < J (1 ⋆ z) 16 ∧
    (s = 1 → H < J (1 ⋆ z) 4) := by
  have h5 : 16 ≤ J 5 2 := (le_act_iff Q5Bounds.tables C.m 5 2 16 (C.earlier (by decide)).le).2
    ((wCell Q5Bounds.tables (by decide) (by decide) 4).trans (by decide +kernel))
  have h6 : 16 ≤ J 6 2 := (le_act_iff Q5Bounds.tables C.m 6 2 16 (C.earlier (by decide)).le).2
    ((wCell Q5Bounds.tables (by decide) (by decide) 4).trans (by decide +kernel))
  have h7 : 16 ≤ J 7 2 := (le_act_iff Q5Bounds.tables C.m 7 2 16 (C.earlier (by decide)).le).2
    ((wCell Q5Bounds.tables (by decide) (by decide) 4).trans (by decide +kernel))
  rcases e with ⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩
  · exact ⟨C.wallTransfer (by unfold WCase; omega) r C.E16High, by intro a; contradiction⟩
  · exact ⟨C.wallTransfer (by unfold WCase; omega) r C.F16High, by intro a; contradiction⟩
  · have t := C.wallEarly (by unfold WCase; omega) r h5
    exact ⟨t.trans_le (act_mono _ _ _ (by decide : 4 ≤ 16)), fun _ => t⟩
  · have t := C.wallEarly (by unfold WCase; omega) r h6
    exact ⟨t.trans_le (act_mono _ _ _ (by decide : 4 ≤ 16)), fun _ => t⟩
  · have t := C.wallEarly (by unfold WCase; omega) r h7
    exact ⟨t.trans_le (act_mono _ _ _ (by decide : 4 ≤ 16)), fun _ => t⟩

end Chart
end ThreeHuge.Tree
