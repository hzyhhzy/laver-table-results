import FiveThird
import FiveSix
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


local notation "T" => (1 ⋆ 2)
local notation "σ" => signature C.m
local notation "N7" => J 1 7
local notation "S7" => δ (J 1 7)

/-- On the test row G=(1*z)*b, a second jump as low as j(7)
forces the outer actor 1*z to fix the entire interval below K=j(4). -/
theorem activeFive {z b : Nat} (sz : σ z ≤ 3) (g : σ ((1 ⋆ z) ⋆ b) = 5)
    (bi : 8 ≤ J ((1 ⋆ z) ⋆ b) 5) :
    N7 < J ((1 ⋆ z) ⋆ b) C.K := by
  rcases lt_or_ge (σ b) 5 with small|large
  · exact C.fiveUp3 small g
  rw [signature_mul] at g
  have eq : σ b = 5 := by
    have a := le_act Q5Bounds.tables C.m (1 ⋆ z) (σ b) (signature_le ..)
    omega
  rw [eq] at g
  have s : 5 < σ (1 ⋆ z) :=
    lt_of_not_ge (fun e => g.not_gt (act_gt_input Q5Bounds.tables C.m (1 ⋆ z) _ e
      (C.earlier (by decide))))
  rw [signature_mul] at s
  have p : σ z = 3 := by
    by_contra! bad
    have f12 : J 1 2 = 4 := C.low17 (by decide) (by decide) (by decide +kernel) (by decide)
    have t := (act_mono Q5Bounds.tables C.m 1 (by omega : σ z ≤ 2)).trans_eq f12
    omega
  have sig : σ (1 ⋆ z) = 8 := by
    rw [signature_mul,p]
    exact C.low17 (by decide) (by decide) (by decide +kernel) (by decide)
  have k := act_application Q5Bounds.tables C.m (1 ⋆ z) b 5
  rw [g] at k
  have a5 : 8 ≤ J b 5 := by
    by_contra! lo
    rw [fixes_below_signature _ _ _ _ (lo.trans_eq sig.symm)] at k
    omega
  have g6 : J ((1 ⋆ z) ⋆ b) 6 = J (1 ⋆ z) (J b 6) := by
    simpa only [fixes_below_signature Q5Bounds.tables C.m (1 ⋆ z) 6
      (by omega)] using act_application Q5Bounds.tables C.m (1 ⋆ z) b 6
  have l6 : 16 ≤ J b 6 := by
    rcases lt_or_ge (J b 5) C.m with lt|hi
    · exact atFiveSix C.h17.le eq a5 lt
    · exact ((C.earlier (by decide : 16 ≤ 17)).le.trans hi).trans
        (act_mono _ _ _ (by decide : 5 ≤ 6))
  exact C.sevenCutLt.trans_le ((C.threeWide p).trans
    (((act_mono Q5Bounds.tables C.m _ l6).trans_eq g6.symm).trans
    (act_mono _ _ _ ((by decide : 6 ≤ 16).trans C.kTop.le))))

theorem activeNecessary {z b D : Nat} (g : σ ((1 ⋆ z) ⋆ b) = 5)
    (j5 : J 1 5 ≤ D) (bi : D ≤ J ((1 ⋆ z) ⋆ b) 5)
    (under : J ((1 ⋆ z) ⋆ b) D ≤ N7) :
    C.K ≤ σ (1 ⋆ z) ∧ σ b = 5 ∧ C.K ≤ J b 5 := by
  have l : C.K ≤ D := (act_mono Q5Bounds.tables C.m 1 (by decide : 4 ≤ 5)).trans j5
  have r : 4 ≤ σ z := by
    by_contra! h
    have a := C.activeFive (Nat.le_of_lt_succ h) g
      (((by decide : 8 ≤ 16).trans C.kTop.le).trans (l.trans bi))
    exact a.not_ge ((act_mono _ _ _ l).trans under)
  have f : C.K ≤ σ (1 ⋆ z) := by
    rw [signature_mul]
    exact act_mono Q5Bounds.tables C.m 1 r
  have b5 : σ b = 5 := by
    rw [signature_mul] at g
    have u := (le_act Q5Bounds.tables C.m (1 ⋆ z) _ (signature_le ..)).trans_eq g
    have h := C.kTop
    rwa [fixes_below_signature _ _ _ _ (by omega : σ b < σ (1 ⋆ z))] at g
  refine ⟨f,b5,?_⟩
  by_contra! t
  have h := C.kTop
  have c := act_application Q5Bounds.tables C.m (1 ⋆ z) b 5
  rw [fixes_below_signature _ _ _ _ (by omega : 5 < σ (1 ⋆ z)),
    fixes_below_signature _ _ _ _ (t.trans_le f)] at c
  exact t.not_ge ((l.trans bi).trans_eq c)

#print axioms activeFive
#print axioms activeNecessary
end Chart
end ThreeHuge.Tree
