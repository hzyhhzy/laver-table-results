import StripBlock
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


local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul
local notation "H" => (J 1 15)
local notation "f" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m

theorem thirtytwo_high : H < J 32 8 := by
  have e := act_application Q5Bounds.tables C.m 16 16 6
  rw [C.low17 (i:=16) (k:=6) (y:=8) (by decide)
    (by decide) (by decide +kernel) (by decide)] at e
  exact congruent_action_ge _ _ (congruent_symm (C.translate16
    (by decide : 1 ≤ 16) le_rfl)) (C.sixteen_high.trans_eq e.symm)

theorem dyad {i : Nat} (hi : i = 16 ∨ i = 32) {r : Nat}
    (small : 17 ≤ r) (top : r ≤ H+1) (k : Nat) :
    r ≤ J i k ↔ 8 ≤ k := by
  have a :  H < J i 8 ∧ f i 7 < 17 := by
    rcases hi with rfl|rfl
    · exact ⟨C.sixteen_high,C.sixteen_low.trans_lt (by decide)⟩
    · exact ⟨C.thirtytwo_high,
        (C.low17 (i:=32) (k:=7) (y:=10) (by decide)
          (by decide) (by decide +kernel) (by decide)).trans_lt (by decide)⟩
  exact ⟨fun h => le_of_not_gt fun l =>
      ((h.trans (act_mono Q5Bounds.tables C.m i (Nat.le_of_lt_succ l))).not_gt
        (a.2.trans_le small)),
    fun h => top.trans (a.1.trans_le (act_mono _ _ _ h))⟩

theorem blockGap {i : Nat} (lo : 16 ≤ i) (hi : i ≤ 32) (k : Nat) :
    J i k < 17 ∨ H < J i k := by
  have eq : 17 ≤ J i k ↔ H + 1 ≤ J i k := by
    rcases eq_or_lt_of_le lo with l|l
    · exact (C.dyad (Or.inl l.symm) le_rfl C.low16cut k).trans
        (C.dyad (Or.inl l.symm) C.low16cut le_rfl k).symm
    rcases eq_or_lt_of_le hi with h|h
    · exact (C.dyad (Or.inr h) le_rfl C.low16cut k).trans
        (C.dyad (Or.inr h) C.low16cut le_rfl k).symm
    have a : 1 ≤ i-16 := by omega
    have b : i-16 ≤ 15 := by omega
    have e := (C.shiftPeriod a b le_rfl C.low16cut k).trans
        (C.shiftPeriod a b C.low16cut le_rfl k).symm
    rwa [show 16 + (i-16) = i by omega] at e
  exact (lt_or_ge (J i k) 17).imp_right eq.mp

theorem allStrips {i : Nat} (lo : 6 ≤ i) (hi : i ≤ 32) (k : Nat) :
    J i k < C.K ∨ H < J i k := by
  rcases le_total i 16 with h|h
  · exact C.strips lo h k
  · exact (C.blockGap h hi k).imp_left fun t => t.trans_le (C.lt_mu.trans C.hmu.le)

#print axioms allStrips

end Chart
end ThreeHuge.Tree
