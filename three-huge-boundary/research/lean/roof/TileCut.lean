import TileConsecutive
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

local notation "N16" => J 1 16
open Q5Bounds.FiniteTable.LowProducts

theorem tileLimit : bar (F 240) (δ 8) = j C.v := by
  have live := (C.move 1 C.vw C.jwLive).trans_le C.jwAt16
  have l := C.tile15
  have h := C.bt 14 (C.v14_1.trans_lt (C.below _ (by decide)))
    (l.1.trans (C.below _ (by decide)) : (F 14).act (bar (F 1) (δ 1)) < ⊤)
  rw [C.v14_1] at h
  have g := C.transfer 15 15 (C.v15_4.trans_lt (C.below _ (by decide)))
    (by rw [h]; exact l.2.trans_lt (live.trans (C.below _ (by decide))))
  rw [C.v15_4,h] at g
  have b := g.trans l.2
  refine Eq.trans ?_ b
  have eq : cut (δ 16) ((F 15).op (F 15)) = cut (δ 16) (F 240) :=
    C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
  apply bar_eq
  intro y below
  exact dom_comp (C.good 240) ((C.good 15).prod (C.good 15)) eq.symm
    ((((bar_sup _ _).bound _ below).trans_eq b).trans_lt live)

/-- Below the new critical image, the entire row at offset 240 stays
below the cost of any of the preceding 239 offsets at input 8. -/
theorem tileBelow {a b i : Nat} (s : σ a = 8) (l : 0 < i) (h : i < 240)
    (cap : J (a+i) 8 < C.m) (small : b+1 < J a 8) :
    J (a+240) b < J (a+i) 8 := by
  have price := C.firstPrice s l h
  have live := price.trans_lt (C.live cap)
  have e8 := C.move a (show δ 8 < j C.v from (C.cmp (by decide : 8 < 15) (by decide)).trans C.jv15) live
  have g := C.transfer a 240 (e8.trans live) (by rw [C.tileLimit];exact live)
  rw [C.mul,C.tileLimit,C.read] at g
  have h1 := C.strict small (act_le ..)
  have h0 := C.strict (Nat.lt_succ_self b) (small.le.trans (act_le ..))
  have y := ((bar_sup _ _).bound _ h1).trans_eq g
  have low : (F (a ⋆ 240)).act (δ b) < (F a).act (j C.v) :=
    (C.move _ h0 (y.trans_lt live)).trans_le y
  rw [C.read] at low
  have k := C.LT (act_le ..) (low.trans_le price)
  have bound (n : Nat) (blo : 0 < n) (bhi : n < 240) :
      J (a ⋆ 240) b + 1 ≤ J (a ⋆ n) (σ a) := by
    rw [s]
    exact C.LT (act_le ..) (low.trans_le (C.beyondEntry s (C.step240 blo bhi)))
  have t := C.consecutive bound (by decide : 0 < 240) le_rfl
  exact (congruent_read Q5Bounds.tables C.m (congruent_symm t)
    (Nat.lt_succ_self (J (a ⋆ 240) b))).symm.trans_lt k

end Chart
end ThreeHuge.Tree
