import StripCells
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


theorem core14 : C.Strip 14 ((F 13).act (j C.s)) := by
  have l := C.barJS.trans C.up12
  have t : (F 12).act C.s2 < j (j C.s) := C.up11.trans_eq C.d11.symm
  exact C.stripStep C.core13 l t.le (C.before 13 C.js4 (C.v13_4.trans_lt C.muLive))

theorem core15 : C.Strip 15 ((F 14).act (j C.s)) := by
  have l : δ 16 < (F 13).act (j C.s) :=
    C.v13_2.symm.trans_lt (C.move 13 C.jsLow (C.before 13 C.js4 (C.v13_4.trans_lt C.muLive)))
  have u := C.bt 12 (C.v12_2.trans_lt (C.below _ (by decide)))
    (C.before 12 C.s2High (C.v12_4.trans_lt C.muLive))
  rw [C.v12_2] at u
  have t : (F 13).act (j C.s) ≤ j (j C.s) :=
    (((bar_sup _ _).bound _ C.js4).trans_eq u).trans (C.up11.trans_eq C.d11.symm).le
  exact C.stripStep C.core14 (C.barJS.trans l) t
    (C.before 14 C.js4 (C.v14_4.trans_lt (C.below _ (by decide))))

theorem strip16 (k : Nat) : J 16 k < C.K ∨ J 1 15 < J 16 k := by
  rcases le_or_gt k 7 with h|h
  · have q := C.low17 (i:=16) (k:=7) (y:=16) (by decide)
      (by decide) (by decide +kernel) (by decide)
    exact Or.inl (((act_mono Q5Bounds.tables C.m 16 h).trans_eq q).trans_lt
      ((show 16 < 17 by decide).trans_le C.lt_mu |>.trans C.hmu))
  · have l : (F 14).act (j C.s) < δ 16 :=
      (C.move 14 C.js4 (C.v14_4.trans_lt (C.below _ (by decide)))).trans_eq C.v14_4
    have hi := C.core15.high.trans_le ((C.good 15).mon (l.trans ((C.sm (by decide)).trans C.ptMu)).le)
    have eq : (F 16).act (δ 8) = (F 15).act L := by
      have r : (F 15).act (δ 4) = δ 8 := by
        rw [C.read,C.low17 (i:=15) (k:=4) (y:=8) (by decide)
          (by decide) (by decide +kernel) (by decide)]
      simpa only [r,C.v1_4] using C.next 15 (δ 4)
    rw [←eq, C.read, C.read] at hi
    exact Or.inr ((C.LT (act_le ..) hi).trans_le (act_mono _ _ _ h))

theorem strips {a : Nat} (lo : 6 ≤ a) (hi : a ≤ 16) (k : Nat) :
    J a k < C.K ∨ J 1 15 < J a k := by
  have hx : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact C.stripTable C.core6 k
  · exact C.stripTable C.core7 k
  · exact C.stripTable C.core8 k
  · exact C.stripTable C.core9 k
  · exact C.stripTable C.core10 k
  · exact C.stripTable C.core11 k
  · exact C.stripTable C.core12 k
  · exact C.stripTable C.core13 k
  · exact C.stripTable C.core14 k
  · exact C.stripTable C.core15 k
  · exact C.strip16 k

#print axioms strips

end Chart
end ThreeHuge.Tree
