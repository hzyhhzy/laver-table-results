import StripCut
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


/-- The same missing interval of j serves seven consecutive transitions. -/
def Cell (x : O) : Prop := bar (F 1) C.s2 < x ∧ x < j C.s2

theorem cellA {x : O} (lo : A ≤ x) (hi : x < j C.s2) : C.Cell x :=
  ⟨C.bar2sA.trans_le lo,hi⟩

theorem s2Low : δ 2 < C.s2 := C.jsLow.trans C.jsHigh

theorem cell6 : C.Cell (P C.s2) :=
  C.cellA (C.mu62.le.trans ((C.good _).mon C.s2Low.le)) C.p2s

theorem atLow2 {i : Nat} (lo : C.s2 < (F i).act (δ 2))
    (v : (F i).act (δ 2) < ⊤) (h : (F i).act C.s2 < j C.s2) :
    (F (i+1)).act C.s2 < j C.s2 := by
  have t := C.bt i v (h.trans (C.j2s.trans C.ptK))
  exact ((bar_sup _ _).bound _ lo).trans_lt (t.trans_lt h)

theorem fourA : δ 4 < A := C.sm (by decide)
theorem leA : C.s2 < A := C.s2High.trans C.fourA
theorem four7 : Y (δ 4) < j C.s2 := by
  have l := C.fourA.trans C.mu62
  have h := C.bt 6 (C.v62_63.trans (C.v63K.trans C.ptK))
    (C.p2s.trans (C.j2s.trans C.ptK))
  exact ((bar_sup _ _).bound _ l).trans_lt (h.trans_lt C.p2s)

theorem cell7 : C.Cell (Y C.s2) :=
  C.cellA ((C.v7_2.ge).trans ((C.good _).mon C.s2Low.le))
    (((C.good _).mon C.s2High.le).trans_lt C.four7)

theorem cell8 : C.Cell ((F 8).act C.s2) :=
  ⟨C.bar2s.trans_lt (C.up9.trans C.up8),
    (((C.good 8).mon C.s2High.le).trans_eq C.v8_4).trans_lt (C.vsA.trans C.vs2s)⟩

theorem cell9 : C.Cell ((F 9).act C.s2) := by
  have l : (F 9).act (δ 4) = (F 8).act (δ 8) := by
    simpa only [C.v8_3,C.v1_3] using C.next 8 (δ 3)
  have t : (F 8).act A = Y (δ 4) := by
    simpa only [C.v7_2,C.v1_2] using C.next 7 (δ 2)
  exact C.cellA (C.v9_2.ge.trans ((C.good 9).mon C.s2Low.le))
    ((((C.good 9).mon C.s2High.le).trans_eq l).trans_lt
      (((C.good 8).mon (C.sm (by decide : 8 < 17)).le).trans_lt (t.trans_lt C.four7)))

theorem cell10 : C.Cell ((F 10).act C.s2) :=
  C.cellA (C.v10_2.ge.trans ((C.good 10).mon C.s2Low.le))
    (C.atLow2 (C.leA.trans_eq C.v9_2.symm) (C.v9_2.trans_lt C.muLive) C.cell9.2)

theorem cell11 : C.Cell ((F 11).act C.s2) :=
  C.cellA (C.v11_2.ge.trans ((C.good 11).mon C.s2Low.le))
    (C.atLow2 (C.leA.trans_eq C.v10_2.symm) (C.v10_2.trans_lt C.muLive) C.cell10.2)

theorem cellStep {i : Nat} {z : O} (h : C.Strip i z)
    (cell : C.Cell z) (live : (F i).act C.s2 < ⊤) :
    C.Strip (i+1) ((F i).act C.s2) :=
  C.stripStep h cell.1 cell.2.le live

theorem core7 : C.Strip 7 ((F 6).act C.s2) :=
  C.cellStep C.core6 (C.cellA C.vsA.le C.vs2s) (C.cell6.2.trans (C.j2s.trans C.ptK))

theorem core8 : C.Strip 8 ((F 7).act C.s2) :=
  C.cellStep C.core7 C.cell6 (C.cell7.2.trans (C.j2s.trans C.ptK))

theorem core9 : C.Strip 9 ((F 8).act C.s2) :=
  C.cellStep C.core8 C.cell7 (C.cell8.2.trans (C.j2s.trans C.ptK))

theorem core10 : C.Strip 10 ((F 9).act C.s2) :=
  C.cellStep C.core9 C.cell8 (C.cell9.2.trans (C.j2s.trans C.ptK))

theorem core11 : C.Strip 11 ((F 10).act C.s2) :=
  C.cellStep C.core10 C.cell9 (C.cell10.2.trans (C.j2s.trans C.ptK))

theorem core12 : C.Strip 12 ((F 11).act C.s2) :=
  C.cellStep C.core11 C.cell10 (C.cell11.2.trans (C.j2s.trans C.ptK))

theorem core13 : C.Strip 13 ((F 12).act C.s2) :=
  C.cellStep C.core12 C.cell11 (C.before 12 C.s2High (C.v12_4.trans_lt C.muLive))

end Chart
end ThreeHuge.Tree
