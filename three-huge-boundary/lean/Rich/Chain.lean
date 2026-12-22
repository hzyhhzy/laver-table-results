import Rich.Bridge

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

theorem up12 : δ 16 < (F 12).act C.s2 := by
  have h := C.bt 12 (C.v12_2.trans_lt (C.below _ (by decide)))
    (C.before 12 C.s2High (C.v12_4.trans_lt C.muLive))
  rw [C.v12_2] at h
  exact C.v13_2.symm.trans_lt (((C.good 13).lt_bar C.ord4
    (C.cmp (by decide) (by decide)) (C.v13_4.trans_lt C.muLive)).trans_eq h)

theorem up11 : (F 12).act C.s2 < (F 11).act C.s := by
  have h := C.bt 11 (C.v11_1.trans_lt (C.below _ (by decide)))
    (C.before 11 C.sHigh (C.v11_2.trans_lt C.muLive))
  rw [C.v11_1] at h
  exact ((C.good _).lt_bar C.ord4 C.s2High (C.v12_4.trans_lt C.muLive)).trans_eq h

theorem d16 : δ 16 < C.d := C.up12.trans (C.up11.trans_eq C.d11.symm)

theorem up10 : (F 11).act C.s < (F 10).act C.s := by
  have h := C.bt 10 (C.v10_1.trans_lt (C.below _ (by decide)))
    (C.before 10 C.sHigh (C.v10_2.trans_lt C.muLive))
  rw [C.v10_1] at h
  exact ((C.good _).lt_bar C.ord2 C.sHigh (C.v11_2.trans_lt C.muLive)).trans_eq h

theorem up9 : (F 10).act C.s < (F 9).act C.s := by
  have h := C.bt 9 (C.v9_1.trans_lt (C.below _ (by decide)))
    (C.before 9 C.sHigh (C.v9_2.trans_lt C.muLive))
  rw [C.v9_1] at h
  exact ((C.good _).lt_bar C.ord2 C.sHigh (C.v10_2.trans_lt C.muLive)).trans_eq h

theorem up8 : (F 9).act C.s < (F 8).act C.s2 := by
  have h := C.bt 8 (C.v8_2.trans_lt (C.below _ (by decide)))
    (C.before 8 C.s2High (C.v8_4.trans_lt C.muLive))
  rw [C.v8_2] at h
  exact ((C.good _).lt_bar C.ord2 C.sHigh (C.v9_2.trans_lt C.muLive)).trans_eq h

theorem YsLive : Y C.s < ⊤ := C.before 7 C.sHigh (C.v7_2.trans_lt C.muLive)

theorem up7 : (F 8).act C.s2 < Y C.s := by
  have h := C.bt 7 (C.v7_1.trans_lt (C.below _ (by decide))) C.YsLive
  rw [C.v7_1] at h
  exact ((C.good _).lt_bar C.ord4 C.s2High (C.v8_4.trans_lt C.muLive)).trans_eq h

theorem Ys16 : δ 16 < Y C.s :=
  C.up12.trans (C.up11.trans (C.up10.trans (C.up9.trans (C.up8.trans C.up7))))

theorem Zbound : (F 8).act (δ 6) ≤ Y C.u := by
  have u := C.before 7 C.u3 (C.v73K.trans C.ptK)
  have h := C.bt 7 C.YsLive u
  have l := (C.cmp (by decide) (by decide) : δ 6 < δ 16).trans C.Ys16
  exact ((bar_sup _ _).bound _ l).trans_eq h

theorem PsLive : P C.s < ⊤ :=
  C.before 6 (C.sHigh.trans (C.cmp (by decide) (by decide))) (C.v63K.trans C.ptK)

theorem ZPs : (F 8).act (δ 6) < P C.s := by
  have h := C.bt 6 (C.v6_1.trans_lt (C.below _ (by decide))) C.PsLive
  rw [C.v6_1] at h
  exact C.Zbound.trans_lt (((C.good 7).lt_bar C.ord3 C.u3 (C.v73K.trans C.ptK)).trans_eq h)

theorem AZ : A < (F 8).act (δ 6) :=
  C.v8_4.symm.trans_lt (C.move 8 (C.cmp (by decide) (by decide)) (C.ZPs.trans C.PsLive))

theorem YZ : Y ((F 8).act (δ 6)) ≤ P C.u := by
  have h := C.bt 6 C.PsLive (C.before 6 C.u3 (C.v63K.trans C.ptK))
  exact ((bar_sup _ _).bound _ C.ZPs).trans_eq h

theorem YYYZ : Y (Y (Y ((F 8).act (δ 6)))) < j (δ 16) := by
  have h := ((C.good 1).mon C.u3.le).trans_eq C.v1_3
  calc
    _ ≤ Y (Y (P C.u)) := (C.good 7).mon ((C.good 7).mon C.YZ)
    _ = P (j (j C.u)) := (congrArg Y (C.next 6 C.u)).trans (C.next 6 _)
    _ ≤ P (j (δ 8)) := (C.good 6).mon ((C.good 1).mon h)
    _ < j (δ 16) := C.upper
end Chart

end ThreeHuge.Tree
