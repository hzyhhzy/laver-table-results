import Rich.Points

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

theorem id13 {i : O} (e : i < δ 2) : (F 13).act i = j (B i) := by
  have g := C.next 12 i
  rw [(C.good 12).fix_below (e.trans_eq C.c12.symm)] at g
  have r := C.move 13 e (C.v13_2.trans_lt (C.below _ (by decide)))
  have l : (F 12).act (j i) < δ 16 := g.symm.trans_lt (r.trans_eq C.v13_2)
  rw [g,← dom_comp ((C.good 1).prod (C.good 2)) (C.good 12) C.p1_2 l]
  exact (C.good 1).op_act (C.good 2) i

theorem ordJS : Limit (j C.s) := C.ordS.map (C.rich 1) (C.good 1) C.jsLive

theorem barJS : bar (F 1) (j C.s) < δ 16 := by
  have e := bar_comp (C.good 1) (C.good 2) C.ord2
    (C.v2_2.trans_lt (C.below _ (by decide))) (c:=F 13) (fun _ => C.id13)
  rw [C.barB] at e
  have h := (C.rich 13).gap (C.good 13) (C.rich 4) (C.good 4) C.c4.symm
    ((C.cmp (by decide) (by decide)).trans_eq C.v13_2.symm)
    (by rw [C.v4_2]; exact C.before 13 (C.cmp (by decide) (by decide)) (C.v13_4.trans_lt C.muLive))
  exact e.symm.trans_lt (h.trans_eq C.v13_2)

theorem barRD : bar (F 3) C.d < j (δ 16) := by
  have l := C.move 1 C.barJS (C.smallJ (by decide))
  have r := (C.square _).trans_lt l
  have k := C.bt 2 (C.Bj C.s |>.trans_lt C.dLive) (r.trans (C.smallJ (by decide)))
  rw [C.Bj C.s] at k
  exact k.trans_lt r

theorem Ud : U C.d < j (δ 16) := by
  have e : U C.d = R (j C.w) := (congrArg U C.rwD.symm).trans (C.next 3 C.w)
  exact e.trans_lt (((bar_sup _ _).bound _ C.jwD).trans_lt C.barRD)

theorem Vsd : C.d < V C.s := by
  have g := C.bt 5 (C.v5_1.trans_lt (C.below _ (by decide)))
    (C.before 5 C.sHigh (C.v52K.trans C.ptK))
  rw [C.v5_1] at g
  have l := (C.good 6).lt_bar C.ord3 (C.cmp (by decide) (by decide) : δ 2 < δ 3)
    (C.v63K.trans C.ptK)
  exact C.dMu.trans (C.mu62.trans (l.trans_eq g))

theorem Vs : V C.s = U (j C.s) := by
  have h := C.next 4 C.s
  rwa [(C.good 4).fix_below (C.sHigh.trans_eq C.c4.symm)] at h

theorem Vd : V C.d < j (δ 16) := by
  have e : V (V C.s) = U C.d := (congrArg V C.Vs).trans (C.next 4 (j C.s))
  exact ((C.good 5).mon C.Vsd.le).trans_lt (e.trans_lt C.Ud)

theorem VdLive : V C.d < ⊤ := C.Vd.trans (C.smallJ (by decide))
theorem VsLive : V C.s < ⊤ := C.before 5 C.sHigh (C.v52K.trans C.ptK)
theorem VjsLive : V (j C.s) < ⊤ := by
  have k : j C.s ≤ C.d := (C.good 1).rise _
  exact C.atLive _ k C.VdLive
end Chart

end ThreeHuge.Tree
