import Rich.Facts
import Rich.Cofinal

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

def s := bar (F 1) (δ 1)
def s2 := bar (F 1) (δ 2)
def u := bar (F 1) C.s
def v := R C.s
def w := B C.s
def d := j (j C.s)

theorem ord1 : Limit (δ 1) := by
  have g : B (F 2).crit < ⊤ := by rw [C.c2,C.v2_1]; exact C.below _ (by decide)
  have e := (C.rich 2).limit (C.good _) g
  rwa [C.c2] at e

theorem ord2 : Limit (δ 2) := by
  rw [←C.v1_1];exact C.ord1.map (C.rich _) (C.good _) (C.smallJ (by decide))

theorem ord3 : Limit (δ 3) := by
  rw [←C.v4_2]
  exact C.ord2.map (C.rich _) (C.good _) (C.v4_2.trans_lt (C.below _ (by decide)))

theorem ord4 : Limit (δ 4) := by
  rw [←C.v1_2];exact C.ord2.map (C.rich _) (C.good _) (C.smallJ (by decide))

theorem ord8 : Limit (δ 8) := by
  rw [←C.v1_3];exact C.ord3.map (C.rich _) (C.good _) (C.smallJ (by decide))

theorem ordS : Limit C.s := C.ord1.image (C.good _) (C.smallJ (by decide))

theorem sLow : δ 1 < C.s := C.v1_0.symm.trans_lt
  ((C.good _).lt_bar C.ord1 (C.cmp (by decide) (by decide)) (C.smallJ (by decide)))

theorem sHigh : C.s < δ 2 :=
  (C.rich 4).break_at (C.good _) (C.good 1)
    (by rw [C.c4,C.v4_2]; exact C.below _ (by decide))
    (C.v1_1.trans C.c4.symm) ((C.cmp (by decide) (by decide)).trans_eq C.c4.symm)
    |>.trans_eq C.c4

theorem s2High : C.s2 < δ 4 := by
  have h := (C.rich 1).gap (C.good _) (C.rich 4) (C.good _) C.c4.symm
    ((C.cmp (by decide) (by decide)).trans_eq C.v1_2.symm)
    (by rw [C.v4_2]; exact C.smallJ (by decide))
  exact h.trans_eq C.v1_2

theorem jsLow : δ 2 < j C.s :=
  C.v1_1.symm.trans_lt (C.move 1 C.sLow (C.before 1 C.sHigh (C.smallJ (by decide))))
theorem jsHigh : j C.s < C.s2 :=
  (C.good 1).lt_bar C.ord2 C.sHigh (C.smallJ (by decide))
theorem js4 : j C.s < δ 4 := C.jsHigh.trans C.s2High
theorem jsLive : j C.s < ⊤ := C.js4.trans (C.below _ (by decide))

theorem Bj (i : O) : B (j i) = j (j i) := C.next 1 i

theorem Rb (i : O) : R (B i) = j (j i) := (C.next 2 i).trans (C.Bj i)

theorem square (i : O) : B i ≤ j i := by
  have h := (C.rich 1).square (C.good _) i
  rw [C.plus] at h
  exact h

theorem square11 {i : O} (hi : i < δ 2) : j (j i) = (F 11).act i := by
  let q := (F 3).op (F 2)
  have g : Good q := (C.good _).prod (C.good _)
  have e : q.crit = δ 3 := by unfold q; rw [(C.good _).op_crit (C.good _),C.c2,C.v3_1]
  have h := g.fix_below ((hi.trans (C.cmp (by decide) (by decide))).trans_eq e.symm)
  have k := g.op_act (C.good 3) i
  rw [h] at k
  have l := C.move 11 hi (C.v11_2.trans_lt C.muLive)
  have p := dom_comp (g.prod (C.good 3)) (C.good 11) C.double_cut (l.trans_eq C.v11_2)
  exact (C.Rb i).symm.trans (((C.good 3).op_act (C.good 2) i).symm.trans
    (k.symm.trans p))

theorem d11 : C.d = (F 11).act C.s := C.square11 C.sHigh
theorem dMu : C.d < A :=
  C.d11.trans_lt ((C.move 11 C.sHigh (C.v11_2.trans_lt C.muLive)).trans_eq C.v11_2)

theorem dLive : j (j C.s) < ⊤ := C.dMu.trans C.muLive

theorem uR : bar (F 3) (δ 1) = C.u := by
  apply bar_comp (C.good 1) (C.good 1) C.ord1 (C.smallJ (by decide))
  intro i hi
  have h := C.Rb i
  rwa [(C.good 2).fix_below (hi.trans_eq C.c2.symm)] at h

theorem u3 : C.u < δ 3 := by
  rw [← C.uR]
  have g : (F 8).act (F 8).crit < ⊤ := by
    rw [C.c8,C.v8_3]; exact C.below _ (by decide)
  exact ((C.rich 8).break_at (C.good _) (C.good _) g (C.v3_1.trans C.c8.symm)
    ((C.cmp (by decide) (by decide)).trans_eq C.c8.symm)).trans_eq C.c8

theorem barB : bar (F 2) (δ 2) = j C.s := by
  have h := C.bt 1 (C.smallJ (by decide : 1 ≤ 16)) C.jsLive
  rw [C.v1_1] at h
  exact h

theorem wjs : C.w < j C.s :=
  ((C.good 2).lt_bar C.ord2 C.sHigh (C.v2_2.trans_lt (C.below _ (by decide)))).trans_eq C.barB

theorem wLive : C.w < ⊤ := C.wjs.trans C.jsLive
theorem w4 : C.w < δ 4 := C.wjs.trans C.js4
theorem barR : bar (F 3) (δ 2) = C.w := by
  have h := C.bt 2 (C.v2_1.trans_lt (C.below _ (by decide))) C.wLive
  rw [C.v2_1] at h
  exact h
theorem vw : C.v < C.w :=
  ((C.good 3).lt_bar C.ord2 C.sHigh (C.v3_2.trans_lt (C.below _ (by decide)))).trans_eq C.barR
theorem threeV : δ 3 < C.v :=
  C.v3_1.symm.trans_lt (C.move 3 C.sLow (C.vw.trans C.wLive))
theorem threeW : δ 3 < C.w := C.threeV.trans C.vw

theorem rwD : R C.w = C.d := C.Rb _
theorem jwD : j C.w < C.d := C.move 1 C.wjs C.dLive
end Chart

end ThreeHuge.Tree
