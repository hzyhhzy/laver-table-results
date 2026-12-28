import LowConclusion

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
namespace LowChart
variable (C : LowChart O)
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

theorem v15_1 : (F 15).act (δ 1) = δ 5 := by
  rw [C.read,C.low17 (i:=15) (k:=1) (y:=5) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v15_2 : (F 15).act (δ 2) = δ 6 := by
  rw [C.read,C.low17 (i:=15) (k:=2) (y:=6) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v14_1 : (F 14).act (δ 1) = δ 4 := by
  rw [C.read,C.low17 (i:=14) (k:=1) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem barB1 : bar (F 2) (δ 1) = δ 1 := by
  have e (i) (h : i < δ 1) : B i = i := (C.good 2).fix_below (h.trans_eq C.c2.symm)
  apply SupAt.eq
  constructor
  · intro i hi; exact (e i hi).trans_le hi.le
  · intro i hi
    obtain ⟨w,l,r⟩ := C.ord1 _ hi
    exact ⟨w,r,l.trans_eq (e w r).symm⟩

theorem barju5 : bar (F 1) C.u < δ 5 := by
  have eq := (C.good 1).bars (C.good 3) C.ord1
    (C.v1_1.trans_lt (C.below _ (by decide))) (C.v3_1.trans_lt (C.below _ (by decide)))
  rw [C.uR] at eq
  have p : bar ((F 1).op (F 3)) C.s = bar (F 14) C.s := by
    apply bar_eq
    intro i li
    have cut := C.sHigh.trans (C.cmp (by decide) (by decide) : δ 2 < δ 4)
    have t := (C.move 14 (li.trans cut) (C.v14_4.trans_lt (C.below _ (by decide)))).trans_eq C.v14_4
    exact dom_comp ((C.good 1).prod (C.good 3)) (C.good 14) C.p1_3 t
  have e : bar (F 14) (δ 1) = δ 1 := by
    have y : bar (F 14) (δ 1) = bar (F 2) (δ 1) := by
      apply bar_eq
      intro i hi
      rw [(C.good 14).fix_below (hi.trans_eq C.c14.symm),
        (C.good 2).fix_below (hi.trans_eq C.c2.symm)]
    exact y.trans C.barB1
  have v := (C.good 14).bars (C.good 1) C.ord1
    (C.v14_1.trans_lt (C.below _ (by decide))) (C.v1_1.trans_lt (C.below _ (by decide)))
  rw [C.plus,e] at v
  have d := (C.rich 15).gap (C.good 15) (C.rich 2) (C.good 2) C.c2.symm
    ((C.cmp (by decide) (by decide)).trans_eq C.v15_1.symm)
    (by rw [C.v2_1]; exact C.before 15 (C.cmp (by decide) (by decide)) (C.v15_4.trans_lt (C.below _ (by decide))))
  exact eq.symm.trans_lt (p.trans_lt (v.symm.trans_lt (d.trans_eq C.v15_1)))


def stage5 := bar (F 1) C.u
def stage6 := B C.u
def stage7 := bar (F 2) (bar (F 3) C.s)
def stage8 := j C.u

theorem ordU : Limit C.u := C.ordS.image (C.good _) C.jsLive

theorem twoU : δ 2 < C.u := C.v1_1.symm.trans_lt
  ((C.good 1).lt_bar C.ordS C.sLow C.jsLive)

theorem stage5lo : δ 4 < C.stage5 :=
  C.v1_2.symm.trans_lt ((C.good 1).lt_bar C.ordU C.twoU C.juLive)

theorem stage6hi : C.stage6 < δ 6 :=
  (C.move 2 C.u3 (C.v2_3.trans_lt (C.below _ (by decide)))).trans_eq C.v2_3

theorem stage6eq : C.stage6 = bar (F 3) C.w := by
  exact (C.bt 2 C.wLive (C.stage6hi.trans (C.below _ (by decide)))).symm

theorem stage6lo : δ 5 < C.stage6 :=
  C.v3_3.symm.trans_lt ((C.good 3).lt_bar
    (C.ordS.map (C.rich 2) (C.good 2) C.wLive)
    C.threeW (C.before 3 C.w4 (C.v3_4.trans_lt C.ptK)) |>.trans_eq C.stage6eq.symm)

theorem stage7eq : C.stage7 = bar (F 15) C.u := by
  have e := (C.good 2).bars (C.good 3) C.ordS C.wLive (C.vw.trans C.wLive)
  have ee : bar (F 2) C.s = C.u := by
    have r := (C.good 1).bars (C.good 1) C.ord1 (C.smallJ (by decide)) (C.smallJ (by decide))
    rw [C.plus] at r
    exact r
  rw [ee] at e
  have p : cut (δ 8) ((F 2).op (F 3)) = cut (δ 8) (F 15) :=
    C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
  apply e.symm.trans
  apply bar_eq
  intro i l
  exact dom_comp ((C.good 2).prod (C.good 3)) (C.good 15) p
    ((C.move 15 ((l.trans C.u3).trans (C.cmp (by decide) (by decide)))
      (C.v15_4.trans_lt (C.below _ (by decide)))).trans_eq C.v15_4)

theorem stage7lo : δ 6 < C.stage7 := by
  rw [C.stage7eq]
  have w := C.before 15 C.u3 (C.v15_3.trans_lt (C.below _ (by decide)))
  exact C.v15_2.symm.trans_lt ((C.good 15).lt_bar C.ordU C.twoU w)

theorem stage7hi : C.stage7 < δ 7 := by
  rw [C.stage7eq]
  apply lt_of_le_of_lt _ ((C.move 15 C.u3
    (C.v15_3.trans_lt (C.below _ (by decide)))).trans_eq C.v15_3)
  exact bar_le fun _ l => (C.good 15).mon l.le

theorem fiveEight :
    δ 4 < C.stage5 ∧ C.stage5 < δ 5 ∧ δ 5 < C.stage6 ∧ C.stage6 < δ 6 ∧
    δ 6 < C.stage7 ∧ C.stage7 < δ 7 ∧ δ 7 < C.stage8 ∧ C.stage8 < δ 8 :=
  ⟨C.stage5lo,C.barju5,C.stage6lo,C.stage6hi,C.stage7lo,C.stage7hi,C.ju7,C.ju8⟩

theorem reach {i : Nat} {t : O} (l : δ i ≤ t) (u : j t < ⊤) :
    ∀ k : Nat, k ≤ i → ∃ m, Q5Bounds.ThirdBarrier.FirstAt 1 (2^(k+1)) m := by
  have a := (C.good 1).mon l |>.trans_lt u
  rw [C.read] at a
  intro k e
  apply Exists.intro
  apply Q5Bounds.ThirdBarrier.cross_action
  exact (act_mono Q5Bounds.tables _ 1 e).trans_lt
    ((act_le ..).lt_of_ne fun v => by rw [v,C.cap] at a; exact lt_irrefl _ a)

theorem q6 (live : j C.stage6 < ⊤) :
    ∃ m, Q5Bounds.ThirdBarrier.FirstAt 1 (2^6) m :=
  C.reach C.stage6lo.le live 5 le_rfl

theorem q7 (live : j C.stage7 < ⊤) :
    ∃ m, Q5Bounds.ThirdBarrier.FirstAt 1 (2^7) m :=
  C.reach C.stage7lo.le live 6 le_rfl

#print axioms fiveEight
#print axioms q6
#print axioms q7

end LowChart
end ThreeHuge.Tree
