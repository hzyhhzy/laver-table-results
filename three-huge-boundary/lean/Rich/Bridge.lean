import Rich.Upper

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

theorem Uu : U C.u = bar (F 7) (δ 1) := by
  have e : U (δ 1) = δ 1 := (C.good 4).fix_below
    ((C.cmp (by decide) (by decide)).trans_eq C.c4.symm)
  have k := C.transfer 4 3 (e.trans_lt (C.below _ (by decide)))
    (by rw [C.uR]; exact C.before 4 C.u3 (C.v4_3.trans_lt (C.below _ (by decide))))
  rw [e,C.uR] at k
  apply k.symm.trans
  apply bar_eq
  intro i hi
  have p : cut (δ 4) ((F 4).op (F 3)) = cut (δ 4) (F 7) :=
    C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
  exact dom_comp ((C.good _).prod (C.good _)) (C.good _) p
    ((C.move 7 hi (C.v7_1.trans_lt (C.below _ (by decide)))).trans_eq C.v7_1)

theorem barB1 : bar (F 2) (δ 1) = δ 1 := by
  have e (i) (h : i < δ 1) : B i = i := (C.good 2).fix_below (h.trans_eq C.c2.symm)
  apply SupAt.eq
  constructor
  · intro i hi; exact (e i hi).trans_le hi.le
  · intro i hi
    obtain ⟨w,l,r⟩ := C.ord1 _ hi
    exact ⟨w,r,l.trans_eq (e w r).symm⟩

/-- A finite critical point separates the two suprema. This replaces
an appeal to the cofinality of u and continuity at u. -/
theorem UuW : U C.u < C.w := by
  have eq1 := (C.good 2).bars (C.good 7) C.ord1
    (C.v2_1.trans_lt (C.below _ (by decide))) (C.v7_1.trans_lt (C.below _ (by decide)))
  rw [C.barB1,← C.Uu] at eq1
  have eq2 := (C.good 2).bars (C.good 3) C.ord2
    (C.v2_2.trans_lt (C.below _ (by decide))) (C.v3_2.trans_lt (C.below _ (by decide)))
  rw [C.barB,C.barR] at eq2
  have v1 : ((F 2).op (F 7)).act (δ 1) = δ 7 :=
    (dom_comp ((C.good _).prod (C.good _)) (C.good _) C.p2_7
      (C.v130879_1.trans_lt (C.cmp (by decide) (by decide)))).trans C.v130879_1
  have v2 : ((F 2).op (F 3)).act (δ 3) = δ 7 :=
    (dom_comp ((C.good _).prod (C.good _)) (C.good _) C.p2_3
      (C.v130831_3.trans_lt (C.cmp (by decide) (by decide)))).trans C.v130831_3
  have g := (C.good 2).prod (C.good 3)
  have cap : ((F 2).op (F 3)).act (j C.s) < ⊤ := by
    apply (g.mon (C.js4.trans_eq C.v2_2.symm).le).trans_lt
    rw [(C.good 2).op_act (C.good 3),C.v3_2,C.v2_4]
    exact C.ptK
  have a := eq1.symm.trans_le
    ((((C.good 2).prod (C.good 7)).bar_le_act _).trans_eq v1)
  have b := v2.symm.trans_lt ((g.lt_bar C.ordJS (C.threeW.trans C.wjs) cap).trans_eq eq2)
  exact lt_of_not_ge fun h => (a.trans_lt b).not_ge (bar_mono _ h)

theorem juLive : j C.u < ⊤ := C.before 1 C.u3 (C.smallJ (by decide))

theorem Rv : R C.v ≤ j C.u := by
  have g := C.bt 2 C.wLive ((C.square C.u).trans_lt C.juLive : B (bar (F 1) C.s) < ⊤)
  exact ((bar_sup (F 3) _).bound _ C.vw).trans (g.trans_le (C.square C.u))

theorem Bw : B C.w ≤ j C.v := by
  have g := C.bt 1 C.jsLive (C.juLive : j (bar (F 1) C.s) < ⊤)
  exact ((bar_sup (F 2) _).bound _ C.wjs).trans
    (g.trans_le ((C.good 1).mon (C.u3.trans C.threeV).le))

theorem jjw : j (j C.w) ≤ V (j C.s) := by
  calc
    j (j C.w) = R (B C.w) := (C.Rb _).symm
    _ ≤ R (j C.v) := (C.good 3).mon C.Bw
    _ = U (R C.v) := (C.next 3 _).symm
    _ ≤ U (j C.u) := (C.good 4).mon C.Rv
    _ = V (U C.u) := (C.next 4 _).symm
    _ ≤ V (j C.s) := (C.good 5).mon (C.UuW.trans C.wjs).le

theorem jjwLive : j (j C.w) < ⊤ := C.jjw.trans_lt C.VjsLive
theorem jwLive : j C.w < ⊤ := C.jwD.trans C.dLive

theorem upper : P (j (δ 8)) < j (δ 16) := by
  have l := C.v1_3.symm.trans_lt (C.move 1 C.threeW C.jwLive)
  have r := (C.move 1 l C.jjwLive).trans_le C.jjw
  exact ((C.good 6).mon r.le).trans_lt ((C.next 5 (j C.s)).trans_lt C.Vd)
end Chart

end ThreeHuge.Tree
