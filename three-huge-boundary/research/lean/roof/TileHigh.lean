import FiveBarrier
import HingeGap
import StripWide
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

/-- The input 14(s) is still below point 8. -/
theorem tile15 : (F 14).act C.s < δ 8 ∧ (F 15).act ((F 14).act C.s) = j C.v :=
  ⟨C.s14ju.trans ((C.move 1 C.u3 (C.smallJ (by decide))).trans_eq C.v1_3),
    (C.next 14 C.s).trans C.jvEq.symm⟩

theorem tileHead {z : Nat} (sz : σ z = 3) :
    σ (1 ⋆ z) = 8 ∧ δ N16 ≤ (F (1 ⋆ z)).act (j C.v) := by
  have p := (C.good 1).op_act (C.good z) C.v
  rw [C.mul] at p
  have low : J 1 3 = 8 := C.low17 (by decide) (by decide) (by decide +kernel) (by decide)
  exact ⟨by rw [signature_mul,sz,low],
    (C.read 1 16).symm.trans_le (((C.good 1).mon (C.threeThird sz)).trans_eq p.symm)⟩

theorem tile15high {z : Nat} (sz : σ z = 3) :
    N16 ≤ J ((1 ⋆ z) ⋆ 15) 8 := by
  obtain ⟨s,b⟩ := C.tileHead sz
  have u := C.tile15
  have eq := (C.good (1 ⋆ z)).op_act (C.good 15) ((F 14).act C.s)
  have lo : (F 14).act C.s < (F (1 ⋆ z)).crit := by rw [C.at_signature,s];exact u.1
  rw [u.2,(C.good _).fix_below lo,C.mul] at eq
  have t := (b.trans_eq eq.symm).trans ((C.good _).mon u.1.le)
  rw [C.read] at t
  by_contra! h
  exact (C.strict h (act_le ..)).not_ge t

/-- A second comparison used at the last fifteen positions. -/
theorem tileTwelve : S7 < (F (1 ⋆ 12)).act (δ 16) := by
  have e : (F (2 ⋆ 3)).act (δ 3) = δ 7 := by
    have u : cut (δ 8) ((F 2).op (F 3)) = cut (δ 8) (F 15) :=
      C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
    have a : (F 15).act (δ 3) = δ 7 := by
      rw [C.read,C.low17 (i:=15) (k:=3) (y:=7) (by decide) (by decide) (by decide +kernel) (by decide)]
    rw [←C.mul]
    exact (dom_comp ((C.good _).prod (C.good _)) (C.good _) u
      (a.trans_lt (C.cmp (by decide) (by decide)))).trans a
  have bv : δ 7 < B C.v := by
    have h := (C.good 2).op_act (C.good 3) C.s
    rw [C.mul] at h
    have g : (F (2 ⋆ 3)).act C.w = B C.v := h
    by_cases k : B C.v < ⊤
    · exact e.symm.trans_lt ((C.move _ C.threeW (g.trans_lt k)).trans_eq g)
    · exact (C.below _ (by decide : 7 ≤ 17)).trans_le (le_of_not_gt k)
  have tw : (F T).act C.w = B C.w := by
    have h := (C.good 2).op_act (C.good 2) C.s
    have eq : 2 ⋆ 2 = T := by
      have q : 1 ⋆ 1 = 2 := C.atOne (by decide : 1 ≤ 31)
      exact (congrArg₂ (Q5Bounds.tables C.m).mul q.symm q.symm).trans
        (((Q5Bounds.tables C.m).mul_distrib 1 1 1).symm.trans
        (congrArg ((Q5Bounds.tables C.m).mul 1) q))
    rw [C.mul,eq] at h
    exact h
  have e7 : δ 7 < (F 12).act C.w := by
    by_contra! small
    have r := dom_comp ((C.good _).prod (C.good _)) (C.good _) C.p1_2
      (small.trans_lt (C.cmp (by decide) (by decide)))
    rw [C.mul,tw] at r
    exact (bv.trans_le ((C.good 2).mon C.vw.le)).not_ge (r.trans_le small)
  have f : j (δ 7) < j ((F 12).act C.w) := by
    by_cases k : j ((F 12).act C.w) < ⊤
    · exact C.move 1 e7 k
    · exact (C.smallJ (by decide)).trans_le (le_of_not_gt k)
  have r := (C.good 1).op_act (C.good 12) C.w
  rw [C.mul] at r
  exact (C.read 1 7).symm.trans_lt ((f.trans_eq r.symm).trans_le ((C.good _).mon C.jwAt16))

end Chart
end ThreeHuge.Tree
