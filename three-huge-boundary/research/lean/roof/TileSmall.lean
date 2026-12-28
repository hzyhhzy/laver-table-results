import TileHigh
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

theorem fourOuter {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 13) :
    ∃ x < δ 4, δ 16 ≤ (F i).act x := by
  have small : δ 16 ≤ δ 16 := le_rfl
  have va : δ 16 ≤ A := (C.sm (by decide)).le
  have vu : δ 16 ≤ U C.s2 := va.trans (C.vsA.le.trans
    (C.Vs.le.trans ((C.good 4).mon C.jsHigh.le)))
  have vr := vu.trans C.u2s.le
  have vb := vr.trans C.r2s.le
  have cells {z : O} (h : C.Cell z) : δ 16 ≤ z :=
    small.trans (C.up12.le.trans (C.up11.le.trans (C.up10.le.trans
      (C.bar2s.ge.trans h.1.le))))
  have p : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,C.s2High,vb.trans C.b2s.le⟩
  · exact ⟨_,C.s2High,vb⟩
  · exact ⟨_,C.s2High,vr⟩
  · exact ⟨_,C.s2High,vu⟩
  · exact ⟨_,C.cmp (by decide) (by decide),va.trans (C.ptMu.le.trans C.v5_3.ge)⟩
  · exact ⟨_,C.s2High,cells C.cell6⟩
  · exact ⟨_,C.s2High,cells C.cell7⟩
  · exact ⟨_,C.s2High,cells C.cell8⟩
  · exact ⟨_,C.s2High,cells C.cell9⟩
  · exact ⟨_,C.s2High,cells C.cell10⟩
  · exact ⟨_,C.s2High,cells C.cell11⟩
  · exact ⟨_,C.s2High,small.trans C.up12.le⟩
  · exact ⟨_,C.cmp (by decide) (by decide),small.trans C.v13_2.ge⟩

private theorem tileReadings :
    (∀ i : Fin 240, 0 < i.val → i.val ≠ 15 → i.val % 16 ≠ 0 →
      A17.lowerCell i.val 16 = 0) ∧
    (∀ i : Fin 15, A17.lowerCell 15 i.val = 16*i.val) := by
  decide +kernel

theorem step240 {i : Nat} (lo : 1 ≤ i) (hi : i < 240) :
    ∃ x < δ 8, j C.v ≤ (F i).act x := by
  have ht : j C.v ≤ δ 16 := ((C.good 1).mon C.vw.le).trans C.jwAt16
  by_cases eq : i = 15
  · subst i
    exact ⟨_,C.tile15.1,C.tile15.2.ge⟩
  have l16 := (C.earlier (by decide : 16 ≤ 17)).le
  by_cases div : i % 16 = 0
  · let p := i/16
    have a : 1 ≤ p := by unfold p;omega
    have b : p ≤ 14 := by unfold p;omega
    have e : i = 16*p := by unfold p;omega
    obtain ⟨y,y0,hy⟩ := C.earlyLarge a b
    have lift := (C.move 15 y0 (C.v15_4.trans_lt (C.below _ (by decide)))).trans_eq C.v15_4
    have d : cut (δ 16) ((F 15).op (F p)) = cut (δ 16) (F i) := by
      apply C.low_product (by decide) (by decide) _ (by decide)
      have t := tileReadings.2 ⟨p,by omega⟩
      change A17.entry 15 p % 65536 = 16*p at t
      exact t.trans (e.symm.trans (Nat.mod_eq_of_lt (by omega)).symm)
    have tt : (F 15).act (δ 8) = δ 16 := by
      rw [C.read,C.low17 (i:=15) (k:=8) (y:=16) (by decide) (by decide) (by decide +kernel) (by decide)]
    refine ⟨_,lift,ht.trans ?_⟩
    by_contra! ysmall
    have u := dom_comp ((C.good 15).prod (C.good p)) (C.good i) d ysmall
    rw [(C.good 15).op_act (C.good p)] at u
    exact (tt.ge.trans ((C.good 15).mon hy)).not_gt (u.trans_lt ysmall)
  have w : 16 ≤ J i 4 := by
    apply (le_act_iff Q5Bounds.tables C.m i 4 16 l16).2
    rw [wCell Q5Bounds.tables lo (by omega)]
    exact tileReadings.1 ⟨i,hi⟩ lo eq div
  exact ⟨_,C.cmp (by decide : 4 < 8) (by decide),
    ht.trans ((C.inc w (act_le ..)).trans_eq (C.read _ _).symm)⟩

end Chart
end ThreeHuge.Tree
