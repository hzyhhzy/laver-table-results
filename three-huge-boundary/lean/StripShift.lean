import StripRows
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


local notation "Bnd" => j (δ 15)
local notation "c" => j C.s

theorem v15_4 : (F 15).act (δ 4) = δ 8 := by
  rw [C.read,C.low17 (i:=15) (k:=4) (y:=8) (by decide)
    (by decide) (by decide +kernel) (by decide)]

theorem c16 : (F 16).crit = δ 4 := by
  rw [C.at_signature,signature_from_nine C.m 16 4 C.h9 (by decide) (by decide)]

theorem earlyLarge {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 14) :
    ∃ x < δ 4, δ 8 ≤ (F i).act x := by
  have small : δ 8 ≤ δ 16 := (C.cmp (by decide) (by decide)).le
  have va : δ 8 ≤ A := (C.sm (by decide)).le
  have vu : δ 8 ≤ U C.s2 := va.trans (C.vsA.le.trans
    (C.Vs.le.trans ((C.good 4).mon C.jsHigh.le)))
  have vr := vu.trans C.u2s.le
  have vb := vr.trans C.r2s.le
  have cells {z : O} (h : C.Cell z) : δ 8 ≤ z :=
    small.trans (C.up12.le.trans (C.up11.le.trans (C.up10.le.trans
      (C.bar2s.ge.trans h.1.le))))
  have p : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact ⟨_,C.cmp (by decide) (by decide),C.v14_2.ge⟩

theorem beforeThreshold : Bnd < (F 16).act ((F 15).act c) := by
  rw [C.next 15]
  have l := C.move 14 C.js4 (C.v14_4.trans_lt (C.below _ (by decide)))
  have t : (F 14).act c < j c := (l.trans_eq C.v14_4).trans C.d16
  exact C.core15.high.trans_le ((C.good 15).mon t.le)

theorem shiftedHigh {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 15) :
    J 1 15 < J ((Q5Bounds.tables C.m).mul 16 i) 4 := by
  have h : ∃ x < δ 4, (F 15).act c ≤ (F i).act x := by
    rcases eq_or_lt_of_le hi with rfl|l
    · exact ⟨_,C.js4,le_rfl⟩
    · obtain ⟨x,xl,xh⟩ := C.earlyLarge lo (Nat.le_of_lt_succ l)
      exact ⟨x,xl, ((C.good 15).mon C.js4.le).trans (C.v15_4.le.trans xh)⟩
  obtain ⟨x,xl,xh⟩ := h
  have hi₁ := C.beforeThreshold.trans_le ((C.good 16).mon xh)
  rw [←(C.good 16).op_act (C.good i), (C.good 16).fix_below
    (xl.trans_eq C.c16.symm), C.mul] at hi₁
  have z := hi₁.trans_le ((C.good _).mon xl.le)
  rw [C.read,C.read] at z
  exact C.LT (act_le ..) z

end Chart
end ThreeHuge.Tree
