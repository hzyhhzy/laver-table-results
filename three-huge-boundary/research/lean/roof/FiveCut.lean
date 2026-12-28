import FiveSplit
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

theorem sevenCutLt : J 1 7 < J 1 16 := by
  have h := C.move 1 (C.cmp (by decide : 7<16) (by decide)) (C.smallJ (by decide))
  rw [C.read,C.read] at h
  exact C.LT (act_le ..) h

theorem jumpOnWide {b : Nat} (sb : σ b = 3) : δ 16 ≤ (F b).act C.s2 := by
  obtain ⟨r,rs,eq⟩ := splitEightAtFive («F»:=Q5Bounds.tables) C.h17.le sb
  have lo : δ 16 < (F 8).act C.s2 :=
    C.d16.trans (C.d11.trans_lt (C.up10.trans (C.bar2s.symm.trans_lt C.cell8.1)))
  have rs' : C.s2 < (F r).crit := by
    rw [C.at_signature]
    exact C.s2High.trans_le (C.inc rs (signature_le ..))
  have h := (C.good r).op_act (C.good 8) C.s2
  rw [(C.good _).fix_below rs',C.mul] at h
  have u := (lo.trans_le ((C.good r).rise _)).trans_eq h.symm
  by_contra! tiny
  have m16 := (C.earlier (by decide : 16≤17)).le
  rw [congruent,Nat.min_eq_left m16] at eq
  have l := dom_comp (C.good _) (C.good _) (C.cut_same m16 eq.symm) tiny
  exact u.not_ge (l.trans_le tiny.le)

theorem widePosition : (F T).act C.s2 < L := by
  have e := (C.good 1).op_act (C.good 2) (δ 2)
  rw [C.v1_2,C.v2_2,C.v1_4,C.mul] at e
  exact (C.move _ C.s2High (e.trans_lt C.ptK)).trans_eq e

theorem highPosition : S7 < (F T).act (δ 16) := by
  rw [C.read]
  exact C.strict (sixteenPastSeven C.h17.le (C.sevenCutLt.trans_le (act_le ..))) (act_le ..)

theorem wideFactor {z d : Nat} (lo : 4 ≤ σ d) (eq : congruent C.m 16 z (d ⋆ 2)) :
    (F (1 ⋆ z)).act C.s2 < L ∧ S7 < (F (1 ⋆ z)).act (δ 16) := by
  let h := 1 ⋆ d
  have q : C.K ≤ σ h := by
    unfold h
    rw [signature_mul]
    exact act_mono _ _ _ lo
  have hv : L ≤ (F h).crit := by
    rw [C.at_signature]
    exact C.inc q (signature_le ..)
  have he := congruent_transport Q5Bounds.tables C.m eq 1
  rw [(Q5Bounds.tables C.m).mul_distrib] at he
  have lj := act_le Q5Bounds.tables C.m 1 16
  rw [congruent,Nat.min_eq_left lj] at he
  have k : S7 < δ (J 1 16) := C.strict C.sevenCutLt lj
  have k0 : L ≤ S7 := C.inc (act_mono _ _ 1 (by decide : 4 ≤ 7)) (act_le ..)
  have s := C.widePosition
  have p := (C.good h).op_act (C.good T) C.s2
  rw [(C.good h).fix_below (s.trans_le hv), (C.good h).fix_below
    (((C.good T).rise _).trans_lt s |>.trans_le hv),C.mul] at p
  have u := p.trans_lt s
  refine ⟨(dom_comp (C.good _) (C.good _) (C.cut_same lj he) (u.trans (k0.trans_lt k))).trans_lt u,?_⟩
  have t := (C.good h).op_act (C.good T) (δ 16)
  rw [(C.good h).fix_below (((C.sm (by decide)).trans C.ptMu).trans_le hv),C.mul] at t
  have l := (C.highPosition.trans_le ((C.good h).rise _)).trans_eq t.symm
  by_contra! small
  have r := dom_comp (C.good _) (C.good _) (C.cut_same lj he.symm) (small.trans_lt k)
  exact l.not_ge (r.trans_le small)
end Chart
end ThreeHuge.Tree
