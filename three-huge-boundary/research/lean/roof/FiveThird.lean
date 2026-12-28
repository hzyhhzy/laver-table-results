import FiveCut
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



theorem fiveUp3 {z b : Nat} (s : σ b < 5) (g : σ ((1 ⋆ z) ⋆ b) = 5) :
    N7 < J ((1 ⋆ z) ⋆ b) C.K := by
  rw [signature_mul] at g
  obtain ⟨q, r⟩ := fiveEntry («F»:=Q5Bounds.tables) C.h17.le C.kTop.le s g
  obtain ⟨d,l,e⟩ := splitTwoAtFive («F»:=Q5Bounds.tables) C.h17.le q
  rw [r] at g
  rcases l with k|k
  · obtain ⟨a,t⟩ := C.wideFactor k e
    have y := (C.good (1 ⋆ z)).op_act (C.good b) C.s2
    rw [C.mul] at y
    have u := t.trans_le ((C.good (1 ⋆ z)).mon (C.jumpOnWide r))
    rw [←y] at u
    have p := u.trans_le ((C.good _).mon a.le)
    rw [C.read] at p
    exact C.LT (act_le ..) p
  · have p := highTenAtFive («F»:=Q5Bounds.tables) C.h17.le k e r g
    exact C.sevenCutLt.trans_le (p.trans (act_mono _ _ _
      (Nat.le_trans (by decide : 5≤16) C.kTop.le)))

theorem threeAtV : δ 16 ≤ (F 8).act C.v := by
  have r : congruent C.m 16 (3 ⋆ 2) 8 := by
    unfold congruent
    have m16 := (C.earlier (by decide : 16 ≤ 17)).le
    rw [Nat.min_eq_left m16,(Q5Bounds.tables C.m).projection (Q5Bounds.tables 16)
      (Nat.pow_dvd_pow 2 m16),wCell Q5Bounds.tables (by decide) (by decide)]
    decide +kernel
  have v := (C.good 3).op_act (C.good 2) C.s
  rw [C.mul] at v
  have h : δ 16 < (F (3 ⋆ 2)).act C.v :=
    (C.d16.trans_eq (C.Rb C.s).symm).trans_eq v.symm
  have u := (C.earlier (by decide : 16 ≤ 17)).le
  rw [congruent,Nat.min_eq_left u] at r
  by_contra! t
  have e := dom_comp (C.good _) (C.good _) (C.cut_same u r) t
  exact h.not_ge (e.trans_le t.le)

theorem threeThird {z : Nat} (sz : σ z = 3) : δ 16 ≤ (F z).act C.v := by
  obtain ⟨r,rs,eq⟩ := splitEightAtFive («F»:=Q5Bounds.tables) C.h17.le sz
  have rs' : C.v < (F r).crit := by
    rw [C.at_signature]
    exact (C.vw.trans (C.wjs.trans C.js4)).trans_le (C.inc rs (signature_le ..))
  have h := (C.good r).op_act (C.good 8) C.v
  rw [(C.good _).fix_below rs',C.mul] at h
  have u := (C.threeAtV.trans ((C.good r).rise _)).trans_eq h.symm
  by_contra! tiny
  have m16 := (C.earlier (by decide : 16≤17)).le
  rw [congruent,Nat.min_eq_left m16] at eq
  have l := dom_comp (C.good _) (C.good _) (C.cut_same m16 eq.symm) tiny
  exact u.not_gt (l.trans_lt tiny)

theorem threeWide {z : Nat} (sz : σ z = 3) : J 1 16 ≤ J (1 ⋆ z) 16 := by
  have c := (C.good 1).mon (C.threeThird sz)
  have r := (C.good 1).op_act (C.good z) C.v
  rw [C.mul] at r
  have lt := (C.good 1).mon C.vw.le
  have q := (c.trans_eq r.symm).trans ((C.good _).mon (lt.trans C.jwAt16))
  rw [C.read,C.read] at q
  by_contra! h
  exact (C.strict h (act_le ..)).not_ge q
end Chart
end ThreeHuge.Tree
