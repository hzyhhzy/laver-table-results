import ZoneBan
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


open Q5Bounds.FiniteTable.JWindow LowProducts
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul

theorem R7B12 : J 3 7 < J 2 12 := by
  have t := transport14 («F»:=Q5Bounds.tables) (i:=2) C.h17.le (by decide)
  have c := transport14 («F»:=Q5Bounds.tables) (i:=1) C.h17.le (by decide)
  change congruent C.m (J 1 16) (1 ⋆ 14) (2 ⋆ (1 ⋆ 3)) at c
  rw [(Q5Bounds.tables C.m).mul_distrib 2 1 3,mul_next_small Q5Bounds.tables C.m 2 C.h9 (by decide)] at c
  have u := (at14_3 C.h17.le C.locate.2.2.2 C.R5).2
  have v : J (1 ⋆ 14) 5 < J (1 ⋆ 14) 6 :=
    act_strict_below_cap _ _ _ _ _ (by decide)
      (u.trans ((C.strictJ (by decide) le_rfl).trans C.belowH))
  have h : J (1 ⋆ 14) 6 < J 2 16 :=
    u.trans ((C.strictJ (by decide) le_rfl).trans C.b16Big)
  have q := congruent_trans (congruent_lower c (top17 C.locate.2.2.2).2.2.2.2.2.2.le)
    (congruent_symm t)
  have z := congruent_read _ _ q h
  have p := congruent_read _ _ c ((v.trans h).trans (top17 C.locate.2.2.2).2.2.2.2.2.2)
  have e : J 14 3 = 12 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have a : J 2 3 = 6 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have l : J 3 3 = 5 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have b : J (2 ⋆ 3) 3 = 7 := by
    have c' : congruent C.m 8 (2 ⋆ 3) 15 := by
      have w := A17.correct (Q5Bounds.tables 17) A17.verified 2 (by decide) (by decide) 3
      unfold congruent
      rw [Nat.min_eq_left (C.earlier (by decide : 8 ≤ 17)).le]
      apply residue_agree_lower (r:=17) (b:=A17.entry 2 3) _ (by decide : 8 ≤ 17)
      rw [(Q5Bounds.tables C.m).projection (Q5Bounds.tables 17) (Nat.pow_dvd_pow 2 C.h17.le)]
      exact w.trans (Nat.mod_eq_of_lt (w ▸ (Q5Bounds.tables 17).mul_lt 2 3)).symm
    have o : J 15 3 = 7 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    exact (congruent_read _ _ (congruent_symm c') (o.trans_lt (by decide : 7 < 8))).symm.trans o
  have k := act_application Q5Bounds.tables C.m 2 14 3
  have i := act_application Q5Bounds.tables C.m 3 (2 ⋆ 3) 3
  rw [a,e] at k
  rw [l,b] at i
  rw [←i,←k,←p,←z]
  exact v

theorem B15j12 : J 2 15 < J 1 12 := by
  have g := C.bt 1 C.jsLive (C.juLive : j (bar (F 1) C.s) < ⊤)
  have small : B C.w < δ 8 :=
    ((bar_sup (F 2) _).bound _ C.wjs).trans_lt (g.trans_lt
      ((C.move 1 C.u3 (C.smallJ (by decide))).trans_eq C.v1_3))
  have h1 : J 1 3 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have l : J 14 3 = 12 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have e := act_application Q5Bounds.tables C.m 1 14 3
  rw [h1,l] at e
  have t := transport14 («F»:=Q5Bounds.tables) (i:=2) C.h17.le (by decide)
  have c := transport14 («F»:=Q5Bounds.tables) (i:=1) C.h17.le (by decide)
  change congruent C.m (J 1 16) (1 ⋆ 14) (2 ⋆ (1 ⋆ 3)) at c
  rw [(Q5Bounds.tables C.m).mul_distrib 2 1 3,mul_next_small Q5Bounds.tables C.m 2 C.h9 (by decide)] at c
  have q := congruent_trans (congruent_lower c (top17 C.locate.2.2.2).2.2.2.2.2.2.le)
    (congruent_symm t)
  have l' := congruent_read _ _ q
    (e.trans_lt ((C.strictJ (by decide) le_rfl).trans C.b16Big))
  have res : ((F 2).op (F 14)).act (δ 8) = δ (J 1 12) := by
    rw [C.mul,C.read,←l',e]
  have dom : ((F 2).op (F 14)).act (δ 8) < ⊤ :=
    res.trans_lt (C.live ((C.strictJ (by decide) le_rfl).trans C.belowH))
  have v := ((C.good 2).mon C.f14w.le).trans_lt
    ((((C.good 2).op_act (C.good 14) C.w).symm).trans_lt
      ((((C.good 2).prod (C.good 14)).strict small dom).trans_eq res))
  rw [C.read] at v
  exact C.LT (act_le ..) v

#print axioms B15j12
#print axioms R7B12

end Chart
end ThreeHuge.Tree
