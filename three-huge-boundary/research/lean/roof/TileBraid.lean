import TileOpening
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

theorem tile14exact {a i : Nat} (s : σ a = 4) (cap : J a 16 < C.m)
    (l : 0 < i) (h : i ≤ 14) :
    congruent C.m (J a 16+1) (a+i) (a ⋆ i) := by
  apply C.consecutive (n:=14) _ l h
  intro b blo bhi
  rw [s]
  obtain ⟨x,t,p⟩ := C.fourOuter blo (by omega : b ≤ 13)
  have eq := (C.good a).op_act (C.good b) x
  rw [(C.good a).fix_below (show x < (F a).crit by rwa [C.at_signature,s]),C.mul] at eq
  have z := ((C.good a).mon p).trans_eq eq.symm
  rw [C.read] at z
  by_contra! bad
  have v := C.inc (Nat.le_of_lt_succ bad) cap.le
  have ux : (F (a ⋆ b)).act (δ 4) ≤ δ (J a 16) := (C.read _ _).trans_le v
  exact z.not_gt ((C.move _ t (ux.trans_lt (C.live cap))).trans_le ux)

theorem tileBraid {a : Nat} (s : σ a = 5) (low : C.K < J a 5) (cap : J a 8 < C.m) :
    let x := a+16
    let y := a+30
    let z := a+31
    let d := J a 5
    σ x = 4 ∧ J x 4 = d ∧ σ y = 1 ∧ J y 1 = d ∧
    J z 0 = d ∧ J z d = J x 8 ∧ J y d = J x 16 ∧
    J x 16 < J a 8 ∧ (∀ k, k+1 < d → J x k < J a 8) := by
  intro x y z d
  obtain ⟨sx,x4,upper⟩ := C.tileOpen s low cap
  have le : 17 < d := (C.lt_mu.trans C.hmu.le).trans_lt low
  have x16 := upper 16 le
  have live := x16.trans cap
  have link : congruent C.m (J x 16+1) y (x ⋆ 14) := by
    have u := C.tile14exact sx live (by decide : 0<14) le_rfl
    simpa only [show y=x+14 by unfold x y;omega] using u
  have x1 : J x 1 = 1 := fixes_below_signature _ _ _ _ (by rw [show σ x=4 from sx];decide)
  have x2 : J x 2 = 2 := fixes_below_signature _ _ _ _ (by rw [show σ x=4 from sx];decide)
  have xD : J x 4 = d := x4
  have t1 : J 14 1 = 4 := C.low17 (by decide) (by decide) (by decide +kernel) (by decide)
  have t2 : J 14 2 = 8 := C.low17 (by decide) (by decide) (by decide +kernel) (by decide)
  have t4 : J 14 4 = 16 := C.low17 (by decide) (by decide) (by decide +kernel) (by decide)
  have read {k r b : Nat} (input : J x k = b) (e : J 14 k = r) (small : r ≤ 16) :
      J y b = J x r := by
    have c := application_at Q5Bounds.tables C.m x 14 input e
    exact (congruent_read _ _ (congruent_symm link)
      (c.trans_lt (Nat.lt_succ_of_le (act_mono _ _ _ small)))).symm.trans c
  have y1 := (read x1 t1 (by decide)).trans xD
  have y2 := read x2 t2 (by decide)
  have yd := read xD t4 le_rfl
  have y0 := C.tileWord s ((act_mono Q5Bounds.tables C.m a (by decide : 5 ≤ 8)).trans_lt cap)
    (by omega : 1 < J a 5)
  obtain ⟨c,sc,_,he⟩ := y0
  have sy : σ y = 1 := (show y=c by unfold y;omega) ▸ sc
  have zero : J y 0 = 0 := fixes_below_signature _ _ _ _ (sy.trans_gt (by decide))
  have v : congruent C.m C.m (y ⋆ 1) z := by
    rw [(Q5Bounds.tables C.m).mul_one,show z=y+1 by unfold z y;omega]
    simp [congruent]
  have j0 : J 1 0 = 1 := C.low17 (by decide) (by decide) (by decide +kernel) (by decide)
  have j1 : J 1 1 = 2 := C.low17 (by decide) (by decide) (by decide +kernel) (by decide)
  have zu := (application_at Q5Bounds.tables C.m y 1 zero j0).trans y1
  have zv := (application_at Q5Bounds.tables C.m y 1 y1 j1).trans y2
  have k0 := (act_mono Q5Bounds.tables C.m a (by decide : 5 ≤ 8)).trans_lt cap
  have k1 := (act_mono Q5Bounds.tables C.m x (by decide : 8 ≤ 16)).trans_lt live
  exact ⟨sx,xD,sy,y1,(congruent_read _ _ v (zu.trans_lt k0)).symm.trans zu,
    (congruent_read _ _ v (zv.trans_lt k1)).symm.trans zv,yd,x16,upper⟩
#print axioms tileBraid

end Chart
end ThreeHuge.Tree
