import TileCut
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

theorem tileWord {a p z : Nat} (s : σ a = p) (cap : J a p < C.m) (lt : z < J a p) :
    ∃ b, σ b = z ∧ J b z = J a p ∧ b+2^z = a+2^p := by
  let D := J a p
  have pm : p < C.m := (le_act Q5Bounds.tables C.m a p (s ▸ signature_le C.m a)).trans_lt cap
  have pd : p < D := by simpa only [s] using signature_lt_act Q5Bounds.tables C.m a (s.trans_lt pm)
  have pp := Nat.pow_lt_pow_right (by decide : 1<2) pd
  have zp := Nat.pow_lt_pow_right (by decide : 1<2) lt
  have e := initialRun («F»:=Q5Bounds.tables) s cap
  let n := 2^D
  have lo := Nat.two_pow_pos D
  change congruent _ (D+1) a (n-2^p) at e
  rw [congruent,Nat.min_eq_left cap,Nat.mod_eq_of_lt
    ((Nat.sub_le (2^D) (2^p)).trans_lt (Nat.pow_lt_pow_succ (by decide : 1 < 2))),Nat.pow_succ] at e
  change a%(n*2) = n-2^p at e
  change 2^p < n at pp
  change 2^z < n at zp
  have big : n ≤ a+2^p := by have h := Nat.mod_le a (n*2);omega
  let b := a+2^p-2^z
  have b1 : b+2^z = a+2^p := by unfold b;omega
  have e1 : (b+2^z)%(n*2) = n := by
    rw [b1,Nat.add_mod,e,Nat.mod_eq_of_lt (show 2^p<n*2 by omega),
      Nat.sub_add_cancel pp.le,Nat.mod_eq_of_lt (show n<n*2 by omega)]
  have hpos : 0 < n := lo
  rw [Nat.add_mod,Nat.mod_eq_of_lt (show 2^z<n*2 by omega)] at e1
  have eq : b % (n*2) = n-2^z := by
    have g := Nat.mod_lt b (by omega : 0 < n*2)
    by_cases k : b%(n*2)+2^z < n*2
    · rw [Nat.mod_eq_of_lt k] at e1;omega
    rw [Nat.mod_eq_sub_mod (le_of_not_gt k),Nat.mod_eq_of_lt (by omega : b%(n*2)+2^z-n*2<n*2)] at e1
    omega
  have eq2 : (2^D-2^z) % 2^(D+1) = b%2^(D+1) := by
    rw [Nat.mod_eq_of_lt ((Nat.sub_le (2^D) (2^z)).trans_lt (Nat.pow_lt_pow_succ (by decide : 1 < 2))),Nat.pow_succ]
    exact eq.symm
  obtain ⟨sz,bz⟩ := LaverWA0.MoveExactCutoffAction.exactHit Q5Bounds.tables lt cap.le
  have cm : D+1 ≤ C.m := cap
  refine ⟨b,(signature_agree_below cm eq2 (sz.trans_lt (by omega))).symm.trans sz,?_,b1⟩
  have h : congruent C.m (D+1) (2^D-2^z) b := by rwa [congruent,Nat.min_eq_left cm]
  exact (congruent_read Q5Bounds.tables C.m h (bz.trans_lt (Nat.lt_succ_self D))).symm.trans bz

theorem tileOpen {a : Nat} (s : σ a = 5) (low : C.K < J a 5) (cap : J a 8 < C.m) :
    σ (a+16) = 4 ∧ J (a+16) 4 = J a 5 ∧
    ∀ k, k+1 < J a 5 → J (a+16) k < J a 8 := by
  have live := (act_mono Q5Bounds.tables C.m a (by decide : 5 ≤ 8)).trans_lt cap
  have size := C.kTop.trans low
  obtain ⟨v,sv,v8,ve⟩ := C.tileWord s live (by omega : 8 < J a 5)
  obtain ⟨w,sw,w4,we⟩ := C.tileWord s live (by omega : 4 < J a 5)
  have g : w = a+16 := by omega
  subst w
  refine ⟨sw,w4,?_⟩
  intro k hk
  have ev : v+224 = a := by omega
  have vw : v+240 = a+16 := by omega
  simpa only [ev,vw] using C.tileBelow sv (by decide : 0<224) (by decide)
    (by rwa [ev]) (b:=k) (by rwa [v8])
#print axioms tileOpen

end Chart
end ThreeHuge.Tree
