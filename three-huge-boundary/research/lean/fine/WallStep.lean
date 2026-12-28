import WallShape
import WindowLow
import WallHigh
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


open Q5Bounds Q5Bounds.FiniteTable.JWindow Q5Bounds.FiniteTable.A17
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul

local notation "H" => (J 1 15)
local notation "σ" => signature C.m


theorem wNumber {x y : Nat} (e : lowerCell 1 x = y) :
    congruent C.m 16 y (1 ⋆ x) := by
  have le := (C.earlier (by decide : 16 ≤ 17)).le
  unfold congruent
  rw [Nat.min_eq_left le, (Q5Bounds.tables C.m).projection (Q5Bounds.tables 16) (Nat.pow_dvd_pow 2 le)]
  have h := wCell Q5Bounds.tables (by decide : 0 < 1) (by decide) x
  rw [h,←e]
  exact Nat.mod_mod ..

theorem wallPrem {z s : Nat} (e : wShape (z%16) s) :
    J (1 ⋆ z) (2*s-1) < 16 := by
  have low : congruent C.m 4 (z%16) z := by
    unfold congruent
    rw [Nat.min_eq_left (C.earlier (by decide : 4 ≤ 17)).le,
      show (2:Nat)^4 = 16 from rfl,Nat.mod_mod]
  have h := congruent_lower (congruent_transport Q5Bounds.tables C.m low 1) C.kTop.le
  have aux {a b i r y : Nat} (u : z%16=a) (t : lowerCell 1 a=b)
      (l : J b r = y) (v : y<16) (eq : i=r) : J (1 ⋆ z) i < 16 := by
    rw [u] at h
    rw [eq,←congruent_read Q5Bounds.tables C.m (congruent_trans (C.wNumber t) h) (l.trans_lt v)]
    exact l.trans_lt v
  rcases e with ⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩
  · have h₀ : J 14 3 = 12 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    exact aux r (by decide +kernel) h₀ (by decide) (by decide)
  · have h₀ : J 240 7 = 11 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    exact aux r (by decide +kernel) h₀ (by decide) (by decide)
  · have h₀ : J 242 3 = 10 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    exact aux r (by decide +kernel) h₀ (by decide) (by decide)
  · have h₀ : J 252 3 = 9 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    exact aux r (by decide +kernel) h₀ (by decide) (by decide)
  · have h₀ : J 254 1 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    exact aux r (by decide +kernel) h₀ (by decide) (by decide)
theorem wallNum {s : Nat} (w : s=1 ∨ s=2 ∨ s=4) :
    ∃ i, i ≤ 2 ∧ J 1 i = s ∧ J 1 (i+1) = 2*s ∧ 2^i = s ∧
      WCase (2*s) (2^(2*s)-2^s) ∧
      congruent C.m 16 (2^(2*s)-2^s) (1 ⋆ (2^i)) := by
  have a : J 1 0 = 1 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have b : J 1 1 = 2 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have c : J 1 2 = 4 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have d : J 1 3 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  rcases w with rfl|rfl|rfl
  · exact ⟨0,by decide,a,b,rfl,by unfold WCase; decide, C.wNumber (by decide +kernel)⟩
  · exact ⟨1,by decide,b,c,rfl,by unfold WCase; decide, C.wNumber (by decide +kernel)⟩
  · exact ⟨2,by decide,c,d,rfl,by unfold WCase; decide, C.wNumber (by decide +kernel)⟩

theorem wallCross {z s i : Nat} (u : J (1 ⋆ z) s = 8) (r : J 1 i = s)
    (t : J 1 (i+1) = 2*s) : C.K ≤ J (1 ⋆ z) (2*s) := by
  rw [←r,act_application] at u
  rw [←t,act_application]
  refine act_mono Q5Bounds.tables C.m 1 (le_of_not_gt ?_)
  intro e
  have y := C.earlier (by decide : 4 ≤ 17)
  have l := act_strict_below_cap Q5Bounds.tables C.m z i (i+1) (by omega) (e.trans y)
  have q : J 1 3 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have g := C.strictJ (show J z i < 3 by omega) (by decide)
  omega

end Chart
end ThreeHuge.Tree
