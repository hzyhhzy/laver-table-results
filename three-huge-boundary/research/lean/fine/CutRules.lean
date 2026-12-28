import DeepCuts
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
local notation "j" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m 1
local notation "B" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m 2
set_option quotPrecheck false

open Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul
local notation "H" => (J 1 15)
local notation "σ" => signature C.m

open LowProducts

theorem sixFix {b : Nat} (fit : J b 6 < 8) : 6 ≤ σ b := by
  have l := C.narrow4 ((act_mono Q5Bounds.tables C.m b (by decide : 4 ≤ 6)).trans_lt fit)
  have m4 : b % 16 = 0 := (le_signature C.m b 4 (C.earlier (by decide)).le).mp l
  by_contra! lo
  have m6 : b % 64 ≠ 0 := mt (le_signature C.m b 6 (C.earlier (by decide)).le).mpr lo.not_ge
  have r := mt (le_act_iff Q5Bounds.tables C.m b 6 8 (C.earlier (by decide)).le).mpr fit.not_ge
  rw [← (Q5Bounds.tables 8).mul_mod_left b] at r
  change (Q5Bounds.tables 8).mul (b % 256) (2^6) ≠ 0 at r
  have cells {i : Nat} (p : 0 < i) (q : i < 256)
      (e : A17.entry i 64 % 256 = 0) : (Q5Bounds.tables 8).mul i (2^6) = 0 := by
    have y := A17.correct (Q5Bounds.tables 17) A17.verified i p (q.trans_le (by decide)) 64
    rw [←y] at e
    exact ((Q5Bounds.tables 17).projection (Q5Bounds.tables 8)
      (Nat.pow_dvd_pow 2 (by decide : 8 ≤ 17)) i 64).symm.trans e
  have h : b % 256 = 16 ∨
      b % 256 = 32 ∨
      b % 256 = 48 ∨
      b % 256 = 80 ∨
      b % 256 = 96 ∨
      b % 256 = 112 ∨
      b % 256 = 144 ∨
      b % 256 = 160 ∨
      b % 256 = 176 ∨
      b % 256 = 208 ∨
      b % 256 = 224 ∨
      b % 256 = 240 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at r <;>
    exact r (cells (by decide) (by decide) (by decide +kernel))
#print axioms sixFix

end Chart
end ThreeHuge.Tree
