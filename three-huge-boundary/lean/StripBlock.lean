import StripShift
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


local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul
local notation "H" => (J 1 15)
local notation "f" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m

theorem belowH : H < C.m := by
  obtain ⟨l,q,r,s⟩ := C.locate
  exact l.trans (q.trans (r.trans s))

theorem afterK : C.K < H :=
  act_strict_below_cap Q5Bounds.tables C.m 1 _ _ (by decide : 4 < 15) C.belowH

theorem sign16 : signature C.m 16 = 4 :=
  signature_from_nine C.m 16 4 C.h9 (by decide) (by decide)

theorem atOne {i : Nat} (le : i ≤ 31) : (i ⋆ 1) = i+1 := by
  have hpow : 512 ≤ 2 ^ C.m := Nat.pow_le_pow_right (n := 2) (by decide) C.h9
  rw [(Q5Bounds.tables C.m).mul_one, Nat.mod_eq_of_lt (by omega)]

/-- The whole positive four-bit block is literally translated at these heights. -/
theorem translate16 {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 16) :
    congruent C.m (H+1) (16+i) (16 ⋆ i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases z : i = 0
    · subst i
      rw [C.atOne (by decide : 16 ≤ 31)]
      rfl
    have g := ih (by omega) (by omega)
    have step : H + 1 ≤ f (16+i) (signature C.m 16) := by
      rw [C.sign16]
      exact congruent_action_ge _ _ (congruent_symm g) (C.shiftedHigh (by omega) (by omega))
    have h := flatten_step Q5Bounds.tables C.m (c:=1) g step
    rw [C.atOne (by omega : 16 + i ≤ 31),C.atOne (by omega : i ≤ 31)] at h
    exact h

theorem sixteen_high : H < f 16 8 := by
  have e := C.beforeThreshold.trans_le
    ((C.good 16).mon (((C.good 15).mon C.js4.le).trans C.v15_4.le))
  rw [C.read,C.read] at e
  exact C.LT (act_le ..) e

theorem sixteen_low : f 16 7 = 16 :=
  C.low17 (i:=16) (k:=7) (y:=16) (by decide) (by decide) (by decide +kernel) (by decide)

theorem low15 {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 15) : 8 ≤ f i 4 := by
  have p : δ 8 ≤ (F i).act (δ 4) := by
    rcases eq_or_lt_of_le hi with rfl|l
    · exact C.v15_4.ge
    obtain ⟨x,xl,xh⟩ := C.earlyLarge lo (Nat.le_of_lt_succ l)
    exact xh.trans ((C.good i).mon xl.le)
  rw [C.read] at p
  exact le_of_not_gt fun lt => p.not_gt (C.strict lt (C.earlier (by decide)).le)

theorem low16cut : 17 ≤ H + 1 :=
  (C.lt_mu.trans C.hmu.le).trans (C.afterK.le.trans (Nat.le_succ _))

theorem shiftPeriod {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 15)
    {r : Nat} (small : 17 ≤ r) (top : r ≤ H+1) (k : Nat) :
    r ≤ f (16+i) k ↔ 8 ≤ f i k := by
  have g := C.translate16 lo (Nat.le_succ_of_le hi)
  have eq : r ≤ f (16+i) k ↔ r ≤ f (16 ⋆ i) k :=
    ⟨congruent_action_ge _ _ (congruent_lower g top),
      congruent_action_ge _ _ (congruent_lower (congruent_symm g) top)⟩
  rw [eq]
  rcases lt_or_ge k 4 with low|high
  · have v := act_application Q5Bounds.tables C.m 16 i k
    rw [fixes_below_signature Q5Bounds.tables C.m 16 k (C.sign16.symm ▸ low)] at v
    rw [v]
    constructor
    · intro big
      by_contra! bad
      exact ((big.trans ((act_mono Q5Bounds.tables C.m 16 (Nat.le_of_lt_succ bad)).trans_eq
        C.sixteen_low)).not_gt small)
    · intro big
      exact top.trans (C.sixteen_high.trans_le (act_mono Q5Bounds.tables C.m 16 big))
  · exact ⟨fun _ => (C.low15 lo hi).trans (act_mono Q5Bounds.tables C.m i high),
      fun _ => top.trans ((C.shiftedHigh lo hi).trans_le (act_mono Q5Bounds.tables C.m _ high))⟩

#print axioms shiftPeriod

end Chart
end ThreeHuge.Tree
