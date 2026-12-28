import FiveLimit
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k z : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
local notation "K" => j 4
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

private theorem highCell : ∀ i : Fin 256, lowerCell (224+256*i.val) 64 = 0 := by
  decide +kernel

theorem atFiveSix (hm : 17 ≤ m) (hb : σ b = 5) (bi : 8 ≤ f b 5) (hi : f b 5 < m) :
    16 ≤ f b 6 := by
  have r := wallRun hb (by decide : 5 < 8) bi hi
  let y := b % 2^16
  have g : y < 65536 := Nat.mod_lt _ (by decide)
  have e : y%256 = 224 := (Nat.mod_mod_of_dvd b (Nat.pow_dvd_pow 2
    (by decide : 8 ≤ 16))).trans r
  apply (le_act_iff F m b 6 16 (show 16 ≤ m by omega)).2
  rw [←(F 16).mul_mod_left b]
  change (F 16).mul y 64 = 0
  rw [wCell F (by omega : 0 < y) g,show y=224+256*(y/256) by omega]
  exact highCell ⟨y/256,by omega⟩
end Q5Bounds.FiniteTable.JWindow
