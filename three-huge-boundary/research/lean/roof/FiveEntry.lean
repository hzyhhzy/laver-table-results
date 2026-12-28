import WallShape
import BlockClass
import PureFive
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
private theorem fiveEntryEnum : ∀ z : Fin 16, ∀ s : Fin 5, z.val ≠ 0 →
    entry (lowerCell 1 z.val) (2^s.val) % 64 = 32 → (z.val=2 ∨ z.val=10) ∧ s.val=3 := by decide +kernel

theorem fiveEntry {z s : Nat} (hm : 17 ≤ m) (h4 : 16 ≤ f 1 4) (u : s < 5)
    (y : f (1 ⋆ z) s = 5) : (z%16 = 2 ∨ z%16 = 10) ∧ s=3 := by
  have c : congruent m 4 (z%16) z := by
    unfold congruent
    rw [Nat.min_eq_left (by omega : 4 ≤ m), show (2:Nat)^4=16 from rfl,Nat.mod_mod]
  have eq := congruent_transport F m c 1
  have l := (congruent_read F m (congruent_symm eq) (y.trans_lt
    ((show 5 < 16 by decide).trans_le h4))).symm.trans y
  have nz : z%16 ≠ 0 := by
    intro e
    rw [e,(F m).mul_zero,fixes_below_signature F m 0 s (by rw [signature_zero]; omega)] at l
    omega
  have x : 0 < lowerCell 1 (z%16) ∧ lowerCell 1 (z%16) < 65536 := by
    have v : ∀ z : Fin 16, z.val ≠ 0 → 0 < lowerCell 1 z.val ∧ lowerCell 1 z.val < 65536 :=
      by decide +kernel
    exact v ⟨_, Nat.mod_lt _ (by decide)⟩ nz
  apply fiveEntryEnum ⟨z%16,Nat.mod_lt _ (by decide)⟩ ⟨s,u⟩ nz
  have e := (F m).projection (F 16) (Nat.pow_dvd_pow 2 (show 16 ≤ m by omega)) (1 ⋆ (z%16)) (2^s)
  rw [←(F 16).mul_mod_left, (F m).projection (F 16)
    (Nat.pow_dvd_pow 2 (show 16 ≤ m by omega)) 1 (z%16), wCell F (by decide : 0<1) (by decide),
    wCell F x.1 x.2] at e
  have t := residue_at_signature (show 5 < m by omega) l
  have g := residue_agree_lower e (by decide : 6 ≤ 16)
  exact g.symm.trans t

end Q5Bounds.FiniteTable.JWindow
