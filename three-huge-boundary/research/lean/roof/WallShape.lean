import WallCheck
import InitialRun
import WallAdd
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul


theorem wallRun {s t : Nat} (cut : signature m a = s) (lo : s < t)
    (jump : t ≤ f a s) (live : f a s < m) : a % 2^t = 2^t-2^s := by
  have c := initialRun cut live
  have l : t ≤ m := jump.trans live.le
  have e := congruent_lower c (Nat.le_succ_of_le jump)
  rw [congruent,Nat.min_eq_left l] at e
  rw [e]
  have dvd := Nat.pow_dvd_pow 2 jump
  have pow := Nat.pow_lt_pow_right (by decide : 1<2) lo
  have u : 2^t ≤ 2^(f a s) := Nat.pow_le_pow_right (by decide) jump
  have red := Nat.mod_add_div (2^(f a s) - 2^s) (2^t)
  have pos := Nat.two_pow_pos s
  have lt := Nat.mod_lt (2^(f a s) - 2^s) (Nat.two_pow_pos t)
  have eq : (2^(f a s) - 2^s + 2^s) % 2^t = 0 := by
    rw [Nat.sub_add_cancel (pow.le.trans u),Nat.mod_eq_zero_of_dvd dvd]
  rw [Nat.add_mod,Nat.mod_eq_of_lt pow] at eq
  rcases lt_or_ge ((2^(f a s)-2^s) % 2^t+2^s) (2^t) with sm|sm
  · rw [Nat.mod_eq_of_lt sm] at eq; omega
  rw [Nat.mod_eq_sub_mod sm,Nat.mod_eq_of_lt (by omega :
    (2^(f a s)-2^s) % 2^t + 2^s - 2^t < 2^t)] at eq
  omega

theorem wallAt2 (hm : 17 ≤ m) (s : signature m b = 1) : 4 ≤ f b 2 := by
  apply le_of_not_gt
  intro u
  have e := act_strict_below_cap F m b 1 2 (by decide) (by omega)
  have y := act_gt_input F m b 1 s.le (by omega)
  have j : f b 1 = 2 := by omega
  have c := initialRun s (by omega : f b 1 < m)
  rw [j] at c
  have h : congruent m 4 b 2 ∨ congruent m 4 b 10 := by
    unfold congruent at c ⊢
    rw [Nat.min_eq_left (by omega : 2 + 1 ≤ m)] at c
    rw [Nat.min_eq_left (by omega : 4 ≤ m)]
    omega
  have l0 : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have l1 : 16 ≤ f 10 2 := (le_act_iff F m 10 2 16 (by omega)).2
    ((wCell F (by decide) (by decide) 4).trans (by decide +kernel))
  rcases h with h|h <;> have := congruent_read F m h u <;> omega

def wShape (z s : Nat) : Prop :=
  (z=3 ∧ s=2) ∨ (z=4 ∧ s=4) ∨ (z=5 ∧ s=2) ∨ (z=6 ∧ s=2) ∨ (z=7 ∧ s=1)
instance (z s : Nat) : Decidable (wShape z s) := by unfold wShape; infer_instance

def wPick (z s : Nat) := entry (lowerCell 1 z) (2^s) % 512
private theorem wEnum : ∀ z : Fin 16, ∀ s : Fin 8, z.val ≠ 0 →
    wPick z.val s.val = 256 → wShape z.val s.val := by decide +kernel

theorem wallShape {z s : Nat} (hm : 17 ≤ m) (h4 : 16 ≤ f 1 4) (u : s < 8)
    (y : f (1 ⋆ z) s = 8) : wShape (z%16) s := by
  have c : congruent m 4 (z%16) z := by
    unfold congruent
    rw [Nat.min_eq_left (by omega : 4 ≤ m), show (2:Nat)^4=16 from rfl,Nat.mod_mod]
  have eq := congruent_transport F m c 1
  have l := (congruent_read F m (congruent_symm eq) (y.trans_lt
    ((show 8 < 16 by decide).trans_le h4))).symm.trans y
  have nz : z%16 ≠ 0 := by
    intro e
    rw [e,(F m).mul_zero,fixes_below_signature F m 0 s (by rw [signature_zero]; omega)] at l
    omega
  have x : 0 < lowerCell 1 (z%16) ∧ lowerCell 1 (z%16) < 65536 := by
    have v : ∀ z : Fin 16, z.val ≠ 0 → 0 < lowerCell 1 z.val ∧ lowerCell 1 z.val < 65536 :=
      by decide +kernel
    exact v ⟨_, Nat.mod_lt _ (by decide)⟩ nz
  apply wEnum ⟨z%16,Nat.mod_lt _ (by decide)⟩ ⟨s,u⟩ nz
  have e := (F m).projection (F 16) (Nat.pow_dvd_pow 2 (show 16 ≤ m by omega)) (1 ⋆ (z%16)) (2^s)
  rw [←(F 16).mul_mod_left, (F m).projection (F 16)
    (Nat.pow_dvd_pow 2 (show 16 ≤ m by omega)) 1 (z%16), wCell F (by decide : 0<1) (by decide),
    wCell F x.1 x.2] at e
  have t := residue_at_signature (show 8 < m by omega) l
  have g := residue_agree_lower e (by decide : 9 ≤ 16)
  exact g.symm.trans t

end Q5Bounds.FiniteTable.JWindow
