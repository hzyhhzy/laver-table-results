import BlockCheck
import Mathlib.Data.Nat.Basic
import Q5Bounds.Q5.Lower.AtlasDyadic
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul


private theorem cell16 (F : BinaryFamily) {x : Nat} (hx : 0 < x)
    (lt : x < 65536) (b : Nat) : (F 16).mul x b = lowerCell x b := by
  unfold lowerCell
  rw [← A17.correct (F 17) A17.verified x hx (by unfold A17.N;omega) b]
  exact ((F 17).projection (F 16) (Nat.pow_dvd_pow 2 (by decide : 16 ≤ 17)) x b).symm

private theorem readCell (hm : 16 ≤ m)
    (ha : 0 < a % 65536) {x : Nat} (hx : x = a % 65536)
    {i y : Nat} (small : y < 16)
    (data : hit x (2^i) (2^y) = true) : f a i = y := by
  have lt : x < 65536 := by rw [hx]; exact Nat.mod_lt _ (by decide)
  have pos : 0 < x := hx.symm ▸ ha
  have h : (F m).mul a (2^i) % 2^16 = (entry x (2^i)) % 2^16 := by
    rw [(F m).projection (F 16) (Nat.pow_dvd_pow 2 hm)]
    rw [← (F 16).mul_mod_left a,show a % 2^16 = x from hx.symm,cell16 F pos lt]
    rfl
  have h₁ := residue_agree_lower h (show y+1 ≤ 16 by omega)
  have h₂ : entry x (2^i) % 2^(y+1) = 2^y := by
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.eq_of_beq_eq_true data
  have ne := Nat.pow_lt_pow_right (by decide : 1<2) (by omega : y<y+1)
  have t : signature (y+1) ((F m).mul a (2^i)) = y :=
    (signature_mod_eq (h₁.trans (h₂.trans (Nat.mod_eq_of_lt ne).symm))).trans
      (signature_pow _ _ (by omega))
  exact (signature_lift (by omega : y+1 ≤ m) (by omega : signature (y+1) ((F m).mul a (2^i)) < y+1)).trans t

private theorem readHead (hm : 16 ≤ m)
    (ha : 0 < a % 65536) {x s : Nat} (hx : x = a % 65536)
    (small : s ≤ 8) (data : headFour x (2^s) = true) :
    f a 0 = s ∧ f a 1 = s+1 ∧ f a 2 = s+2 ∧ f a 3 = s+3 := by
  simp only [headFour, Bool.and_eq_true] at data
  obtain ⟨⟨⟨a0,a1⟩,a2⟩,a3⟩ := data
  refine ⟨readCell hm ha hx (by omega) a0, readCell hm ha hx (by omega) ?_,
    readCell hm ha hx (by omega) ?_,readCell hm ha hx (by omega) ?_⟩
  · rw [Nat.pow_add,Nat.mul_comm];exact a1
  · rw [Nat.pow_add,Nat.mul_comm];exact a2
  · rw [Nat.pow_add,Nat.mul_comm];exact a3

private theorem readLive (hm : 16 ≤ m) (hx : 0 < a % 65536)
    (hl : f a i < 16) : Nat.beq (lowerCell (a % 65536) (2^i)) 0 = false := by
  rw [← cell16 F hx (Nat.mod_lt a (by decide))]
  change Nat.beq ((F 16).mul (a % 2^16) (2^i)) 0 = false
  rw [(F 16).mul_mod_left]
  have h0 := mt (le_act_iff F m a i 16 hm).2 hl.not_ge
  cases e : Nat.beq ((F 16).mul a (2^i)) 0
  · rfl
  · exact False.elim (h0 (Nat.eq_of_beq_eq_true e))

theorem classify (hm : 16 ≤ m) (live : f a 4 < 16) :
    (f a 0 = 0 ∨ f a 0 = 4 ∨ f a 0 = 8) ∧
    f a 1 = f a 0 + 1 ∧ f a 2 = f a 0 + 2 ∧ f a 3 = f a 0 + 3 ∧
    (f a 8 < 16 → f a 0 = 0 ∧ f a 7 = 7 ∧ (f a 12 < 16 → f a 11 = 11)) := by
  by_cases h : a % 65536 = 0
  · have lt : 16 ≤ signature m a := (le_signature m a 16 hm).2 h
    have fix {i : Nat} (li : i < 16) : f a i = i := fixes_below_signature F m a i (by omega)
    rw [fix (i:=0) (by decide),fix (i:=1) (by decide),fix (i:=2) (by decide),
      fix (i:=3) (by decide),fix (i:=7) (by decide),fix (i:=11) (by decide)]
    exact ⟨.inl rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,fun _ => rfl⟩⟩
  have ha := Nat.pos_of_ne_zero h
  have full : blockClassifier (a%65536) = true := blockCheck _ ha (Nat.mod_lt a (by decide))
  have l4 := readLive hm ha live
  rw [blockClassifier, strict_eq, show 16=(2:Nat)^4 by decide,l4] at full
  simp only [cond_false,Bool.and_eq_true,Bool.or_eq_true] at full
  obtain ⟨head,tail⟩ := full
  have sh : ∃ s, (s = 0 ∨ s = 4 ∨ s = 8) ∧ headFour (a%65536) (2^s) = true := by
    rcases head with ((h0|h4)|h8)
    · exact ⟨0,.inl rfl,h0⟩
    · exact ⟨4,.inr (.inl rfl),h4⟩
    · exact ⟨8,.inr (.inr rfl),h8⟩
  obtain ⟨s,ss,hd⟩ := sh
  obtain ⟨a0,a1,a2,a3⟩ := readHead (F:=F) hm ha rfl (by omega : s≤8) hd
  refine ⟨by rwa [a0],by rwa [a0],by rwa [a0],by rwa [a0],?_⟩
  intro h8
  have fail8 : Nat.beq (lowerCell (a % 65536) 256) 0 = false := readLive hm ha h8
  obtain ⟨⟨t0,t7⟩,t12⟩ := tail.resolve_left (by rw [fail8]; decide)
  refine ⟨readCell hm ha rfl (by decide) t0,readCell hm ha rfl (by decide) t7,?_⟩
  intro h12
  have fail12 : Nat.beq (lowerCell (a % 65536) 4096) 0 = false := readLive hm ha h12
  exact readCell hm ha rfl (by decide) (t12.resolve_left (by rw [fail12];decide))

#print axioms classify
end Q5Bounds.FiniteTable.JWindow
