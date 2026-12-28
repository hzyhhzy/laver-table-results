import SmallNative
/-! Two low products replacing the restrictions of mapped embeddings.
All heights through degree 257 are treated without the wide guard. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

def Pair13 (t : Nat) : Prop :=
  (tables t).mul 14 14=65520 ∧ (tables t).mul 65520 14=65534

theorem Pair13.initial : Pair13 16 := by
  constructor
  · exact (stretch_row (by decide) (by decide) four_stretch 14 (by decide)).trans (by decide)
  · have a : (tables 17).mul 65520 14 = 65534 :=
      gap_prefix tables (by decide : 4<16) 14 (by decide) (by decide)
    have proj := (tables 17).projection (tables 16) (Nat.pow_dvd_pow 2 (by decide : 16≤17)) 65520 14
    rw [a] at proj
    exact proj.symm

theorem Pair13.step {t : Nat} (old : Pair13 t) (ht : 16≤t)
    (odd : Protected t 4 13 14) (even : Protected t 4 13 65520) :
    Pair13 (t+1) := by
  have size : 65536≤2^t := Nat.pow_le_pow_right (by decide : 0<2) ht
  have short : NativeBound (4*4) 4 (2^4-2-1) :=
    fun i lo hi => zero_down tables (by decide : 4*4≤256) (native_four i lo hi)
  constructor
  · have finish : (tables t).mul 14 (13+1) = 0 + repeatBits 4 4 (13+1) :=
      old.1.trans (by decide)
    have result := lift_carry finite_blocks (by decide : 0<4) (by decide : 0<4)
      (by decide : 2≤4) (by decide) ht ⟨2,rfl⟩ (Nat.dvd_zero _) (Nat.dvd_zero _)
      (by omega : 14<2^t) (by decide) (by decide : 13+1<2^4) finish
      four_stretch fourteen_four short odd
    exact result.trans (by decide)
  · exact lift_flat even (by omega) (by decide) (by decide) old.2

theorem Pair13.products {t : Nat} (old : Pair13 t) (ht : 16≤t) :
    (tables t).mul 13 2=65520 ∧ (tables t).mul 13 3=65534 := by
  have size : 65536≤2^t := Nat.pow_le_pow_right (by decide : 0<2) ht
  have base : (tables t).mul 13 1=14 := ((tables t).mul_one 13).trans (Nat.mod_eq_of_lt (by omega))
  have second : (tables t).mul 13 2=65520 := by
    rw [(tables t).row_recurrence 13 1,base]; exact old.1
  refine ⟨second,?_⟩
  rw [(tables t).row_recurrence 13 2,second]; exact old.2

theorem pair13_low {t : Nat} (lo : 16≤t) (hi : t≤257) : Pair13 t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t+1=16
    · rw [e]; exact Pair13.initial
    have l : 16≤t := by omega
    have size : 65536≤2^t := Nat.pow_le_pow_right (by decide : 0<2) l
    exact (ih l (by omega)).step l
      (protect_low (by omega) native_four (by decide) (by omega))
      (protect_low (by omega) native_four (by decide) (by omega))

theorem thirteen_four : Reading 13 4 256 := by
  apply reading_of_visible (by decide : 256<257)
  have h := act_application tables 257 13 3 2
  have z := (pair13_low (by decide : 16≤257) (by decide)).products (by decide)
  rw [z.2, thirteen_two.at_le (by decide), act_from_low tables 257 3 2 _ 4 (by decide)
    (LowProducts.v3_4 _) (by decide) (by decide)] at h
  exact h.symm.trans ((special_last_image finite_blocks 2).at_le (by decide))

theorem twelve_four : Reading 12 4 256 := by
  apply reading_of_visible (by decide : 256<257)
  rw [across_four (by decide),act_from_low tables 257 12 2 _ 4 (by decide)
    (LowProducts.v12_4 _) (by decide) (by decide)]
  exact thirteen_four.at_le (by decide)

theorem eleven_two : Reading 11 2 256 := by
  apply reading_of_visible (by decide : 256<257)
  rw [across_two (by decide),act_from_low tables 257 11 1 _ 4 (by decide)
    (LowProducts.v11_2 _) (by decide) (by decide)]
  exact twelve_four.at_le (by decide)

#print axioms thirteen_four
#print axioms eleven_two
end Gamma11
