import ScaleCarry
/-! The short width at the first diagonal. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem power_self_ge {n : Nat} (np : 0<n) : n≤n^n := by
  simpa using Nat.pow_le_pow_right np (show 1≤n from np)

theorem native_segments {B n : Nat} (sq : SquareWidth n) (native : NativeBound B n (grow n))
    (L : Nat) : Segments n L (B+1) := by
  intro t _ limit old h hl per k kh fit r rp small
  obtain ⟨c,_⟩ := get_carry old sq.positive (by omega : k≤L) fit small
  have high := Nat.pow_le_pow_right (by decide : 0<2) kh
  have nz := per.2.2 r rp (by omega)
  exact c.usual sq (protect_low (Nat.le_of_lt_succ limit) native
    (Nat.pos_of_ne_zero nz) ((tables t).mul_lt ..))

def Dia (n : Nat) := PowerRow n (n+1) (n^n+1)

theorem dia_of_native {n : Nat} (sq : SquareWidth n) (bound : NativeBound (n^n) n (grow n)) :
    Dia n :=
  (native_segments sq bound (n+1)).propagate sq.two (Nat.zero_lt_succ _)
    (by rw [Nat.add_sub_cancel];exact Nat.le_refl _)
    (Nat.le_trans (power_self_ge sq.positive) (Nat.le_succ _)) (Nat.le_refl _)

theorem Dia.read {n : Nat} (row : Dia n) (sq : SquareWidth n) {i : Nat} (hi : i≤n) :
    Reading (grow n) i (n^i) :=
  PowerRow.read row sq.two (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le (Nat.pow_le_pow_right sq.positive hi))

theorem Dia.top {n : Nat} (row : Dia n) (sq : SquareWidth n) :
    Reading (grow n) n (n^n) := row.read sq (Nat.le_refl _)

theorem dia_four : Dia 4 := dia_of_native ⟨1,rfl⟩ native_four

#print axioms dia_four
end Gamma11
