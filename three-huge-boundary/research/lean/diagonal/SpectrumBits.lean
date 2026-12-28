import BlockPrefix

/-! A bit set in the native row omits its position from the image. This
turns the all-ones shift used in block lifting into a consequence of the
single block-boundary lemma. It also supplies the outer guard at index 254. -/

set_option autoImplicit false
set_option exponentiation.threshold 2048
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem extra_bit_after_ones {p w a : Nat}
    (ones : 2 ^ p ∣ a + 1) (above : 2 ^ p ≤ a) (below : a < 2 ^ (p+w+1)) :
    (tables (p+w+1)).mul a (2^w) = 0 := by
  let d := p+w+1
  have nz : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos p) above)
  have start : p ≤ act tables d a 0 := by
    apply (le_act_iff tables d a 0 p (by omega)).mpr
    rw [Nat.pow_zero, (tables p).mul_one, Nat.mod_eq_zero_of_dvd ones]
  let i := a.log2 - p
  have lo := (Nat.le_log2 nz).mpr above
  have hi := (Nat.log2_lt nz).mpr below
  have z : p + i = a.log2 := by dsimp [i]; omega
  have iw : i ≤ w := by omega
  apply zero_of_act
  change act tables d a w=d
  have hiw := act_le tables d a w
  by_cases cap : act tables d a w < d
  · have visible := Nat.lt_of_le_of_lt (act_mono tables d a iw) cap
    have first := act_distance tables d a (Nat.zero_le i) visible
    have last := act_distance tables d a iw cap
    have eqv : act tables d a i = a.log2 := by dsimp only [d] at *; omega
    have clear := act_residue_lt tables d a i visible
    rw [eqv, Nat.mod_eq_of_lt Nat.lt_log2_self] at clear
    exact False.elim (Nat.not_lt_of_le (Nat.log2_self_le nz) clear)
  · omega

theorem ones_shift_of_boundary (boundary : BlockBoundary) : OnesRowShift := by
  intro w p dyadic aligned
  let d := p + w + 1
  let q := 2 ^ p
  let P := 2 ^ w
  have qpos : 0 < q := Nat.two_pow_pos p
  have size : q * P = 2 ^ (p + w) := (Nat.pow_add 2 p w).symm
  have cap : q * P < 2 ^ d := size ▸ Nat.pow_lt_pow_succ (by decide)
  have succQ : q - 1 + 1 = q := by omega
  have rowValue (v : Nat) (pv : 1 ≤ v) (ve : v ≤ P) : (tables d).mul (q - 1) v = q * v := by
    induction v with
    | zero => omega
    | succ v ih =>
      have small := Nat.mul_le_mul_left q ve
      cases v with
      | zero =>
        have bound : q < 2 ^ d := by
          have hq := Nat.mul_le_mul_left q (Nat.two_pow_pos w)
          rw [Nat.mul_one] at hq
          exact Nat.lt_of_le_of_lt hq cap
        rw [(tables d).mul_one, succQ, Nat.mul_one, Nat.mod_eq_of_lt bound]
      | succ v =>
        let X := q * (v + 1)
        let Z := X + q - 1
        have next : X + q = q * (v + 2) := (Nat.mul_succ q _).symm
        have zsucc : Z + 1 = X + q := by dsimp [Z]; omega
        have qdiv : q ∣ Z + 1 := by rw [zsucc, next]; exact Nat.dvd_mul_right ..
        have qx : q ≤ X := by dsimp [X]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left q (show 1 ≤ v+1 by omega)
        have zb : q ≤ Z := by omega
        have za : Z < 2 ^ (p + w + 1) := calc
          Z < X + q := zsucc ▸ Nat.lt_succ_self _
          _ = q * (v + 2) := next
          _ < 2 ^ d := Nat.lt_of_le_of_lt small cap
        have prot := extra_bit_after_ones qdiv zb za
        obtain ⟨hit, _⟩ := boundary (d := d) dyadic aligned (show 2 ^ p ∣ X from Nat.dvd_mul_right ..) prot
        rw [(tables d).row_recurrence, ih (by omega) (by omega), succQ]
        exact hit.trans ((congrArg (fun z => z % 2 ^ d) next).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small cap)))
  exact reading_of_entry ((rowValue P (Nat.two_pow_pos _) (Nat.le_refl _)).trans size)

#print axioms ones_shift_of_boundary
end Gamma11
