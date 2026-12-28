import SmallNative
/-! Binary digit repetition at all powers of any width 2^(2^e). -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

def SquareWidth (n : Nat) := ∃ e : Nat, n=2^(2^e)

namespace SquareWidth
variable {N : Nat}
theorem two (sq : SquareWidth N) : 2≤N := by
  obtain ⟨e,rfl⟩ := sq
  exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.two_pow_pos e)

theorem positive (sq : SquareWidth N) : 0<N := Nat.lt_of_lt_of_le (by decide : 0<2) sq.two

theorem dyadic (sq : SquareWidth N) : IsDyadic N := by
  obtain ⟨e,rfl⟩ := sq
  exact ⟨2^e,rfl⟩

theorem dyadic_pow (sq : SquareWidth N) (a : Nat) : IsDyadic (N^a) := by
  obtain ⟨v,rfl⟩ := sq.dyadic
  exact ⟨v*a,(Nat.pow_mul 2 v a).symm⟩

theorem power (sq : SquareWidth N) (e : Nat) : SquareWidth (N^(2^e)) := by
  obtain ⟨j,rfl⟩ := sq
  exact ⟨j+e,by rw [Nat.pow_add, Nat.pow_mul 2 (2^j) (2^e)]⟩

theorem next (sq : SquareWidth N) : SquareWidth (N^N) := by
  obtain ⟨e,he⟩ := sq.dyadic
  exact he.symm ▸ sq.power e

theorem bridges (sq : SquareWidth N) : AllUpperBridges N := by
  obtain ⟨j,rfl⟩ := sq
  exact double_width_bridges finite_blocks j

theorem caps (sq : SquareWidth N) (k : Nat) (fit : k≤N) :
    StretchHomAt N k ∧ StretchWithTop N k := by
  have space := Nat.mul_le_mul_left N sq.two
  rw [Nat.mul_two] at space
  exact ⟨native_stretch_hom finite_blocks sq.dyadic sq.two
      (sq.bridges (N*N+1) (by omega)) fit,
    native_stretch_with_top finite_blocks sq.dyadic sq.two sq.bridges fit⟩

theorem all_caps {N : Nat} (sq : SquareWidth N) (m : Nat) (mp : 0<m) :
    StretchHomAt (N^m) N ∧ StretchWithTop (N^m) N := by
  have np := sq.positive
  induction m using Nat.strongRecOn with
  | ind m ih =>
    let b := 2^m.log2
    have bp : 0<b := Nat.two_pow_pos _
    have bm : b≤m := Nat.log2_self_le (by omega)
    have limit := Nat.lt_log2_self (n:=m)
    rw [Nat.pow_succ] at limit
    change m<b*2 at limit
    by_cases last : m=b
    · have ge : N≤N^b := by simpa using Nat.pow_le_pow_right np (show 1≤b from bp)
      exact last ▸ (sq.power m.log2).caps N ge
    · let r := m-b
      have rp : 0<r := by dsimp [r]; omega
      have low := ih r (by dsimp [r]; omega) rp
      have permitted : N*N^r≤N^b := by
        rw [Nat.mul_comm,← Nat.pow_succ]
        exact Nat.pow_le_pow_right np (by dsimp [r]; omega)
      have high := (sq.power m.log2).caps (N*N^r) permitted
      have product : N^r*N^b=N^m := by
        rw [← Nat.pow_add,Nat.sub_add_cancel bm]
      have up : 0<N^r := Nat.pow_pos np
      have vp : 0<N^b := Nat.pow_pos np
      exact product ▸ And.intro (stretch_hom_compose up vp low.1 high.1)
        (compose_stretch_with_top up vp low.2 high.2)


theorem readings {N : Nat} (sq : SquareWidth N) (m : Nat) (mp : 0<m) :
    StretchHomAt (N^m) N ∧ Reading (2^(N^m)-2) N (N*N^m) := by
  obtain ⟨old,top⟩ := sq.all_caps m mp
  have read := capped_stretch_action (Nat.pow_pos sq.positive) sq.positive top
  exact ⟨old,reading_of_visible (Nat.lt_succ_self _) read⟩

theorem square_bound (sq : SquareWidth N) : NativeBound (N*N) N (2^N-2) := by
  have p := sq.positive
  have room : N<N*N := by
    simpa only [Nat.mul_one] using
      Nat.mul_lt_mul_of_pos_left (show 1<N by exact sq.two) p
  intro a lo hi
  have below : a < 2^N := by omega
  have h := shifted_period_bound finite_blocks sq.two sq.dyadic (Nat.dvd_zero _)
    (by omega : 0+N≤N*N) room (Nat.le_refl _) (by omega : N*N≤0+N*N+1)
    (sq.bridges _ room) a a lo hi (by simp [Nat.mod_eq_of_lt below]) (by omega)
  exact (le_act_iff tables (N*N) a N _ (Nat.le_refl _)).mp h

#print axioms all_caps
#print axioms readings
#print axioms square_bound
end SquareWidth
end Gamma11
