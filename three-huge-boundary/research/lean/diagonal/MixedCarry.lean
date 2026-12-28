import NativeDiagonal

/-! The first block which is not all ones is mixed or empty. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

private theorem enough_room {n m : Nat} (small : m<n*n) : m/n < n := by
  have np : 0<n := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at small; omega)
  exact (Nat.div_lt_iff_lt_mul np).mpr small

theorem align_carry {n m q r : Nat} (np : 0<n) (small : m<n*n)
    (eq : r+1=2^m*(2*q+1)) :
    (n∣m ∧ 2^n∣2*q) ∨
    ∃ s x, n∣s ∧ s+n≤n*n ∧ 0<x ∧ x≤2^n-2 ∧
      r%2^(s+n)=2^s*x+(2^s-1) := by
  let s := n*(m/n)
  let l := m%n
  let y := 2^l*(2*q+1)
  let z := y%2^n
  have sl : s+l=m := Nat.div_add_mod m n
  have ln : l<n := Nat.mod_lt m np
  have hv : n ∣ s := Nat.dvd_mul_right ..
  have sn : s+n≤n*n := by
    have v := Nat.mul_le_mul_left n (Nat.succ_le_of_lt (enough_room small))
    rwa [Nat.mul_succ] at v
  have yn : z ≠ 0 := by
    intro zero
    have sub := Nat.dvd_of_mod_eq_zero (show y%2^n=0 from zero)
    have div := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show l+1≤n from ln)) sub
    change 2^(l+1) ∣ 2^l*(2*q+1) at div
    rw [Nat.pow_succ] at div
    have bad : 2 ∣ (2*q+1) := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) div
    omega
  have zn : z<2^n := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases unit : z=1
  · have low : y%2=1 := by
      rw [← Nat.mod_mod_of_dvd _ (show 2∣2^n from Nat.pow_dvd_pow 2 np)]
      change z%2=1
      rw [unit]
    have l0 : l=0 := by
      by_cases pos : 0<l
      · have two : 2∣y := Nat.dvd_trans (Nat.pow_dvd_pow 2 pos) (Nat.dvd_mul_right ..)
        have := Nat.mod_eq_zero_of_dvd two
        omega
      · omega
    have sm : s=m := by omega
    left
    refine ⟨sm ▸ hv,?_⟩
    change 2^n ∣ 2*q
    have v : (2*q+1)%2^n=1 := by
      dsimp only [z,y] at unit
      rwa [l0,Nat.pow_zero,Nat.one_mul] at unit
    have div : 2^n∣(2*q+1)-(2*q+1)%2^n := Nat.dvd_sub_mod (2*q+1)
    rw [v,Nat.add_sub_cancel] at div
    exact div
  · right
    refine ⟨s,z-1,hv,sn,by omega,by omega,?_⟩
    have sp := Nat.two_pow_pos s
    have lo : 2^s≤2^s*z := Nat.le_mul_of_pos_right _ (by omega)
    have zlo := Nat.mul_lt_mul_of_pos_left zn sp
    have mod : (r+1)%2^(s+n)=2^s*z := by
      rw [eq,←sl,Nat.pow_add,Nat.mul_assoc,Nat.pow_add,Nat.mul_mod_mul_left]
    rw [←Nat.mod_add_mod] at mod
    rw [Nat.pow_add 2 s n] at mod ⊢
    have bound := Nat.mod_lt r (Nat.mul_pos sp (Nat.two_pow_pos n))
    have fit : r%(2^s*2^n)+1<2^s*2^n := by
      apply Nat.lt_of_not_ge
      intro bad
      rw [show r%(2^s*2^n)+1=2^s*2^n by omega,Nat.mod_self] at mod; omega
    rw [Nat.mod_eq_of_lt fit] at mod
    rw [Nat.mul_sub,Nat.mul_one]
    omega

theorem shifted_mixed_cut {n m q r : Nat} (sq : SquareWidth n) (small : m<n*n)
    (eq : r+1=2^m*(2*q+1)) :
    (n∣m ∧ 2^n∣2*q) ∨ (tables (n*n)).mul r (2^n)=0 := by
  rcases align_carry sq.positive small eq with short|⟨s,x,dv,inside,pos,hi,word⟩
  · exact Or.inl short
  right
  have room : n<n*n := by
    simpa only [Nat.mul_one] using
      Nat.mul_lt_mul_of_pos_left (show 1<n from sq.two) sq.positive
  have h := shifted_period_bound finite_blocks sq.two sq.dyadic dv inside room (Nat.le_refl _)
    (by omega : n*n≤s+n*n+1) (sq.bridges _ room) r x pos hi word (by omega)
  exact (le_act_iff tables (n*n) r n _ (Nat.le_refl _)).mp h

#print axioms shifted_mixed_cut
end Gamma11
