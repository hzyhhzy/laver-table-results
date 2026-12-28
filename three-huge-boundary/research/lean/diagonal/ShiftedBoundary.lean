import OldSlices
import DenseDigits

/-! Dougherty II, Corollary 6.4 and the protected multiplication of
Lemma 6.7. The right endpoint of 6.3 suffices for both statements. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem shifted_action_bound (law : FiniteBlockLaw) {a s w : Nat}
    (dyadic : IsDyadic w) (multiple : w ∣ s) (aligned : 2^s ∣ a) (m : Nat) :
    act tables m (a+2^s-1) w ≤ act tables m a (s+w) := by
  let r := a+2^s-1
  let n := act tables m r w
  have bound : BlockBoundary := finite_block_iff_boundary.mp law
  have le : n ≤ m := act_le ..
  have z := (le_act_iff tables m r w n le).mp (Nat.le_refl _)
  have here := (bound dyadic multiple aligned z).2
  have high := shifted_period (ones_shift_of_boundary bound) dyadic multiple here z
  exact (le_act_iff tables m a (s+w) n le).mpr high

theorem guarded_shift_multiplication (law : FiniteBlockLaw)
    {m a s w : Nat} (dyadic : IsDyadic w) (multiple : w ∣ s) (aligned : 2^(s+w) ∣ a)
    (i : Nat) (guard : ∀ j, 2≤j → j≤i+1 → act tables m (a+2^s*j-1) w=m) :
    (tables m).mul (a+2^s-1) (i+1)=(a+2^s*(i+1))%2^m := by
  have pos := Nat.two_pow_pos s
  have next : a+2^s-1+1=a+2^s := by omega
  induction i with
  | zero => rw [(tables m).mul_one,next,Nat.mul_one]
  | succ i ih =>
    let B := a+2^s*(i+1)
    have aDiv : 2^s ∣ a := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right s w)) aligned
    have div : 2^s ∣ B := Nat.dvd_add aDiv (Nat.dvd_mul_right (2^s) (i+1))
    have plus : B+2^s=a+2^s*(i+1+1) := by rw [Nat.mul_succ,Nat.add_assoc]
    have protect := guard (i+1+1) (by omega) (Nat.le_refl _)
    rw [← plus] at protect
    have high := shifted_action_bound law dyadic multiple div m
    rw [protect] at high
    have zeroB := (le_act_iff tables m B (s+w) m (Nat.le_refl _)).mp high
    have zeroP := (le_act_iff tables m (B+2^s-1) w m (Nat.le_refl _)).mp (Nat.le_of_eq protect.symm)
    have block := law dyadic multiple div ((canonical_mul m _ _).symm.trans zeroP)
    have prev := ih (fun j lo hi => guard j lo (by omega))
    rw [(tables m).row_recurrence (a+2^s-1) (i+1),prev,(tables m).mul_mod_left,next]
    exact (add_period_background (y:=2^s) aligned zeroB).trans (block.trans (congrArg (fun z => z%2^m) plus))

#print axioms shifted_action_bound
#print axioms guarded_shift_multiplication
end Gamma11
