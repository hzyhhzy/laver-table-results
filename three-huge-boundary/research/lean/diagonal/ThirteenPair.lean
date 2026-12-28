import ThirteenSeed

/-! The shifted high cut of row 13. No multiplication in a large table
is evaluated by normalization here. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem pushed_power {m a b i C : Nat} (crit : 2 ≤ signature m a)
    (b0 : act tables m b 0=1) (b1 : act tables m b 1=i) (bi : act tables m b i=C)
    (visible : act tables m a C<m) :
    (act tables m a i)^(act tables m a i) ≤ act tables m a C := by
  let f := act tables m a
  let p := (tables m).mul a b
  have p0 := act_application tables m a b 0
  have p1 := act_application tables m a b 1
  have pm := act_application tables m a b i
  have a0 := fixes_below_signature tables m a 0 (by omega)
  have a1 := fixes_below_signature tables m a 1 (by omega)
  rw [a0,b0,a1] at p0
  rw [a1,b1] at p1
  rw [bi] at pm
  have fit : act tables m p (f i)<m := Nat.lt_of_le_of_lt (Nat.le_of_eq pm) visible
  have lower := exponential_growth tables m p (f i) p0 fit
  change act tables m p 1=f i at p1
  change act tables m p (f i)=f C at pm
  rw [p1,pm] at lower
  exact lower

theorem thirteen_cut_at {m : Nat} (lo : 256≤m) (hi : m≤256^256) :
    (tables m).mul 13 (2^16)=0 := by
  let D := (tables m).mul 13 14
  have h0 := act_from_low tables m 13 0 _ 1 (by omega) (LowProducts.v13_1 _) (by decide) (by decide)
  have h1 := act_from_low tables m 13 1 _ 4 (by omega) (LowProducts.v13_2 _) (by decide) (by decide)
  have h4 := thirteen_four.at_le lo
  have k1 := act_from_low tables m 14 1 _ 4 (by omega) (LowProducts.v14_2 _) (by decide) (by decide)
  have k4 : act tables m 14 4=16 := fourteen_four.at_le (by omega)
  have sig : signature m D=4 := by
    rw [show D=(tables m).mul 13 14 from rfl, signature_mul,
      signature_lift (by omega : 9≤m) (by decide : signature 9 14<9),
      show signature 9 14=1 by decide, h1]
  have e : act tables m D 4=256 := by
    have u := act_application tables m 13 14 1
    rwa [h1,k1,h4] at u
  have out : act tables m D 256=act tables m 13 16 := by
    have u := act_application tables m 13 14 4
    rwa [h4,k4] at u
  apply zero_of_act
  rw [←out]
  apply Nat.le_antisymm (act_le ..)
  apply Nat.le_of_not_gt; intro fail
  have p := pushed_power (by omega : 2≤signature m D) h0 h1 h4 fail
  rw [e] at p
  exact Nat.not_lt_of_ge (Nat.le_trans hi p) fail

theorem pair13_step_high {t : Nat} (lo : 256≤t) (hi : t≤256^256) (pair : Pair13 t) :
    Pair13 (t+1) := by
  have size : 65536≤2^t := Nat.pow_le_pow_right (by decide : 0<2) (show 16≤t by omega)
  have short : ∃ x, x<256 ∧ (tables t).mul 13 (2^x)=0 := ⟨16,by decide,thirteen_cut_at lo hi⟩
  have base : (tables t).mul 13 1=14 := ((tables t).mul_one _).trans (Nat.mod_eq_of_lt (by omega))
  have both (p : Nat) (hp : (tables t).FirstZero 13 p) : 2 < p := by
    have z := hp.2.1
    have l := hp.1
    have h := (pair.products (by omega)).1
    by_cases e : p=1
    · rw [e,base] at z; omega
    by_cases e : p=2
    · rw [e,h] at z; omega
    omega
  apply pair.step (by omega)
  · rw [←base]
    exact protect_prefix native_four thirteen_four (by decide) (by decide)
      (fun p hp => Nat.lt_trans (by decide) (both p hp)) short
  · rw [←(pair.products (by omega)).1]
    exact protect_prefix native_four thirteen_four (by decide) (by decide) both short

theorem pair13 {t : Nat} (lo : 16≤t) (hi : t≤256^256+1) : Pair13 t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases l : t≤256
    · exact pair13_low lo (by omega)
    · exact pair13_step_high (by omega) (Nat.le_of_succ_le_succ hi) (ih (by omega) (Nat.le_of_succ_le hi))

theorem two_target_constants :
    entry (targetIndex+1) 13 2=65520 ∧ entry (targetIndex+1) 13 3=65534 := by
  have c : 16≤targetIndex+1 := by rw [targetIndex_eq]; decide
  rw [← canonical_mul,← canonical_mul]
  exact (pair13 c (by rw [targetIndex_eq];exact Nat.le_refl _)).products c

#print axioms two_target_constants
end Gamma11
