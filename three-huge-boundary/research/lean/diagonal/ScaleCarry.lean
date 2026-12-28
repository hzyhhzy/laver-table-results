import RunCarry
/-! Use a wider inner scale when an entire block follows the
trailing ones. The original row and the multiplication do not change. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable
namespace Carry
variable {n r t : Nat} (c : Carry n t r)

theorem natural_alignment : 2^(n*n^c.m) ∣ c.D := by
  have h := c.gap 1 (Nat.dvd_mul_right 2 c.q)
  rwa [Nat.pow_one,Nat.mul_comm (n^c.m)] at h

theorem transfer (sq : SquareWidth n) {v : Nat} (vp : 0<v)
    (large : SquareWidth (n^v)) (multiple : v∣c.m) (gap : 2^v∣2*c.q)
    (gate : Protected t (n^v) (grow n) ((tables t).mul (grow n) r)) :
    (tables (t+1)).mul ((tables t).mul (grow n) r) (grow n+1) =
      (tables t).mul (grow n) (r+1) := by
  let A := (tables t).mul (grow n) r
  have ep : grow n + 1 = 2^n-2 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) sq.two
    unfold grow; omega
  have big := c.gap v gap
  rw [Nat.mul_comm (n^c.m)] at big
  have older := c.fits
  rw [Nat.pow_succ, Nat.mul_comm] at older
  have size : 4≤2^n := Nat.pow_le_pow_right (by decide : 0<2) sq.two
  have fit : grow n+1<2^n := by omega
  have next : (tables t).mul A (grow n+1) = (tables t).mul (grow n) (r+1) :=
    ((tables t).row_recurrence _ _).symm
  rcases Nat.eq_zero_or_pos c.m with mz|mp
  · have prior : A = c.D := by
      change (tables t).mul (grow n) r = c.D
      rw [c.before,mz]; simp
    have finish : (tables t).mul (grow n) (r+1)=A+(grow n+1) := by
      rw [c.after,mz,prior,ep]; simp
    rw [mz,Nat.pow_zero,Nat.mul_one] at big
    -- If D=0 the row A is zero, hence its lifted first segment is
    -- immediate. In all actual uses the degree is at least the guard.
    by_cases avail : n^v ≤ t
    · rw [finish]
      have nle : n≤n^v := by simpa using Nat.pow_le_pow_right sq.positive (show 1≤v from vp)
      exact lift_flat gate avail (show 2^(n^v) ∣ A by rw [prior]; exact big)
        (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) nle)) (next.trans finish)
    · have tiny := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_ge avail)
      have ad : A<2^t := (tables t).mul_lt ..
      have z : A=0 := by
        rcases Nat.eq_zero_or_pos A with h|h
        · exact h
        · have gt := Nat.le_of_dvd h (show 2^(n^v)∣A by rw [prior]; exact big)
          omega
      have nt : n≤t := by rw [mz,Nat.pow_zero,Nat.mul_one] at older; exact older
      have bnd := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_trans nt (Nat.le_succ _))
      change (tables (t+1)).mul A _=_
      rw [finish,z,(tables _).zero_mul,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨j,mj⟩ := multiple
    have jp : 0<j := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at mj; omega)
    have prod : n^c.m=(n^v)^j := by rw [←Nat.pow_mul,mj]
    have wge : n^v ≤ n^c.m := by
      rw [prod]; simpa using Nat.pow_le_pow_right large.positive (show 1≤j from jp)
    have read : Reading (2^(n^c.m)-2) (n^v) ((n^v)*(n^c.m)) := by
      rw [prod]; exact (large.readings j jp).2
    have short : NativeBound ((n^v)*(n^c.m)) (n^c.m) (2^(n^c.m)-2-1) := by
      rw [prod]; exact large.guard jp
    have post : (tables t).mul (grow n) (r+1)=c.D+repeatBits (n^c.m) n (grow n+1) := by
      rw [c.after,ep,repeatBits_penultimate _ _ sq.positive,Nat.pow_succ, Nat.mul_comm]
    rw [post]
    exact lift_carry finite_blocks large.positive sq.positive (Nat.le_trans large.two wge) wge
      older (sq.dyadic_pow _) (c.natural_alignment) big ((tables t).mul_lt ..) c.before fit
      (next.trans post) (sq.readings c.m mp).1 read short gate

include c in
theorem usual (sq : SquareWidth n)
    (gate : Protected t n (grow n) ((tables t).mul (grow n) r)) :
    (tables (t+1)).mul ((tables t).mul (grow n) r) (grow n+1) =
      (tables t).mul (grow n) (r+1) := by
  exact c.transfer sq (by decide : 0<1) (by rw [Nat.pow_one];exact sq) (Nat.one_dvd _)
    (Nat.dvd_mul_right 2 _) (by rw [Nat.pow_one]; exact gate)

end Carry
#print axioms Carry.transfer
end Gamma11
