import TripleSpan
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

theorem triple_flatten (family : BinaryFamily) (m N : Nat)
    (hN : 0 < N) (hcap : 3 * N < m) (n : Nat) (hn : N = 2^n)
    {r : Nat} (hr : 0 < r) (hrp : r < 2 ^ (2*N)) :
    congruent m (3 * N) (2 ^ N * (r + 1)) ((family m).mul (2 ^ N * r) (2 ^ N)) := by
  let p := 2 ^ N
  have hp : 0 < p := Nat.two_pow_pos N
  have square : p * p = 2 ^ (2 * N) := by rw [Nat.two_mul, Nat.pow_add]
  have cube : p * (p*p) = 2^(3*N) := by
    rw [square,show 3*N=N+2*N by omega,Nat.pow_add]
  have cubeCap : p*(p*p) < 2 ^ m := by rw [cube]; exact Nat.pow_lt_pow_right (by decide) hcap
  have prBound : p*r+p ≤ p*(p*p) := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left p (show r+1 ≤ p*p by omega)
  have pBound : p ≤ p * p := by
    have he := Nat.mul_le_mul_left p (show 1 ≤ p by omega)
    simpa only [Nat.mul_one] using he
  have sigBase : N ≤ signature m (p * r) := by
    apply (le_signature m (p * r) N (by omega)).mpr
    exact Nat.mul_mod_right _ _
  have main : ∀ s, 0 < s → s ≤ p →
      congruent m (3 * N) (p * r + s) ((family m).mul (p * r) s) := by
    intro s
    induction s with
    | zero => omega
    | succ s ih =>
        intro hs hsp
        by_cases hz : s = 0
        · subst s
          rw [(family m).mul_one, Nat.mod_eq_of_lt (by omega)]
          exact congruent_refl _ _ _
        · have hspos : 0 < s := by omega
          have hslt : s < p := by omega
          have low : (p * r + s) % p = s := by
            rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hslt]
          have cutoff : 3*N ≤ act family m (p*r+s) (signature m (p*r)) := by
            by_cases big : (p*r) % 2 ^ (2*N) = 0
            · have sig := (le_signature m (p*r) (2*N) (by omega)).2 big
              have lo : signature m (p*r+s) < N := by
                by_contra! bad
                have h := (le_signature m _ N (by omega)).1 bad
                rw [low] at h
                omega
              have eq : 2*N = 2^(n+1) := by rw [hn,Nat.pow_succ,Nat.mul_comm]
              have cut := act_mono family m (p*r+s) sig
              by_contra! fail
              have live : act family m (p*r+s) (2^(n+1)) < m := by rw [←eq];omega
              have l := forceDyadic (show signature m (p*r+s) < 2^(n+1) by omega) live
              rw [← eq] at l
              omega
            · have res : (p*r) % 2^(2*N) = p*(r%p) := by
                rw [← square,Nat.mul_mod_mul_left]
              have rr : 0 < r%p := by
                by_contra! zero
                rw [res,show r%p=0 by omega,Nat.mul_zero] at big
                contradiction
              have pos : p ≤ p*(r%p) := by
                simpa only [Nat.mul_one] using Nat.mul_le_mul_left p rr
              have inc : p*(r%p) + p ≤ p*p := by
                simpa only [Nat.mul_succ] using Nat.mul_le_mul_left p (Nat.mod_lt r hp)
              have high : p < (p*r+s) % 2^(2*N) := by
                rw [←Nat.mod_add_mod,res,Nat.mod_eq_of_lt (by omega : p*(r%p)+s < 2^(2*N))]
                omega
              have bound := triple_from_anchors family m n (by omega)
                (dyadic_anchors family n m (by omega))
              rw [← hn] at bound
              have hb := (bound (p*r+s) (by rw [low];omega)).2 high
              exact hb.trans (act_mono family m _ sigBase)
          have step := flatten_step family m (a := p * r) (word := p * r + s)
            (tail := s) (c := 1) (ih hspos (by omega)) cutoff
          rw [(family m).mul_one, Nat.mod_eq_of_lt (by omega),
            (family m).mul_one, Nat.mod_eq_of_lt (by omega)] at step
          simpa only [Nat.add_assoc] using step
  simpa only [Nat.mul_succ] using main p hp (Nat.le_refl _)

#print axioms triple_flatten

end Q5Bounds.FiniteTable.JWindow
