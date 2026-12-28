import Hinge
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

/-- A single successful factorisation on graph key (t,1) already
forces a lower bound on the critical point of the middle row. -/
theorem keyBound {G x T : Nat} (ht : T ≤ m) (lo : 2 ≤ T)
    (hi : 1 ≤ signature m G) (agree : congruent m T (G ⋆ x) 2) :
    T ≤ signature m G := by
  have lt : 2 < 2^T := Nat.lt_of_lt_of_le (show 2 < 2^2 by decide)
    (Nat.pow_le_pow_right (by decide) lo)
  unfold congruent at agree
  rw [Nat.min_eq_left ht,(F m).projection (F T) (Nat.pow_dvd_pow 2 ht),
      Nat.mod_eq_of_lt lt] at agree
  have grow := (F T).row_grows (G % 2^T) x (Nat.mod_lt _ (by omega))
  rw [(F T).mul_mod_left,agree] at grow
  apply (le_signature m G T ht).mpr
  have e : G % 2^1 = 0 := (le_signature m G 1 (by omega)).mp hi
  have eq := Nat.mod_mod_of_dvd G (Nat.pow_dvd_pow 2 (show 1 ≤ T by omega))
  change G % 2 = 0 at e
  change G % 2 ^ T % 2 = G % 2 at eq
  omega

theorem oneKey {G : Nat} (hm : 17 ≤ m)
    (hi : 1 ≤ signature m G) (lo : signature m G < 8) :
    ¬ ∃ x, congruent m (j 3) (G ⋆ x) (1 ⋆ 1) := by
  rintro ⟨x,h⟩
  have jj : (1 : Nat) ⋆ 1 = 2 := mul_next_small F m 1 (by omega) (by decide)
  have j3 : j 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  rw [jj,j3] at h
  exact (Nat.not_le.mpr lo) (keyBound (by omega) (by decide) hi h)

theorem gapMiss {F : BinaryFamily} {m f0 G r t : Nat}
    (jump : r ≤ 7) (sig : signature m G = r) (hn : 8 ≤ act F m G r)
    (lo : act F m f0 7 < act F m ((F m).mul f0 1) t)
    (hi : act F m ((F m).mul f0 1) t < act F m f0 8) :
    ¬ ∃ z, act F m ((F m).mul f0 G) z = act F m ((F m).mul f0 1) t := by
  rintro ⟨z,h⟩
  by_cases cs : z < act F m f0 r
  · have fixed := fixes_below_signature F m ((F m).mul f0 G) z (by
      rw [signature_mul,sig]; exact cs)
    have bound := cs.trans_le (act_mono F m f0 jump)
    exact Nat.lt_irrefl _ ((lo.trans_eq (h.symm.trans fixed)).trans bound)
  · have bound := act_mono F m ((F m).mul f0 G) (Nat.le_of_not_lt cs)
    rw [act_application,h] at bound
    exact (Nat.not_le.mpr hi) ((act_mono F m f0 hn).trans bound)

#print axioms oneKey
#print axioms gapMiss

end Q5Bounds.FiniteTable.JWindow
