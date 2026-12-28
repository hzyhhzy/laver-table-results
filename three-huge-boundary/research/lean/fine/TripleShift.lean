import TripleWord
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

variable {N n : Nat}

/-- Three blocks of congruence give a translation on two full blocks
of input indices, including those strictly above the dyadic endpoint. -/
theorem triple_shift (family : BinaryFamily) (m N : Nat) (n : Nat) (hn : N=2^n)
    (hcap : 3*N < m) (hi : i < 2*N) : act family m (2^N-1) i = N+i := by
  have hN : 0<N := by rw [hn];exact Nat.two_pow_pos _
  let p := 2 ^ N
  have hp : 0 < p := Nat.two_pow_pos N
  have square : p * p = 2 ^ (2 * N) := by rw [Nat.two_mul, Nat.pow_add]
  have squareCap : p * p < 2 ^ m := by rw [square]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have pBound : p ≤ p * p := by
    have he := Nat.mul_le_mul_left p (show 1 ≤ p by omega)
    simpa only [Nat.mul_one] using he
  have pcap : p < 2 ^ m := by omega
  have pred : p - 1 + 1 = p := by omega
  have seq : ∀ r, 0 < r → r ≤ 2^(2*N) →
      congruent m (3 * N) (p * r) ((family m).mul (p - 1) r) := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
        intro hr hrp
        by_cases hz : r = 0
        · subst r
          rw [Nat.mul_one, (family m).mul_one, pred, Nat.mod_eq_of_lt pcap]
          exact congruent_refl _ _ _
        · have hrpos : 0 < r := by omega
          have flat := triple_flatten family m N hN hcap n hn hrpos (by omega : r < 2^(2*N))
          have transported := congruent_mul family m (ih hrpos (by omega))
            (congruent_refl m (3 * N) p)
          have combined := congruent_trans flat transported
          have recurrence := (family m).row_recurrence (p - 1) r
          rw [pred] at recurrence
          rw [← recurrence] at combined
          exact combined
  have residue := seq (2^i) (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) hi.le)
  have sig : signature m (p * 2^i) = N+i := by
    dsimp [p];rw [←Nat.pow_add,signature_pow m (N+i) (by omega)]
  have eq := signature_agree_below (m:=m) (r:=3*N) hcap.le
    (show p * 2^i % 2^(3*N) = (family m).mul (p-1) (2^i) % 2^(3*N) from
      by simpa only [congruent,Nat.min_eq_left hcap.le] using residue)
    (by rw [sig];omega)
  rw [sig,signature_mul,signature_pow m i (by omega)] at eq
  exact eq.symm

theorem full_shift (F : BinaryFamily) (hn : N=2^n) (hi : i < 2*N)
    (cap : N+i < m) : act F m (2^N-1) i = N+i := by
  let M := m+3*N+1
  have eq := triple_shift F M N n hn (by dsimp [M];omega) hi
  have live : act F m (2^N-1) i < m := by
    by_contra! bad
    have h := (le_act_iff F M (2^N-1) i m (by dsimp [M];omega)).2
      ((le_act_iff F m (2^N-1) i m le_rfl).1 bad)
    omega
  exact (liveExtend (by dsimp [M];omega : m ≤ M) live).symm.trans eq

#print axioms full_shift

end Q5Bounds.FiniteTable.JWindow
