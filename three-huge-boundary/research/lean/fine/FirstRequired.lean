import TripleShift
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

/-- The skipped classes at scale k are 0 and 1 modulo 2^k. -/
def ordinary (a k : Nat) : Prop := 2 ≤ a % 2^k

theorem rowOrdinary (lo : 2 ≤ k) (hi : k ≤ N) : ordinary (2^N-1) k := by
  have pos := Nat.two_pow_pos N
  have m : 2^N % 2^k = 0 := (pow_mod_zero_iff ..).mpr hi
  have s : (2^N-1+1) % 2^k = 0 := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2^N)]
  rw [←Nat.mod_add_mod] at s
  have l : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) lo
  unfold ordinary
  by_contra! e
  rw [Nat.mod_eq_of_lt (by omega : (2^N-1)%2^k+1<2^k)] at s
  omega

theorem ordinary_image (hn : N=2^n) (hx : N ≤ i)
    (hi : k ≤ N) (ord : ordinary a k) (live : f a i < m) :
    N+i ≤ f a i := by
  have t := (act_mono F m a hx).trans_lt live
  have nm : N < m := by
    by_contra! h
    have := act_mono F m a h
    have := le_act F m a m le_rfl
    omega
  have small : signature m a < N := by
    by_contra! hs
    have l := (le_signature m a k (by omega)).mp (hi.trans hs)
    unfold ordinary at ord
    omega
  rw [hn] at small t
  have lift := forceDyadic small t
  have length := act_distance F m a hx live
  rw [← hn] at lift
  omega

theorem firstRequired (F : BinaryFamily) (m : Nat) (hn : N=2^n)
    (hx : N ≤ i) (hy : i < 2*N) (lo : 2 ≤ k) (hi : k ≤ N) :
    (∃ a < 2^m, ordinary a k ∧ act F m a i < m) ↔ N+i < m := by
  constructor
  · rintro ⟨a,_,p,l⟩
    exact (ordinary_image hn hx hi p l).trans_lt l
  · intro h
    have l : 2^N < 2^m := Nat.pow_lt_pow_right (by decide) (by omega)
    exact ⟨2^N-1,(Nat.sub_le _ _).trans_lt l,rowOrdinary lo hi,(full_shift F hn hy h).trans_lt h⟩

#print axioms firstRequired

end Q5Bounds.FiniteTable.JWindow
