import IndexStretch
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

variable {t n r : Nat}

theorem liveExtend (hm : m ≤ n) (live : f a i < m) :
    act F n a i = f a i := by
  have low := (le_act_iff F n a i (f a i) (live.le.trans hm)).2
    ((le_act_iff F m a i (f a i) live.le).1 le_rfl)
  have hi : ¬ f a i + 1 ≤ act F n a i := fun h =>
    Nat.not_succ_le_self _ ((le_act_iff F m a i (f a i+1) live).2
      ((le_act_iff F n a i (f a i+1) (live.trans_le hm)).1 h))
  omega

/-- A critical index below B gives a doubled image at dyadic B.
There is no condition that 2B should fit into the current table. -/
theorem forceDyadic (sig : signature m a < 2^r)
    (live : f a (2^r) < m) : 2*2^r ≤ f a (2^r) := by
  let M := m+2*2^r+1
  have cap : 2*2^r < M := by dsimp [M]; omega
  have h : 2^r < m := by
    by_contra bad
    have := act_mono F m a (by omega : m ≤ 2^r)
    have := le_act F m a m le_rfl
    omega
  have nz : a % 2^(2^r) ≠ 0 := by
    intro eq
    exact sig.not_ge ((le_signature m a (2^r) h.le).mpr eq)
  have high := (anchors_to_bound F M r cap (dyadic_anchors F r M (by omega)) a nz).1
  rwa [liveExtend (by dsimp [M]; omega : m ≤ M) live] at high

/-- If the images cross B strictly before the dyadic input L, then
the image at L must reach twice B, or already be saturated. -/
theorem forceCross (lo : f a 0 < 2^r) (hi : 2^r ≤ f a (2^n-1))
    (live : f a (2^n) < m) : 2*2^r ≤ f a (2^n) := by
  have hm : 2^n < m := by
    by_contra bad
    have := act_mono F m a (by omega : m ≤ 2^n)
    have := le_act F m a m le_rfl
    omega
  obtain ⟨i,hi',hstart,hroot⟩ := adjacent_crossing
    (fun i => f a (2^n-2^i)) n (2^r) (by simpa only [Nat.pow_zero] using hi)
    (by simpa only [Nat.sub_self] using lo)
  obtain ⟨e,sig,_,enext⟩ := dyadic_anchors F n m hm i hi'
  have s : signature m (a ⋆ e) < 2^r := by
    rw [signature_mul,sig]
    exact hroot
  have upper := act_mono F m (a ⋆ e) hstart
  rw [act_application,enext] at upper
  exact (forceDyadic s (upper.trans_lt live)).trans upper

theorem beyondMidpoint (lo : 2^n < f a 0) (hi : f a 0 < 2^(n+1))
    (live : f a (2^n) < m) : 2*2^(n+1) ≤ f a (2^n) := by
  apply forceCross hi _ live
  have h := act_mono F m a (Nat.sub_le (2^n) 1)
  have d := act_distance F m a (Nat.zero_le _) (h.trans_lt live)
  rw [Nat.pow_succ]
  have p := Nat.two_pow_pos n
  omega

/-- A non-dyadic first jump cannot be followed by an almost exact
doubling. The excess is large even when the initial jump is 2^k-1. -/
theorem beyondDoubling (lo : 2^n < f a 0) (hi : f a 0 < 2^(n+1))
    (live : f a (f a 0) < m) : f a 0 + 3*2^n ≤ f a (f a 0) := by
  have d := act_distance F m a lo.le live
  have h := beyondMidpoint lo hi ((act_mono F m a lo.le).trans_lt live)
  rw [Nat.pow_succ] at h
  omega

theorem nonDyadicSuccessor (hm : 17 ≤ m) (hk : k+1 ≤ m)
    (lo : 2^n < j k) (hi : j k < 2^(n+1)) (live : j (k+1) < m) :
    j k + 3*2^n ≤ j (k+1) := by
  have j0 : j 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have j1 : j 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨r,s⟩ := indexPair F 1 hk
  rw [j0] at r
  rw [j1] at s
  let D := 1 ⋆ (2^k-1)
  have d : f D 0 = 0 := by
    apply fixes_below_signature
    unfold D
    rw [signature_mul]
    exact lt_of_lt_of_le (by omega : 0 < j 0) (act_mono F m 1 (Nat.zero_le _))
  have a0 := act_application F m D 1 0
  have ab := act_application F m D 1 1
  change f D 1 = j k at r
  change f D 2 = j (k+1) at s
  rw [d,j0,r] at a0
  rw [r,j1,s] at ab
  have lt' := beyondDoubling (lo.trans_eq a0.symm) (a0.trans_lt hi)
    (by rwa [a0,ab])
  rwa [a0,ab] at lt'

#print axioms forceCross
#print axioms nonDyadicSuccessor

end Q5Bounds.FiniteTable.JWindow
