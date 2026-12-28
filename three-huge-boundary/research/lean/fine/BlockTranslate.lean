import InnerBounds
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

variable {r w u t : Nat}

/-- A left translation whose entire interval [0,w] begins at tw. We
compose exact dyadic intervals, without any general bit-stretch theorem. -/
theorem blockTranslate (F : BinaryFamily) (t r : Nat) (hw : 2^r < m)
    (hc : 2*(t*2^r) < m) :
    ∃ a : Nat, ∀ i ≤ 2^r, act F m a i = t*2^r + i := by
  induction t using Nat.strongRecOn generalizing r with
  | ind t ih =>
    by_cases h : t = 0
    · subst t
      refine ⟨0, fun i hi => ?_⟩
      rw [Nat.zero_mul,Nat.zero_add]
      apply fixes_below_signature
      rw [signature_zero]
      omega
    let q := t / 2
    have lt : q < t := by unfold q;omega
    have ts : t = 2*q ∨ t = 2*q+1 := by unfold q;omega
    have eq : q*2^(r+1) = (2*q)*2^r := by
      rw [Nat.pow_succ,Nat.mul_comm (2^r) 2,Nat.mul_comm 2 q,Nat.mul_assoc]
    have wh : 2*2^r < m := by
      have h' := Nat.mul_le_mul_right (2^r) (show 1 ≤ t by omega)
      rw [Nat.one_mul] at h'
      omega
    have wh' : 2^(r+1) = 2*2^r := by rw [Nat.pow_succ,Nat.mul_comm]
    have qh : 2*(q*2^(r+1)) < m := by
      rw [eq]
      have h' := Nat.mul_le_mul_right (2^r) (show 2*q ≤ t by omega)
      omega
    obtain ⟨a,ha⟩ := ih q lt (r+1) (by omega) qh
    rcases ts with ts | ts
    · refine ⟨a,fun i hi => ?_⟩
      rw [ha i (by omega),eq,ts]
    · let e := 2^(2^r)-1
      obtain ⟨_,h0,h1⟩ := standard_segment F m r (by omega)
      rw [wh'] at h1
      refine ⟨(F m).comp a e,fun i hi => ?_⟩
      rw [act_composition, act_rigid F m e (2^r) h0 h1 wh hi,
        ha _ (by omega),eq,ts,Nat.succ_mul (2*q) (2^r),Nat.add_assoc]

theorem doubleSpan (hs : w = 2^r) (hc : 2*w < m)
    (live : f a (2*w) < m) : 2*f a w ≤ f a (2*w) + f a 0 := by
  obtain ⟨b,h⟩ := blockTranslate (m:=m) F 1 r (by omega)
    (by rw [Nat.one_mul]; omega)
  have b0 : f b 0 = w := by rw [h 0 (Nat.zero_le _),Nat.one_mul,Nat.add_zero,hs]
  have bw : f b w = 2*w := by rw [h w hs.le,Nat.one_mul,←hs,Nat.two_mul]
  have x := act_application F m a b 0
  have y := act_application F m a b w
  rw [b0] at x
  rw [bw] at y
  have d := act_distance F m (a ⋆ b) (act_mono F m a (Nat.zero_le w))
    (y.trans_lt live)
  rw [x,y] at d
  omega
#print axioms blockTranslate
#print axioms doubleSpan

end Q5Bounds.FiniteTable.JWindow
