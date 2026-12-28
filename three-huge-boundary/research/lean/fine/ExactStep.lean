import DyadicNext
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

variable {c : Nat}

theorem rigidWord (z : f a 0 = c) (e : f a c = 2*c) (h : 2*c < m) :
    a % 2^(2*c+1) = 2^c-1 := by
  have cap : c < m := by omega
  have base : a % 2^c = 2^c-1 := by
    rw [act_zero] at z
    have r : (a+1) % 2^c = 0 := (le_signature m _ c cap.le).mp z.ge
    have p := Nat.two_pow_pos c
    have d := mod_succ_injective (a:=a) (b:=2^c-1) p
      (by rw [Nat.sub_add_cancel p, Nat.mod_self, r])
    rwa [Nat.mod_eq_of_lt (by omega : 2^c-1 < 2^c)] at d
  have block : ∀ i, i ≤ c+1 → a % 2^(c+i) = 2^c-1 := by
    intro i
    induction i with
    | zero => exact fun _ => base
    | succ i ih =>
      intro small
      have aff := act_rigid F m a c z e h (by omega : i ≤ c)
      have r := act_residue_lt F m a i (by omega)
      rw [aff] at r
      have eq := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (Nat.le_succ (c+i)))
      rw [Nat.mod_eq_of_lt r] at eq
      rw [Nat.add_succ,eq]
      exact ih (by omega)
  rw [Nat.two_mul,Nat.add_assoc]
  exact block _ le_rfl

private theorem sufficientDyadic {n : Nat} (d : c = 2^n) (h : 2*c < m)
    (w : a % 2^(2*c+1) = 2^c-1) : f a c = 2*c := by
  have p := Nat.two_pow_pos c
  have q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : c ≤ 2*c+1)
  have cong : congruent m (2*c+1) (2^c-1) a := by
    unfold congruent
    rw [Nat.min_eq_left h, w,Nat.mod_eq_of_lt (by omega : 2^c-1 < 2^(2*c+1))]
  have eq : f (2^c-1) c = 2*c := by
    have eq' : 2^(n+1) = 2*c := by rw [d,Nat.pow_succ,Nat.mul_comm]
    have u := (standard_segment F m n (eq'.trans_lt h)).2.2
    rwa [eq',←d] at u
  exact (congruent_read F m cong (eq.trans_lt (Nat.lt_succ_self _))).symm.trans eq

/-- Inspect one word in A_(2c+1). The test on the right does not require
the next period ever to exist. -/
theorem exactNext (hm : 17 ≤ m) (hk : k+1 ≤ m)
    (z : j k = c) (hc : 2 < c) (h : 2*c < m) :
    j (k+1) = 2*c ↔
      (∃ n : Nat, c = 2^n) ∧ (1 ⋆ (2^k-1)) % 2^(2*c+1) = 2^c-2 := by
  let D := 1 ⋆ (2^k-1)
  let Y := D ⋆ 1
  have one : j 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have two : j 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨r,s⟩ := indexPair F 1 hk
  rw [one,z] at r
  rw [two] at s
  change f D 1 = c at r
  change f D 2 = j (k+1) at s
  have d : f D 0 = 0 := by
    apply fixes_below_signature
    unfold D
    rw [signature_mul]
    exact lt_of_lt_of_le (by omega : 0 < j 0) (act_mono F m 1 (Nat.zero_le _))
  have y := act_application F m D 1 0
  have v := act_application F m D 1 1
  rw [d,one,r] at y
  rw [r,two,s] at v
  have cap : 2 ≤ 2^c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ c)
  have lt : 2^c < 2^(2*c+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega : c < 2*c+1)
  have pred : 2^c-2+1 = 2^c-1 := by omega
  have low : Y % 2^(2*c+1) = (D+1) % 2^(2*c+1) := by
    unfold Y
    rw [(F m).mul_one,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
  constructor
  · intro eq
    let n := Nat.log2 c
    have l : 2^n ≤ c := (Nat.le_log2 (by omega : c ≠ 0)).mp le_rfl
    have u : c < 2^(n+1) := Nat.lt_log2_self
    have dy : c = 2^n := by
      by_contra bad
      have t := nonDyadicSuccessor (F:=F) (k:=k) hm hk
        (by omega : 2^n < j k) (by omega : j k < 2^(n+1)) (eq.trans_lt h)
      rw [Nat.pow_succ] at u
      omega
    refine ⟨⟨n,dy⟩,?_⟩
    have e := rigidWord y (v.trans eq) h
    have p := mod_succ_injective (a:=D) (b:=2^c-2) (Nat.two_pow_pos (2*c+1))
      (by rw [pred,←low,e,Nat.mod_eq_of_lt (by omega : 2^c-1 < 2^(2*c+1))])
    rw [Nat.mod_eq_of_lt (by omega : 2^c-2 < 2^(2*c+1))] at p
    exact p
  · rintro ⟨⟨n,dy⟩,w⟩
    have e : Y % 2^(2*c+1) = 2^c-1 := by
      change D % _ = _ at w
      rw [low,← Nat.mod_add_mod,w,pred,Nat.mod_eq_of_lt (by omega : 2^c-1 < 2^(2*c+1))]
    exact v.symm.trans (sufficientDyadic dy h e)

#print axioms exactNext

end Q5Bounds.FiniteTable.JWindow
