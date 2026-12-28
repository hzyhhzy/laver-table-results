import ExactStep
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

private theorem active (z : j k < m) :
    ∃ p, (F m).FirstZero 1 p ∧ 2^k < p := by
  obtain ⟨p,hp⟩ := (F m).exists_firstZero 1
  obtain ⟨s,_,e⟩ := period_is_power_two F m 1 p hp
  by_cases hs : s ≤ k
  · have eq := ((F m).firstZero_iff_mod hp _).2
      (Nat.mod_eq_zero_of_dvd (show p ∣ 2^k by rw [e];exact Nat.pow_dvd_pow _ hs))
    have h : m ≤ j k := (le_act_iff F m 1 k m le_rfl).2 eq
    omega
  · exact ⟨p,hp,(Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : k < s)).trans_eq e.symm⟩

/-- The last entry in the old block is always -2 modulo 2^c. -/
theorem oldValue (hm : 17 ≤ m) (hk : k+1 ≤ m)
    (z : j k = c) (hc : 2 < c) (cap : c < m) :
    (F c).mul 1 (2^k-1) = 2^c-2 := by
  have j0 : j 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  let D := 1 ⋆ (2^k-1)
  have d : f D 0 = 0 := by
    apply fixes_below_signature
    unfold D
    rw [signature_mul]
    exact lt_of_lt_of_le (by omega : 0 < j 0) (act_mono F m 1 (Nat.zero_le _))
  obtain ⟨r,_⟩ := indexPair F 1 hk
  change f D (j 0) = j k at r
  rw [j0,z] at r
  have y := act_application F m D 1 0
  rw [d,j0] at y
  have base : (D+1+1) % 2^c = 0 := by
    have g := y.trans r
    rw [act_zero,(F m).mul_one] at g
    have e := (le_signature m _ c cap.le).mp g.ge
    rw [← Nat.mod_add_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 cap.le),Nat.mod_add_mod] at e
    exact e
  have hi : 2 ≤ 2^c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ c)
  have res : D % 2^c = 2^c-2 := by
    have w : (D+1+1) % 2^c = (2^c-2+1+1) % 2^c := by
      rw [base, show 2^c-2+1+1 = 2^c by omega,Nat.mod_self]
    have x := mod_succ_injective (Nat.two_pow_pos c) (mod_succ_injective (Nat.two_pow_pos c) w)
    rwa [Nat.mod_eq_of_lt (by omega : 2^c-2 < 2^c)] at x
  rw [← (F m).projection (F c) (Nat.pow_dvd_pow 2 cap.le)]
  exact res

/-- Ordinary equality on the *whole* preceding nonzero block, not
equality only after projecting the outputs to the lower table. -/
theorem prefixNext (hm : 17 ≤ m) (hk : k+1 ≤ m)
    (z : j k = c) (hc : 2 < c) (h : m = 2*c+1) :
    j (k+1) = 2*c ↔ (∃ n : Nat, c = 2^n) ∧
      ∀ i, i < 2^k → 1 ⋆ i = (F c).mul 1 i := by
  have cap : c < m := by omega
  have old := oldValue hm hk z hc cap
  have h0 := exactNext hm hk z hc (by omega)
  rw [←h, Nat.mod_eq_of_lt ((F m).mul_lt 1 (2^k-1))] at h0
  rw [h0]
  have pow : 0 < 2^k := Nat.two_pow_pos k
  constructor
  · rintro ⟨d,r⟩
    refine ⟨d,?_⟩
    intro i hi
    rcases Nat.eq_zero_or_pos i with e|pos
    · rw [e,(F m).mul_zero,(F c).mul_zero]
    rcases lt_or_eq_of_le (by omega : i ≤ 2^k-1) with lower|last
    · obtain ⟨p,hp,lt⟩ := active (z.trans_lt cap)
      have upper := (F m).firstZero_strict hp pos lower (by omega)
      have le : (1 ⋆ i) < 2^c := by omega
      rw [←(F m).projection (F c) (Nat.pow_dvd_pow 2 cap.le),Nat.mod_eq_of_lt le]
    · rw [last,r,old]
  · rintro ⟨d,eq⟩
    exact ⟨d,(eq _ (by omega : 2^k-1 < 2^k)).trans old⟩

#print axioms oldValue
#print axioms prefixNext

end Q5Bounds.FiniteTable.JWindow
