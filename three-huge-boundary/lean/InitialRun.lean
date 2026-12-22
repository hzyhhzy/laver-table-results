import DeepCuts
import Q5Bounds.Compiler.Alignment
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

private theorem subMod {x p n r : Nat} (l : p ≤ r) (h : r < n)
    (eq : (x+p)%n = r) : x%n = r-p := by
  have lo := Nat.mod_lt x (lt_of_le_of_lt (Nat.zero_le r) h)
  rw [Nat.add_mod,Nat.mod_eq_of_lt (l.trans_lt h)] at eq
  rcases lt_or_ge (x%n+p) n with h'|h'
  · rw [Nat.mod_eq_of_lt h'] at eq; omega
  · rw [Nat.mod_eq_sub_mod h',Nat.mod_eq_of_lt (by omega : x%n+p-n < n)] at eq
    omega

/-- The initial run of ones of b describes its jump at its critical index. -/
theorem initialRun {p : Nat} (s : signature m a = p) (l : f a p < m) :
    congruent m (f a p+1) a (2^(f a p) - 2^p) := by
  let z := signature m (a+2^p)
  have pm := (s ▸ signature_le m a : p ≤ m)
  have pl := (le_act F m a p pm).trans_lt l
  have lo : p < z := by
    apply (le_signature m _ (p+1) pl).2
    have h := Nat.pow_lt_pow_succ (n:=p) (by decide : 1 < 2)
    rw [Nat.add_mod,residue_at_signature pl s,Nat.mod_eq_of_lt h,
      ←Nat.mul_two,←Nat.pow_succ,Nat.mod_self]
  have zm : z ≤ m := signature_le _ _
  have pe := Nat.pow_lt_pow_right (by decide : 1<2) lo
  have v := (LaverWA0.MoveExactCutoffAction.exactHit F lo zm).2
  have c : congruent m (z+1) a (2^z-2^p) := by
    unfold congruent
    rcases lt_or_eq_of_le zm with u|u
    · rw [Nat.min_eq_left u,Nat.mod_eq_of_lt
        ((Nat.sub_le (2^z) (2^p)).trans_lt (Nat.pow_lt_pow_succ (by decide : 1<2)))]
      exact subMod pe.le (Nat.pow_lt_pow_succ (by decide)) (residue_at_signature u rfl)
    · have h : (a+2^p) % 2^z = 0 := (le_signature m _ z zm).mp le_rfl
      have ha := Nat.mod_lt a (Nat.two_pow_pos z)
      rw [Nat.add_mod,Nat.mod_eq_of_lt pe] at h
      rw [Nat.min_eq_right (by omega),← u,Nat.mod_eq_of_lt
        (by have := Nat.two_pow_pos p; omega : 2^z-2^p < 2^z)]
      rcases lt_or_ge (a%2^z+2^p) (2^z) with h'|h'
      · rw [Nat.mod_eq_of_lt h'] at h; have := Nat.two_pow_pos p; omega
      rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega : a%2^z+2^p-2^z < 2^z)] at h
      omega
  have t := congruent_read F m (congruent_symm c) (v.trans_lt (Nat.lt_succ_self z))
  rw [←t,v]
  exact c

theorem bumpNine (hm : 17 ≤ m) (l : 9 ≤ k) (u : k ≤ 15) :
    f (2^k-2^8) 9 = k+1 := by
  have t : k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact aux17 hm
    (by decide) (by decide) (by decide +kernel) (by decide)
#print axioms initialRun
#print axioms bumpNine

end Q5Bounds.FiniteTable.JWindow
