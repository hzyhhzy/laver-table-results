import BlockTranslate
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

variable {r w u t c s : Nat}

theorem blockFrame (pw : w = 2^r) (nu : s = u * (2*w)) (big : 2*w < c)
    (at0 : f a 0 = c) (last : s+w = c) (hi : (t+1)*w ≤ c) (cap : 2*c < m)
    (live : f a ((t+1)*w) < m) :
    ∃ H : Nat, f H 0 = s ∧ f H w = f a (t*w) ∧ f H (2*w) ≤ f a ((t+1)*w) := by
  have wp : 0 < w := by rw [pw]; exact Nat.two_pow_pos r
  rw [Nat.succ_mul t w] at hi live ⊢
  have wh : 2^(r+1) = 2*w := by rw [Nat.pow_succ,Nat.mul_comm,pw]
  obtain ⟨b,hb⟩ := blockTranslate (m:=m) F t r (by omega)
    (by rw [←pw]; omega)
  have b0 : f b 0 = t*w := by rw [hb 0 (Nat.zero_le _),Nat.add_zero,pw]
  have bw : f b w = t*w+w := by rw [hb w pw.le,←pw]
  let Y := a ⋆ b
  have cy : c ≤ signature m Y := by
    unfold Y
    rw [signature_mul,←at0]
    exact act_mono F m a (Nat.zero_le _)
  have yc : f Y c = f a (t*w) := by
    rw [←at0,show Y = a ⋆ b from rfl,act_application,b0]
  have yw : f Y (c+w) ≤ f a (t*w+w) := by
    have fw : c+w ≤ f a w := by
      have e := act_distance F m a (Nat.zero_le w)
        ((act_mono F m a (by omega : w ≤ t*w+w)).trans_lt live)
      omega
    have e := act_mono F m Y fw
    unfold Y at e
    rwa [act_application,bw] at e
  obtain ⟨d,hd⟩ := blockTranslate (m:=m) F u (r+1) (by omega)
    (by rw [wh,←nu];omega)
  let H := (F m).comp Y d
  have h : ∀ i ≤ 2*w, f H i = f Y (s+i) := by
    intro i hi
    unfold H
    rw [act_composition,hd i (by omega),wh,←nu]
  have z : f H 0 = s := by
    rw [h _ (by omega),Nat.add_zero]
    apply fixes_below_signature
    omega
  have b1 : f H w = f a (t*w) := by rw [h _ (by omega),last,yc]
  have b2 : f H (2*w) ≤ f a (t*w+w) := by
    rw [h _ le_rfl,show s+2*w=c+w by omega]
    exact yw
  exact ⟨H,z,b1,b2⟩

/-- A jump over an odd number of blocks grows by at least a factor two,
measured relative to the beginning of its last block. -/
theorem lastBlockStep (pw : w = 2^r) (nu : s = u * (2*w)) (big : 2*w < c)
    (at0 : f a 0 = c) (last : s+w = c) (hi : (t+1)*w ≤ c) (cap : 2*c < m)
    (live : f a ((t+1)*w) < m) :
    2*f a (t*w) ≤ f a ((t+1)*w) + s := by
  obtain ⟨H,z,b1,b2⟩ := blockFrame pw nu big at0 last hi cap live
  have bd := doubleSpan pw (by omega : 2*w < m) (b2.trans_lt live)
  omega

/-- If c has odd part v, the point at c is at least c-w + w*2^v,
where w is the exact power of two dividing c. -/
theorem oddStretch (pw : w = 2^r) (hu : c = (u*2+1)*w)
    (z : f a 0 = c) (live : f a c < m) :
    (u*2)*w + 2^(u*2+1)*w ≤ f a c := by
  have wp : 0 < w := by rw [pw]; exact Nat.two_pow_pos r
  have d := act_distance F m a (Nat.zero_le _) live
  rw [z,Nat.sub_zero] at d
  by_cases uk : u = 0
  · rw [uk] at hu ⊢
    simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul,Nat.pow_one] at hu ⊢
    omega
  have ge : 3*w ≤ c := (Nat.mul_le_mul_right w (show 3 ≤ u*2+1 by omega)).trans_eq hu.symm
  have last : (u*2)*w+w=c := by rw [hu,Nat.succ_mul (u*2) w]
  have aux : ∀ t, t*w ≤ c → (u*2)*w + 2^t*w ≤ f a (t*w) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.pow_zero,Nat.one_mul,Nat.zero_mul,z,last]
    | succ t ih =>
      intro cap
      have lt := (act_mono F m a cap).trans_lt live
      have e := lastBlockStep (u:=u) pw (Nat.mul_assoc u 2 w) (by omega) z last
        cap (by omega) lt
      rw [Nat.succ_mul t w] at cap e ⊢
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (2^t) 2, Nat.mul_assoc 2 (2^t) w]
      omega
  have row := aux (u*2+1) hu.ge
  rwa [←hu] at row

theorem oddSuccessor (hm : 17 ≤ m) (hk : k+1 ≤ m)
    (pw : w = 2^r) (hu : j k = (u*2+1)*w) (live : j (k+1) < m) :
    (u*2)*w + 2^(u*2+1)*w ≤ j (k+1) := by
  have j0 : j 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have j1 : j 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨p,q⟩ := indexPair F 1 hk
  rw [j0] at p
  rw [j1] at q
  let D := 1 ⋆ (2^k-1)
  have z : f D 0 = 0 := by
    apply fixes_below_signature
    unfold D
    rw [signature_mul]
    exact lt_of_lt_of_le (by omega : 0 < j 0) (act_mono F m 1 (Nat.zero_le _))
  change f D 1 = j k at p
  change f D 2 = j (k+1) at q
  have a0 := act_application F m D 1 0
  have a1 := act_application F m D 1 1
  rw [z,j0,p] at a0
  rw [p,j1,q] at a1
  have bound := oddStretch pw hu a0 (a1.trans_lt live)
  rwa [a1] at bound

#print axioms lastBlockStep
#print axioms oddStretch
#print axioms oddSuccessor

end Q5Bounds.FiniteTable.JWindow
