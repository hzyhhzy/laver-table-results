import Two.A17
import Q5Bounds.Q5.Lower.AtlasDyadic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

local notation "T" => ((1 : Nat) ⋆ 2)
local notation "S" => ((1 : Nat) ⋆ T)
local notation "X" => (T ⋆ 1)

theorem aux17 {i k y : Nat} (hm : 17 ≤ m) (hi : 0 < i) (li : i < A17.N)
    (l : signature 17 (A17.entry i (2^k)) = y) (h : y < 17) : f i k = y := by
  have e : (F 17).mul i (2^k) = A17.entry i (2^k) :=
    A17.correct _ A17.verified i hi li _
  have q : signature 17 ((F m).mul i (2^k)) = y := by
    apply Eq.trans _ l
    apply signature_mod_eq
    rw [(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm),← e,
      Nat.mod_eq_of_lt ((F 17).mul_lt _ _)]
  exact (signature_lift hm (q.trans_lt h)).trans q

theorem gapSmall (hm : 17 ≤ m) :
    f X 2 = 16 ∧ f T 2 = 4 ∧ signature m T = 2 := by
  have eq : congruent m 17 T 12 := by
    unfold congruent
    rw [Nat.min_eq_left hm,(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm)]
    exact (A17.correct (F 17) A17.verified 1 (by decide) (by decide) 2).trans (by decide +kernel)
  have th : congruent m 17 X 13 := by
    have h := congruent_mul F m eq (congruent_refl m 17 1)
    have c : 12 ⋆ 1 = 13 := by
      rw [(F m).mul_one,Nat.mod_eq_of_lt]
      have : 131072 ≤ 2^m := Nat.pow_le_pow_right (n:=2) (by decide) hm
      omega
    rwa [c] at h
  have e : f 13 2 = 16 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have t : f 12 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  refine ⟨(congruent_read F m (congruent_symm th) (e.trans_lt (by decide))).symm.trans e,
    (congruent_read F m (congruent_symm eq) (t.trans_lt (by decide))).symm.trans t,?_⟩
  rw [signature_mul,signature_from_nine m 2 1 (by omega) (by decide) (by decide)]
  exact aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)

/-- Three expressions of the same row by left distributivity. -/
theorem shared (hm : 17 ≤ m) :
    S = 2 ⋆ T ∧ S = 3 ⋆ T := by
  have e1 : 1 ⋆ 1 = 2 := mul_next_small F m 1 (by omega) (by decide)
  have e2 : 2 ⋆ 1 = 3 := mul_next_small F m 2 (by omega) (by decide)
  have hh : T = 2 ⋆ 2 := by
    calc
      _ = 1 ⋆ (1 ⋆ 1) := by rw [e1]
      _ = 2 ⋆ 2 := by rw [(F m).mul_distrib,e1]
  have h : S = 2 ⋆ T := by
    calc
      _ = (1 ⋆ 1) ⋆ (1 ⋆ 2) := (F m).mul_distrib 1 1 2
      _ = _ := by rw [e1]
  exact ⟨h, h.trans (((F m).mul_distrib 2 1 2).trans (by rw [e2,← hh]))⟩

theorem low16 (hm : 17 ≤ m) :
    j 16 = f (S ⋆ 2) 4 ∧ f 2 16 = f (S ⋆ 3) 4 ∧ f 3 16 = f (S ⋆ 4) 4 ∧
    signature m S = 4 ∧ f S 4 = j 4 := by
  obtain ⟨x,t,s⟩ := gapSmall (F:=F) hm
  have dj : j 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have db : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have dr : f 3 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have e (i : Nat) (l : i < 12) (h : f i 2 = 4) (r : S = i ⋆ T) :
      f i 16 = f (S ⋆ (i+1)) 4 := by
    have g := act_application F m i X 2
    rw [x,h,(F m).mul_distrib i T 1,mul_next_small F m i (by omega) l,← r] at g
    exact g.symm
  refine ⟨e 1 (by decide) dj rfl,e 2 (by decide) db (shared (F:=F) hm).1,
    e 3 (by decide) dr (shared (F:=F) hm).2,?_,?_⟩
  · rw [signature_mul,s,dj]
  · have g := act_application F m 1 T 2
    rwa [t,dj] at g

theorem down {C H : Nat} (hc : signature m C = 4) (above : 4 < f H 2)
    (live : f H 4 < m) (dj : j 2 = 4) :
    f (H ⋆ (C ⋆ 1)) 4 < f H 4 := by
  have g := act_application F m H 1 2
  rw [dj] at g
  have k := act_strict_below_cap F m (H ⋆ 1) _ _ above (g.trans_lt live)
  rw [g] at k
  have c := app_critical F m C 1
  rw [hc] at c
  exact (congruent_read F m (congruent_transport F m (congruent_symm c) H) k).symm.trans_lt k

theorem descent16 (hm : 17 ≤ m) (live : j 16 < m) :
    f 3 16 < f 2 16 ∧ f 2 16 < j 16 := by
  obtain ⟨a,b,r,s,h⟩ := low16 (F:=F) hm
  have dj : j 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have db : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have dr : f 3 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have c : f S 2 = 2 := fixes_below_signature F m _ _ (by omega)
  have q : 4 < j 4 := act_gt_input F m 1 4
    (by rw [signature_from_nine m 1 0 (by omega) (by decide) (by decide)];decide) (by omega)
  have step (i : Nat) (h₁ : i < 12) (d : f i 2 = 4) (l : f (S ⋆ i) 4 < m) :
      f (S ⋆ (i+1)) 4 < f (S ⋆ i) 4 := by
    have g := act_application F m S i 2
    rw [c,d,h] at g
    have t := down s (q.trans_eq g.symm) l dj
    rwa [← (F m).mul_distrib,mul_next_small F m _ (by omega) h₁] at t
  rw [a] at live
  rw [a,b,r]
  have d := step 2 (by decide) db live
  exact ⟨step 3 (by decide) dr (d.trans live),d⟩

#print axioms descent16

end Q5Bounds.FiniteTable.JWindow
