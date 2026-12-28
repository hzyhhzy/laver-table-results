import BlockClass
import Mathlib.Order.Basic
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul


/-- Retain just the action on the images under the first row. -/
def Aligned (F : BinaryFamily) (m x a : Nat) : Prop :=
  ∀ i : Nat, act F m x (act F m 1 i) = act F m 1 (act F m a i)

variable {C G Y r D : Nat}

theorem from_left (F : BinaryFamily) (m a : Nat) :
    Aligned F m ((F m).mul 1 a) a := act_application F m 1 a

theorem from_comp {B : Nat} (c : Aligned F m C a) (g : Aligned F m G b)
    (comp : B = (F m).comp C G) : Aligned F m B ((F m).comp a b) := by
  intro x
  rw [comp,act_composition,g x,c,act_composition]

theorem barriers (hm : 16 ≤ m) (g : Aligned F m G b)
    (live : f G D < j 16) :
    (j 8 ≤ D → f G (j 7) = j 7) ∧ (j 12 ≤ D → f G (j 11) = j 11) := by
  have cut {t : Nat} (l : j t ≤ D) : f b t < 16 := by
    have k := act_mono F m G l
    rw [g] at k
    apply Nat.lt_of_not_ge
    intro h
    have := act_mono F m 1 h
    omega
  constructor
  · intro h
    have b8 := cut h
    have b4 : f b 4 < 16 := Nat.lt_of_le_of_lt (act_mono F m b (by decide : 4 ≤ 8)) b8
    rw [g,((classify hm b4).2.2.2.2 b8).2.1]
  · intro h
    have b12 := cut h
    have b8 : f b 8 < 16 := Nat.lt_of_le_of_lt (act_mono F m b (by decide : 8 ≤ 12)) b12
    have b4 : f b 4 < 16 := Nat.lt_of_le_of_lt (act_mono F m b (by decide : 4 ≤ 8)) b8
    rw [g,((classify hm b4).2.2.2.2 b8).2.2 b12]

/-- A short obstruction for all heights and both arbitrary right arguments.
Only the compatibility of C and G with the first-row images is assumed. -/
theorem impossible {u : Nat} (hm : 16 ≤ m)
    (c : Aligned F m C a) (g : Aligned F m G b) (hy : Y = C ⋆ 1)
    (src : f C 2 < u) (dst : u < f C 4) (edge : f Y u = r)
    (high : f C 4 < r) (raised : f Y r ≤ D) (pay : D ≤ f G r)
    (room : D ≤ m) :
    j 16 ≤ f G D := by
  apply Nat.le_of_not_gt
  intro live
  have lt : D < j 16 := Nat.lt_of_le_of_lt (le_act F m G D room) live
  have j1 := act_from_low F m 1 1 12 2 (by omega) (v1_2 (F 9)) (by decide) (by decide)
  have j2 := act_from_low F m 1 2 240 4 (by omega) (v1_4 (F 9)) (by decide) (by decide)
  have j3 := act_from_low F m 1 3 256 8 (by omega) (v1_8 (F 9)) (by decide) (by decide)
  have ev (x : Nat) : f Y (f C x) = f C (j x) := by rw [hy,act_application]
  have step (x : Nat) (h : f C x ≤ r) : j (f a x) ≤ D := by
    have h' := act_mono F m Y h
    rw [ev,c] at h'
    exact Nat.le_trans h' raised
  have a4 := step 4 high.le
  have low : f a 4 < 16 := by
    apply Nat.lt_of_not_ge
    intro no
    have := act_mono F m 1 no
    omega
  obtain ⟨cases,a1,a2,a3,tail⟩ := classify hm low
  have aNext : f a 0 + 4 ≤ f a 4 := by
    have h := act_next F m a 3 (by
      have := act_mono F m a (by decide : 3 ≤ 4)
      omega)
    change f a 3 + 1 ≤ f a 4 at h
    omega
  have pos (h : 0 < f a 0) : r < j (f a 0 + 3) := by
    have u8 : 16 ≤ f a 8 := by
      apply Nat.le_of_not_gt
      intro bad
      have := (tail bad).1
      omega
    have t : r < f C 8 := by
      apply Nat.lt_of_not_ge
      intro op
      have := step 8 op
      have := act_mono F m 1 u8
      omega
    rw [← j3,c,a3] at t
    exact t
  obtain ⟨f7,f11⟩ := barriers hm g live
  have cannot {x : Nat} (rle : r ≤ x) (lx : x < D) (fix : f G x = x) : False := by
    have := act_mono F m G rle
    omega
  have strict {k : Nat} (hle : j (k+1) ≤ D) : j k < D :=
    Nat.lt_of_lt_of_le (act_strict_below_cap F m 1 _ _ (Nat.lt_succ_self k)
      (Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le lt (act_le ..)))) hle
  rcases cases with h|h|h
  · have c2 : f C 2 = 2 := by rw [← j1,c,a1,h]
    have c4 : f C 4 = 4 := by rw [← j2,c,a2,h]
    have c8 : f C 8 = 8 := by rw [← j3,c,a3,h]
    have c3 : f C 3 = 3 := by
      have l := le_act F m C 3 (by omega)
      have v := act_strict_below_cap F m C 3 4 (by decide) (by omega)
      omega
    have e8 : f C 8 = r := by
      have eq := ev 3
      rw [c3, j3] at eq
      rw [show u = 3 by omega] at edge
      omega
    have d : j 8 ≤ D := Nat.le_trans (act_mono F m 1 (le_act F m a 8 (by omega))) (step 8 e8.le)
    exact cannot (x:=j 7) (by have := act_mono F m 1 (by decide : 3 ≤ 7); omega)
      (strict d) (f7 d)
  · have d : j 8 ≤ D := Nat.le_trans (act_mono F m 1 (by omega : 8 ≤ f a 4)) a4
    have bound := pos (by omega)
    rw [h] at bound
    exact cannot (x:=j 7) bound.le (strict d) (f7 d)
  · have d : j 12 ≤ D := Nat.le_trans (act_mono F m 1 (by omega : 12 ≤ f a 4)) a4
    have bound := pos (by omega)
    rw [h] at bound
    exact cannot (x:=j 11) bound.le (strict d) (f11 d)

#print axioms impossible
end Q5Bounds.FiniteTable.JWindow
