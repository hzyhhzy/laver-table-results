import F1PA.RayAllPairs
/-! The data available before introducing any auxiliary labels. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200
variable {M : Type} [Ops M] [IsPA M]

def col (c : M → M) (h j i : M) := c (idx h j i)

def layout (c : M → M) (z h n : M) :=
  (∀ i, le i n → Edge z h c (col c h i)) ∧
  (∀ i j, lt i j → le j n → Edge z h (col c h i) (col c h j))

structure Supply (M : Type) [Ops M] [IsPA M] where
  c : M → M
  graph : Definable₂ (fun i x => c i = x)
  first : c (num 0) = num 0
  order : ∀ {i j}, lt i j → lt (c i) (c j)
  cover : ∀ {i z}, le (c i) z → height (K z i) = c i
  action : ∀ {i j t z}, le i j → le (c (add j t)) z →
    act z (block z i t) (c j) = c (add j t)
  chain : ∀ h n, ∃ z, layout c z h n

def supply (H : sat (Internal.empty (M:=M)) Tot) : Supply M where
  c := critical H
  graph := critical_def H
  first := critical_zero H
  order := fun u => critical_lt H u
  cover := fun p => cover_le H p
  action := fun a b => acts_block H a b
  chain := arbitrarily_long H

theorem Supply.uniform (D : Supply M) (h n i : M) :
    ∃ z, layout D.c z h n ∧ lt (D.c i) z ∧
      ∀ a b t, le a b → le (add b t) i →
        act z (block z a t) (D.c b) = D.c (add b t) := by
  obtain ⟨z,g⟩ := D.chain h (add n (S i))
  have v := (g.1 _ (le_refl _)).right.room
  have e : le i (idx h (add n (S i)) h) := by
    rw [idx_last]
    have t := delta_pos h h
    have q := mul_le_mul_left (succ_le_of_lt t) (S (add n (S i)))
    rw [mul_succ,mul_zero,zero_add] at q
    exact le_trans (le_trans (le_of_lt (lt_succ_self i)) (le_add_left ..))
      (le_trans (le_of_lt (lt_succ_self _)) (le_trans q (le_add_left ..)))
  have mono : ∀ {x y}, le x y → le (D.c x) (D.c y) := by
    rintro x y (a|rfl)
    · exact le_of_lt (D.order a)
    exact le_refl _
  have l := lt_of_le_of_lt (mono e) v
  exact ⟨z,⟨fun _ p => g.1 _ (le_trans p (le_add_right ..)),
    fun _ _ p q => g.2 _ _ p (le_trans q (le_add_right ..))⟩,l,
    fun _ _ _ a b => D.action a (le_trans (mono b) (le_of_lt l))⟩
end
end F1PA.Machine.Ray
