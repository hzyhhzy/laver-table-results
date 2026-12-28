import F1PA.RayCellCarry
/-! The shifted triangular product from §6.1. The number r is
a fixed external integer here, while all block lengths are internal. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}

variable (H : sat (Internal.empty (M:=M)) Tot)


theorem fixed_one (l : lt (critical H (S (num 0))) z)
    (e : le (S (num 0)) i) (t : M) :
    le (critical H (S (num 0))) (height (block z i t)) := by
  have g := K_mono z e
  rw [cover H l] at g
  apply le_of_not_lt
  intro n
  have q := lt_of_lt_of_le n g
  have b := lt_of_lt_of_le q (bound (vk z i))
  exact lt_irrefl _ ((fixed_iff (vb z i t) b).mp (block_fixes q t))

def Offset (z h i : M) := ∃ w, Valid (size z) w ∧ le (critical H (S (num 0))) (height w) ∧
  (∀ j, le j i → lt (critical H (dest h j)) z →
    act z w (critical H (S j)) = critical H (dest h j)) ∧
  (∀ j, le (S i) j → lt (critical H (add j (mul h (size i)))) z →
    act z w (critical H j) = critical H (add j (mul h (size i))))

theorem offset (l : lt (critical H (S (num 0))) z) (h : M) (r : Nat) :
    Offset H z h (num r) := by
  induction r with
  | zero =>
    refine ⟨_,vb z (S (num 0)) h,fixed_one H l (le_refl _) _,?_,?_⟩
    · intro j e m
      have k := le_antisymm e (zero_le j)
      subst j
      rw [dest,delta_zero,zero_add,← zero_add h,← succ_add] at m ⊢
      rw [zero_add]
      exact acts_block H (le_refl _) (le_of_lt m)
    intro j e m
    rw [size,pow_zero,mul_one] at m ⊢
    exact acts_block H e (le_of_lt m)
  | succ r ih =>
    let i : M := num r
    rw [numeral]
    obtain ⟨w,v,a,f,g⟩ := ih
    let t := mul h (size i)
    let b := block z (S (S i)) t
    have u : Valid (size z) b := vb _ _ _
    have p := fixed_one H l (lt_succ.mp (succ_lt_succ (zero_lt_succ (S i)))) t
    have high : ∀ j, le (S (S i)) j → lt (critical H (add j (mul h (size (S i))))) z →
        act z (comp (size z) w b) (critical H j) =
          critical H (add j (mul h (size (S i)))) := by
      intro j e m
      rw [show size (S i) = pow (num 2) (S i) from rfl,two_pow_succ,mul_add,← add_assoc] at m ⊢
      have d := lt_of_le_of_lt (critical_mono H (le_add_right (add j t) t)) m
      have q := le_trans (critical_mono H (le_add_right j t)) (le_of_lt d)
      rw [act_comp v u q]
      unfold b; rw [acts_block H e (le_of_lt d)]
      exact g _ (le_trans (le_of_lt (lt_succ_self _)) (le_trans e (le_add_right _ _))) m
    refine ⟨_,cvalid v u,?_,?_,high⟩
    · apply le_of_not_lt
      intro bad
      have s := (comp_fixed v u (lt_trans bad l)).mpr
        ⟨lt_of_lt_of_le bad a,lt_of_lt_of_le bad p⟩
      exact lt_irrefl _ s
    intro j e m
    rcases e with e|e
    · have d : le (S j) (dest h j) := succ_le_of_lt (dest_pos h j)
      have q := lt_of_le_of_lt (critical_mono H d) m
      rw [act_comp v u (le_of_lt q)]
      unfold b
      rw [fixed_block H (succ_lt_succ e) q]
      exact f _ (lt_succ.mp e) m
    subst j
    rw [dest,delta,add_succ,← succ_add] at m ⊢
    exact high _ (le_refl _) m

end
end F1PA.Machine.Ray
