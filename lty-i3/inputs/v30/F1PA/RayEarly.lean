import F1PA.RayOffset
/-! Construct the qualification row on the unshifted prefix. The
last image is strictly below the next coordinate, including at r=5. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}

variable (H : sat (Internal.empty (M:=M)) Tot)


theorem initial_action (r : Nat) (e : lt (num r) h) (m : lt (V H h (num 0) h) z) :
    ∃ a, Valid (size z) a ∧ le (critical H (S (num 0))) (height a) ∧
      (∀ j, le j (num r) → act z a (critical H (S j)) = V H h (num 0) j) ∧
      lt (act z a (V H h (num 0) (num r))) (V H h (num 0) (S (num r))) := by
  have p := base H m
  have d := succ_le_of_lt (lt_of_le_of_lt (zero_le _) e)
  obtain ⟨a,v,t,g,k⟩ := offset H (p.left.inRange d) h r
  refine ⟨a,v,t,?_,?_⟩
  · intro j l
    have q := p.right.inRange (le_trans l (le_of_lt e))
    rw [V0] at q ⊢
    exact g _ l q
  have q := p.right.inRange (succ_le_of_lt e)
  rw [V0,dest_next] at q
  rw [V0,V0,dest_next]
  have u : lt (add (dest h (num r)) (mul h (size (num r))))
      (add (dest h (num r)) (delta h (num r))) := by
    rw [delta,add_succ]
    exact lt_succ_self _
  have d' := critical_lt H u
  rw [k _ (succ_le_of_lt (dest_pos _ _)) (lt_trans d' q)]
  exact d'

end
end F1PA.Machine.Ray
