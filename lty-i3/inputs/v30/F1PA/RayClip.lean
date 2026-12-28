import F1PA.RayPush
/-! Saturation transport and independence of representatives for
arbitrarily many consecutive table changes followed by a local row. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}

variable (H : sat (Internal.empty (M:=M)) Tot)

variable {x y d c : M}
theorem push_extensive (t x d : M) : le x (push H t x d) := by
  let P := fun i => le x (push H t x i)
  have dp : Definable P := (con x).le (Graph.push H t x (var 0))
  apply induction_on d dp
  · unfold P push; rw [walk_zero]; exact le_refl _
  intro i ih
  unfold P push
  rw [walk_succ]; exact le_trans ih (value_above H _ _)

theorem act_above (_v : Valid (size z) a) (m : lt z x) : act z a x = z := by
  have k : ¬(Valid (size z) a ∧ Valid (size z) (size x)) :=
    fun w => not_lt_of_le w.2.2 (pow_lt_pow_two m)
  unfold act
  rw [star,dite_eq_right k,height_size]

theorem block_top (l : le z (push H t x d)) : act z (block z t d) x = z := by
  by_cases m : le x z
  · let P := fun i => le z (push H t x i) → act z (block z t i) x = z
    have dp : Definable P := dp_imp ((con z).le (Graph.push H t x (var 0)))
      ((Graph.act z (Graph.block z t (var 0)) (con x)).eq (con z))
    suffices P d from this l
    apply induction_on d dp
    · intro s
      unfold push at s; rw [walk_zero] at s
      rw [le_antisymm m s,act_sat (vb ..)]
    intro i ih g
    rw [bS,act_comp (vk ..) (vb ..) m]
    by_cases h : le z (push H t x i)
    · rw [ih h,act_sat (vk ..)]
    have k := le_of_not_lt (fun e => h (le_of_lt e))
    rw [block_value H k]
    unfold push at g
    rw [walk_succ] at g
    exact reaches (value_spec H _ _) g
  exact act_above (vb ..) (Classical.byContradiction (fun e => m (le_of_not_lt e)))

theorem bound_limit (t b d : M) : le (limitAt H t b d) (push H t b d) := by
  let P := fun i => le (limitAt H t b i) (push H t b i)
  have dp : Definable P := (Graph.limitAt H t b (var 0)).le (Graph.push H t b (var 0))
  apply induction_on d dp
  · unfold P limitAt push; rw [walk_zero,walk_zero]; exact le_refl _
  intro i ih
  unfold P limitAt push
  rw [walk_succ,walk_succ]
  refine le_trans ?_ (value_order H _ ih)
  unfold next
  rcases dec_iff.mp (rfl : dec (value H (add t i) (limitAt H t b i)) = _) with h | ⟨_,h⟩
  · exact le_of_lt (lt_of_lt_of_le (lt_succ_self _) (.inr h.symm))
  exact le_trans (.inr h) (zero_le _)

theorem many_steps (t b d : M) (v : Valid (size (limitAt H t b d)) a)
    (u : Valid (size (limitAt H t b d)) c) (r : Valid (size (limitAt H t b d)) y)
    (eq : y = add (mul (size b) x) c) :
    let z := limitAt H t b d
    let e := comp (size z) a (block z t d)
    act z e b = z ∧ star (size z) e c = star (size z) e y ∧
      comp (size z) e c = comp (size z) e y := by
  have k := left_top v (vb ..) (block_top H (bound_limit H t b d))
  have m := representative (cvalid v (vb ..)) k u r eq
  exact ⟨k,m.1.symm,m.2.symm⟩
end
end F1PA.Machine.Ray
