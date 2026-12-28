import F1PA.RayChain
/-! Exact cut of a nonempty reverse product, whether or not the
first factor has saturated. No totality assumption is needed here. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}

variable [IsPA M]

theorem comp_fixed (v : Valid (size z) a) (w : Valid (size z) b) (l : lt x z) :
    lt x (height (comp (size z) a b)) ↔ lt x (height a) ∧ lt x (height b) := by
  rw [← fixed_iff (cvalid v w) l,← fixed_iff v l,← fixed_iff w l,act_comp v w (le_of_lt l)]
  constructor
  · intro e
    have f := le_antisymm (show le (act z b x) x by
      have k := expansive v (act_bound w (le_of_lt l)); rwa [e] at k) (expansive w (le_of_lt l))
    rw [f] at e
    exact ⟨e,f⟩
  rintro ⟨r,s⟩; rw [s,r]

theorem cut_comp (v : Valid (size z) a) (w : Valid (size z) b)
    (l : le (height b) (height a)) : height (comp (size z) a b) = height b := by
  apply le_antisymm
  · apply le_of_not_lt; intro e
    exact lt_irrefl _ ((comp_fixed v w (lt_of_lt_of_le e (bound (cvalid v w)))).mp e).2
  apply le_of_not_lt; intro e
  exact lt_irrefl _ ((comp_fixed v w (lt_of_lt_of_le e (bound w))).mpr ⟨lt_of_lt_of_le e l,e⟩)

theorem K_mono (z : M) (l : le i j) : le (height (K z i)) (height (K z j)) := by
  obtain ⟨w,rfl⟩ := add_repr l
  let P := fun w => le (height (K z i)) (height (K z (add i w)))
  have dp : Definable P := (con _).le (Graph.K z ((con i).add (var 0))).height
  apply induction_on w dp
  · unfold P; rw [add_zero]; exact le_refl _
  intro j ih
  unfold P at ih ⊢
  rw [add_succ,KS]
  exact le_trans ih (above (lookup (Valid.one (two_pow_pos z)) (vk z _)))

theorem block_cut (z i : M) (p : lt (num 0) t) :
    height (block z i t) = height (K z i) := by
  let P := fun t => lt (num 0) t → height (block z i t) = height (K z i)
  have dp : Definable P := dp_imp (dp_lt (dt_const _) (dt_var 0))
    ((Graph.block z i (var 0)).height.eq (con _))
  suffices P t from this p
  apply induction_on t dp
  · intro h; exact (lt_irrefl _ h).elim
  intro j ih _
  rw [bS]
  rcases zero_le j with h|h
  · have l := K_mono z (le_add_right i j)
    rw [cut_comp (vk z _) (vb z _ _) (by rw [ih h]; exact l),ih h]
  subst j; rw [b0,add_zero,unitR (vk z i)]

theorem block_fixes (l : lt x (height (K z i))) (t : M) : act z (block z i t) x = x := by
  rcases zero_le t with h|h
  · exact fixed (vb z i t) (by rwa [block_cut z i h])
  subst t
  unfold act
  rw [b0,top (vpow (le_of_lt (lt_of_lt_of_le l (bound (vk z i))))),height_size]

variable (H : sat (Internal.empty (M:=M)) Tot)

theorem fixed_block (l : lt i j) (hi : lt (critical H i) z) (t : M) :
    act z (block z j t) (critical H i) = critical H i := by
  apply block_fixes
  rcases bound (vk z j) with p|p
  · rw [← critical_eq H p]; exact critical_lt H l
  rw [p]; exact hi

theorem G_cut (hd : lt (num 0) d) (l : le (critical H (start h d i)) z) :
    height (G z h d i) = critical H (start h d i) := by
  unfold G; rw [block_cut z _ hd,cover_le H l]

end
end F1PA.Machine.Ray

