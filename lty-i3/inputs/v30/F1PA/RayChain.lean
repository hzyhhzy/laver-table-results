import F1PA.RayStable
/-! A single table contains every requested (internally finite)
initial segment of the ray.  The formula for the critical sequence
and its definability do not posit an external infinite path. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}

open F1PA.Reading (dp_change)
variable [IsPA M]
variable (H : sat (Internal.empty (M:=M)) Tot)

theorem critical_def : Definable₂ (fun i x => critical H i = x) := by
  let R := fun i x : M => ∃ z, height (K z i) = x ∧ lt x z
  have dp : Definable₂ R := by
    unfold Definable₂ R
    apply dp_ex
    exact dp_and ((Graph.powRow (var 0) (var 1)).height.eq (var 2)) (dp_lt (dt_var 2) (dt_var 0))
  apply dp_change dp
  intro e
  constructor
  · rintro ⟨z,f,g⟩
    exact (critical_eq H (show lt (height (K z (e 0))) z by rwa [f])).trans f
  intro g
  obtain ⟨z,u⟩ := room H (e 0)
  have m := (critical_eq H u).symm.trans g
  exact ⟨_,m,by rwa [← m]⟩

theorem Graph.critical {A : Env M n → M} (f : Graph A) :
    Graph (fun e => Ray.critical H (A e)) := by
  apply Graph.op (R:=fun x _ => Ray.critical H x) f f
  exact fun _ _ _ _ u _ => app₂ (R:=fun i x => Ray.critical H i = x) (critical_def H) u

theorem critical_zero : critical H (num 0) = num 0 := by
  obtain ⟨z,u⟩ := room H (num 0)
  rw [critical_eq H u,K0,← pow_zero (num 2 : M)]
  exact height_size _

theorem step_critical (i : M) : lt (critical H i) (critical H (S i)) := by
  let z := S (add (critical H i) (critical H (S i)))
  have p : lt (critical H i) z := lt_succ.mpr (le_add_right _ _)
  have q : lt (critical H (S i)) z := lt_succ.mpr (le_add_left _ _)
  have u := move_self (lookup (vk z i) (vk z i)) (by rwa [cover H p])
  rwa [shift_K z (le_refl i),cover H p,cover H q] at u

theorem critical_mono (l : le i j) : le (critical H i) (critical H j) := by
  obtain ⟨w,rfl⟩ := add_repr l
  let P := fun w => le (critical H i) (critical H (add i w))
  have dp : Definable P := (con _).le (Graph.critical H ((con i).add (var 0)))
  apply induction_on w dp
  · unfold P; rw [add_zero]; exact le_refl _
  intro j ih
  unfold P at ih ⊢
  rw [add_succ]; exact le_trans ih (le_of_lt (step_critical H _))

theorem critical_lt (l : lt i j) : lt (critical H i) (critical H j) :=
  lt_of_lt_of_le (step_critical H _) (critical_mono H (succ_le_of_lt l))

theorem critical_above (i : M) : le i (critical H i) := by
  let P := fun i => le i (critical H i)
  have dp : Definable P := (var 0).le (Graph.critical H (var 0))
  apply induction_on i dp
  · exact zero_le _
  intro j ih; exact succ_le_of_lt (lt_of_le_of_lt ih (step_critical H j))

theorem cover_le (l : le (critical H i) z) : height (K z i) = critical H i := by
  rcases l with u|u
  · exact cover H u
  rcases bound (vk z i) with r|r
  · exact (critical_eq H r).symm
  exact r.trans u.symm

theorem acts_K (l : le i j) (h : le (critical H (S j)) z) :
    act z (K z i) (critical H j) = critical H (S j) := by
  have q := le_trans (le_of_lt (step_critical H _)) h
  rw [← cover_le H q,← crit_app (vk z i) (vk z j),shift_K z l,cover_le H h]

theorem acts_block (l : le i j) (h : le (critical H (add j t)) z) :
    act z (block z i t) (critical H j) = critical H (add j t) := by
  have q := le_trans (critical_mono H (le_add_right j t)) h
  rw [← cover_le H q,← crit_app (vb z i t) (vk z j),block_K z l,cover_le H h]

theorem acts_G (l : le (start h d i) j) (v : le (critical H (add j d)) z) :
    act z (G z h d i) (critical H j) = critical H (add j d) :=
  acts_block H l v

theorem common_table (n : M) :
    ∃ z, (∀ i, le i n → height (K z i) = critical H i ∧ lt (critical H i) z) ∧
      (∀ i j t, le i j → le (add j t) n →
        act z (block z i t) (critical H j) = critical H (add j t)) := by
  have m := fun i (e : le i n) => lt_succ.mpr (critical_mono H e)
  exact ⟨S (critical H n),fun i e => ⟨cover H (m i e),m i e⟩,
    fun _ _ _ l v => acts_block H l (le_of_lt (m _ v))⟩

end
end F1PA.Machine.Ray

