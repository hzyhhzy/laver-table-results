import F1PA.FairStep
/-! Uniqueness, existence, persistence and fairness for every clock,
using model induction only on arithmetically defined predicates. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

namespace Process
variable (P : Process M)
theorem stage_def : Definable₂ P.Stage := P.update.defined

def Selected (a : M) := ∃ i c, P.Stage i c ∧ P.has c a

theorem selected_def : Definable P.Selected := by
  unfold Definable Selected
  apply dp_ex; apply dp_ex
  exact dp_and (app₂ P.stage_def (dt_var 1) (dt_var 0))
    (app₂ P.hasDef (dt_var 0) (dt_var 2))

variable [IsPA M]
theorem exists_stage (i : M) : ∃ c, P.Stage i c ∧ P.viable c := by
  let Q := fun i => ∃ c, P.Stage i c ∧ P.viable c
  have f : Definable Q := by
    unfold Definable Q
    apply dp_ex
    exact dp_and (app₂ P.stage_def (dt_var 1) (dt_var 0)) (app₁ P.viableDef (dt_var 0))
  apply induction_on i f ⟨_,P.initial_stage,P.initial⟩
  rintro t ⟨c,h,v⟩
  obtain ⟨d,d'⟩ := P.next_exists t v
  exact ⟨_,P.advance h d',d'.1.2.1⟩

theorem stage_unique (a : P.Stage i c) (b : P.Stage i d) : c = d := by
  let Q := fun i => ∀ c d, P.Stage i c → P.Stage i d → c = d
  have f : Definable Q := by
    unfold Definable Q
    apply dp_all; apply dp_all
    exact dp_imp (app₂ P.stage_def (dt_var 2) (dt_var 1))
      (dp_imp (app₂ P.stage_def (dt_var 2) (dt_var 0)) (dp_eq (dt_var 1) (dt_var 0)))
  suffices Q i from this _ _ a b
  apply induction_on i f
  · exact fun _ _ h k => (P.update.zero h).trans (P.update.zero k).symm
  intro t ih x y h k
  obtain ⟨u,v,m⟩ := P.pred h
  obtain ⟨z,w,g⟩ := P.pred k
  have e := ih _ _ v w
  subst z
  exact P.unique m g

theorem viable_at (h : P.Stage i c) : P.viable c := by
  obtain ⟨d,k,u⟩ := P.exists_stage i
  exact P.stage_unique k h ▸ u

theorem persistent (a : P.Stage i c) (b : P.Stage j d) (m : le i j) : P.Ext c d := by
  let Q := fun k => le i k → ∀ x, P.Stage k x → P.Ext c x
  have f : Definable Q := by
    unfold Definable Q le
    apply dp_imp (dp_or (dp_lt (dt_const i) (dt_var 0)) (dp_eq (dt_const i) (dt_var 0)))
    apply dp_all
    exact dp_imp (app₂ P.stage_def (dt_var 1) (dt_var 0))
      (app₂ P.ext_def (dt_const c) (dt_var 0))
  suffices Q j from this m _ b
  apply induction_on j f
  · intro h x p
    have e := h.resolve_left (not_lt_zero _)
    subst i
    rw [P.stage_unique p a]
    exact fun _ g => g
  intro t ih h x p
  rcases h with l|eq
  · obtain ⟨y,k,w⟩ := P.pred p
    exact fun _ g => w.1.1 _ (ih (lt_succ.mp l) _ k _ g)
  subst i
  rw [P.stage_unique p a]
  exact fun _ g => g

theorem fair (a : P.Stage i c) (b : P.ready q c) :
    ∃ d, P.Stage (S (pair q i)) d ∧ P.done q d := by
  obtain ⟨e,h,u⟩ := P.exists_stage (pair q i)
  have p := P.later _ _ _ (P.persistent a h (le_of_lt (snd_lt_pair _ _))) b
  obtain ⟨d,k⟩ := P.next_exists (pair q i) u
  exact ⟨_,P.advance h k,k.1.2.2 q i rfl p⟩

theorem joins (a : P.Stage i c) (b : P.Stage j d) :
    ∃ k e, P.Stage k e ∧ P.Ext c e ∧ P.Ext d e := by
  rcases lt_trichotomy i j with h|h|h
  · exact ⟨_,_,b,P.persistent a b (le_of_lt h),fun _ g => g⟩
  · exact ⟨_,_,b,P.persistent a b (.inr h),fun _ g => g⟩
  exact ⟨_,_,a,fun _ g => g,P.persistent b a (le_of_lt h)⟩

end Process
end
end F1PA.Reading
