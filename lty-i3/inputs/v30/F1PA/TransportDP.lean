import F1PA.TrialEnvironment
/-! Internal formulas for the induction on translation instructions. -/
namespace F1PA.Reading.Transport
open LTF.A.Model F1PA.Reading.Matrix
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : M}
variable {D : Diagram M} {A : Agenda M} {T : Trials M} {H : A.Feasible T}


omit [IsPA M] in
theorem initial_def : Definable₄ (fun h a b (_ : M) => Initial h a b) := by
  have k : Definable₄ (fun h a b (_ : M) => ∀ j, lt j h → ∃ x, Store.get a j x ∧ Store.get b j x) := by
    unfold Definable₄ Store.get Store.one bit
    matrix_def
  simp only [Store.lookup,exists_eq_left'] at k
  exact k

omit [IsPA M] in
theorem loaded_def : Definable₂ (Loaded (M:=M)) := by
  unfold Definable₂ Loaded Gets Drops DropClosed
  matrix_def

omit [IsPA M] in
theorem term_def : Definable₄ (fun t s v (_ : M) => Term t s v) := by
  unfold Definable₄ Term LTF.A.Model.Cutoff.Large
  matrix_logic

omit [IsPA M] in
theorem total_def : Definable₂ (Total (M:=M)) := by
  unfold Definable₂ Total
  apply dp_all
  apply dp_imp (app₂ loaded_def (dt_var 1) (dt_var 0))
  apply dp_ex
  exact app₄ term_def (dt_var 3) (dt_var 1) (dt_var 0) (dt_const (num 0))

omit [IsPA M] in
theorem defined_def : Definable₂ (Defined (M:=M)) := by
  unfold Definable₂ Defined
  apply dp_all
  apply dp_imp (app₂ loaded_def (dt_var 1) (dt_var 0))
  unfold Verdict LTF.A.Model.Cutoff.Large Marked LTF.A.Model.Value
  matrix_logic

theorem dp_persists {n : Nat} (H : A.Feasible T) {P : (Fin n → M) → M → Prop}
    (d : DP (n:=n+4) (fun e => P (fun i => e i.succ.succ.succ.succ) (e 0))) :
    DP (fun e => Persists H (P e)) := by
  unfold Persists
  apply dp_ex; apply dp_ex; apply dp_ex
  apply dp_and (app₂ (A.process T H).stage_def (dt_var 2) (dt_var 1))
  apply dp_all
  apply dp_imp (app₂ T.largeDef (dt_var 0) (dt_var 1))
  apply dp_imp (app₂ T.meets_def (dt_var 0) (dt_var 2))
  exact d

namespace Chart
variable (C : Chart D)

theorem act_def : Definable₄ (fun t s w x => Term t s (C.val w x)) := by
  have d : Definable₄ (fun t s w x => ∃ v, C.val w x = v ∧ Term t s v) := by
    unfold Definable₄
    apply dp_ex
    exact dp_and (app₄ (R:=fun w x v _ => C.val w x = v) C.arithmetic
      (dt_var 3) (dt_var 4) (dt_var 0) (dt_const (num 0)))
      (app₄ term_def (dt_var 1) (dt_var 2) (dt_var 0) (dt_const (num 0)))
  simpa only [exists_eq_left'] using d

include C in
theorem eq_entry_def : Definable₄ (fun b z x (_ : M) => D.same.r (Store.read b z) x) := by
  have k : Definable₄ (fun b z x (_ : M) => ∃ v, Store.get b z v ∧ D.same.r v x) := by
    unfold Definable₄
    apply dp_ex
    apply dp_and
    · unfold Store.get Store.one bit
      matrix_def
    exact app₂ C.equalities (dt_var 0) (dt_var 3)
  simpa only [Store.lookup,exists_eq_left'] using k

end Chart

end
end F1PA.Reading.Transport

