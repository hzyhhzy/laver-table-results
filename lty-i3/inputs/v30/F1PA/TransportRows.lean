import F1PA.TransportDP
/-! Translation row invariants. The premise for a bounded subformula
records that its code actually occurs in a valid translation. -/
namespace F1PA.Reading.Transport
open LTF.A.Model F1PA.Reading.Matrix
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : M}
variable {D : Diagram M} {A : Agenda M} {T : Trials M} {H : A.Feasible T}


namespace Chart
variable (C : Chart D)

theorem out_def : Definable₄ (fun h t z f => C.Out h t z f H) := by
  unfold Definable₄ Out
  apply dp_and (app₂ total_def (dt_var 0) (dt_var 1))
  apply dp_all
  apply dp_imp (app₂ C.named_def (dt_var 1) (dt_var 0))
  apply dp_ex
  apply dp_and (app₁ C.numbers (dt_var 0))
  apply dp_and
  · apply dp_all
    apply dp_imp (app₄ initial_def (dt_var 3) (dt_var 2) (dt_var 0) (dt_const (num 0)))
    exact dp_iff (app₂ D.truthDef (dt_var 6) (dt_var 0))
      (app₄ C.eq_entry_def (dt_var 0) (dt_var 5) (dt_var 1) (dt_const (num 0)))
  apply dp_persists H
  apply dp_all
  exact dp_imp (app₄ C.slot_def (dt_var 1) (dt_var 7) (dt_var 6) (dt_var 0))
    (app₄ C.act_def (dt_var 8) (dt_var 0) (dt_var 1) (dt_var 5))

theorem correct_def : Definable₄ (fun h p f (_ : M) => C.Correct h p f H) := by
  unfold Definable₄ Correct
  apply dp_and (app₂ defined_def (dt_var 0) (dt_var 1))
  apply dp_all
  apply dp_imp (app₂ C.named_def (dt_var 1) (dt_var 0))
  apply dp_persists H
  apply dp_all
  exact dp_imp (app₄ C.slot_def (dt_var 1) (dt_var 6) (dt_var 5) (dt_var 0))
    (dp_iff (dp_holds (dt_var 7) (dt_var 0)) (app₂ D.truthDef (dt_var 8) (dt_var 5)))

def Rule (H : A.Feasible T) (r : M) :=
  (∃ h t z f, r = tag 0 [h,t,z,f] ∧ C.Out h t z f H) ∨
  (∃ h p f, r = tag 1 [h,p,f] ∧ C.Correct h p f H) ∨
  (∃ h b f, r = tag 2 [h,b,f])

theorem rule_def : Definable (C.Rule H) := by
  simp only [Definable,Rule,tag,List.foldr]
  apply dp_or
  · apply dp_ex; apply dp_ex; apply dp_ex; apply dp_ex
    apply dp_and
    · matrix_def
    exact app₄ (C.out_def (H:=H)) (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0)
  apply dp_or
  · apply dp_ex; apply dp_ex; apply dp_ex
    apply dp_and
    · matrix_def
    exact app₄ (C.correct_def (H:=H)) (dt_var 2) (dt_var 1) (dt_var 0) (dt_const (num 0))
  matrix_def

variable {C}
theorem value_row (d : C.Rule H (tag 0 [h,t,z,f])) : C.Out h t z f H := by
  simpa [Rule,tag,Internal.pair_eq,num_inj,and_assoc] using d

theorem formula_row (d : C.Rule H (tag 1 [h,p,f])) : C.Correct h p f H := by
  simpa [Rule,tag,Internal.pair_eq,num_inj,and_assoc] using d

end Chart

end
end F1PA.Reading.Transport

