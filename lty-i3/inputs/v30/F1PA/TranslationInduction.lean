import F1PA.QuantifierTransport
/-! Induction on the very translation tape that occurs in the
antecedent of reflection. No standardness bound on row indices. -/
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
variable {C : Chart D} (R : C.Arithmetic H)


variable (U : C.Requests H)
include R U
open LTF.Transfer.Tapes (close)

theorem row (d : Tr.rules (fun b => C.Rule H b ∧ Prov Tr.rules b) r) : C.Rule H r := by
  rcases d with l|m|k
  · have s := Tr.mono (Q:=C.Rule H) (P:=fun b => C.Rule H b ∧ Prov Tr.rules b)
      (fun _ h => h.1) _ (.inl l)
    obtain ⟨h,t,z,f,rfl,_⟩ := l
    rcases s with u|⟨_,_,_,e,_⟩|⟨_,_,_,e,_⟩
    · exact term R u
    · simp [tag,Internal.pair_eq,num_inj] at e
    simp [tag,Internal.pair_eq,num_inj] at e
  · obtain ⟨h,p,f,rfl,o⟩ := m
    refine .inr (.inl ⟨_,_,_,rfl,?_⟩)
    rcases o with ⟨rfl,rfl⟩|⟨u,v,g,l,o⟩
    · exact falsity
    rcases o with ⟨j,k,z⟩|⟨j,k,z⟩|⟨j,k,z⟩
    · exact comparison R (value_row j.1) (value_row k.1) z
    · exact bool (formula_row j.1) (formula_row k.1) z
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact universal_matrix R U (value_row j.1) (formula_row k.1) k.2
    exact existential_matrix R U (value_row j.1) (formula_row k.1) k.2
  obtain ⟨h,b,f,rfl,_⟩ := k
  exact .inr (.inr ⟨_,_,_,rfl⟩)

theorem sound (tape : Prov Tr.rules r) : C.Rule H r := by
  obtain ⟨B,l,c,w,i,u,_,z⟩ := tape
  let P := fun i => lt i l → ∀ r, Sequence.Read B c i r → C.Rule H r ∧ Prov Tr.rules r
  have d : Definable P := by
    unfold Definable P
    apply dp_imp (dp_lt (dt_var 0) (dt_const l))
    apply dp_all
    exact dp_imp (app₂ (LTF.H.digit_def B c) (dt_var 1) (dt_var 0))
      (dp_and (app₁ (C.rule_def (H:=H)) (dt_var 0)) (app₁ Tr.prov_def (dt_var 0)))
  suffices P i from (this u _ z).1
  apply strong_induction_on i d
  intro j ih e y k
  obtain ⟨a,v,g⟩ := w.2.2 j e
  rw [k.unique v]
  have h : Tr.rules (fun b => C.Rule H b ∧ Prov Tr.rules b) a := by
    apply Tr.mono _ a g
    rintro b ⟨m,p,t⟩
    exact ih m p (lt_trans p e) _ t
  exact ⟨row R U h,close Translation.finite (Tr.mono (fun _ m => m.2) a h)⟩

theorem translated (tape : Prov Tr.rules (tag 1 [h,p,f])) (n : C.Named h a) :
    Persists H (fun w => ∀ s, C.Slot w h a s → (Holds p s ↔ D.test f a)) :=
  (formula_row (sound R U tape)).2 _ n

theorem realizations : D.Realizations := by
  intro a n p q f sub tr b h j
  have k : C.Named n b := by
    intro i r
    have m := C.accepted _ (h i r)
    rwa [C.entry] at m
  obtain ⟨w,z⟩ := (translated R U tr k).get
  obtain ⟨s,t,d,u⟩ := fill a n (C.assigned w b) (fun _ _ => ⟨_,rfl⟩)
  have l : Loaded n t := by
    intro i r
    obtain ⟨x,_,o⟩ := d.2.2.1 i r
    exact ⟨_,o⟩
  exact ⟨s,d.1,(substitution sub d).mpr ((z t ⟨l,u⟩).mpr j)⟩

end Chart

end
end F1PA.Reading.Transport

