import F1PA.MatrixRows
/-! Readback after arbitrary internally coded substitution. The
certificate, formula, parameter list and witness count all belong to M. -/
namespace F1PA.Reading.Matrix
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u v w p r s B : M}

variable [IsPA M]

theorem sound (tape : Prov Sequence.Rule r) : Valid r := by
  obtain ⟨B,l,c,w,i,u,_,z⟩ := tape
  let P := fun i => lt i l → ∀ r, Sequence.Read B c i r → Valid r
  have d : Definable P := by
    unfold Definable P
    apply dp_imp (dp_lt (dt_var 0) (dt_const l))
    apply dp_all
    exact dp_imp (app₂ (LTF.H.digit_def B c) (dt_var 1) (dt_var 0)) (app₁ valid_def (dt_var 0))
  suffices P i from this u _ z
  apply strong_induction_on i d
  intro j ih e y k
  obtain ⟨a,v,g⟩ := w.2.2 j e
  rw [k.unique v]
  apply row
  apply Sequence.mono _ a g
  rintro b ⟨m,p,t⟩
  exact ih m p (lt_trans p e) _ t

theorem substitution (tape : Prov Sequence.Rule (tag 3 [a,n,p,q])) (f : Frames a n s t) :
    Holds p s ↔ Holds q t := (mr (sound tape) s t f).1.exact

/-- Each numeric slot needs an actual value. The positive bounded
atom concerns only q applied to those slots, with the empty tail.
The original assignment a is restored by this theorem. -/
theorem read (tape : Prov Sequence.Rule (tag 3 [a,n,p,q]))
    {V : M → M → Prop} (d : Definable₂ V) (l : ∀ i, lt i n → ∃ x, V i x)
    (truth : ∀ t, Drops t n (num 0) → Reads V n t → Holds q t) :
    ∃ s, Drops s n a ∧ Holds p s := by
  obtain ⟨s,t,f,k⟩ := fill a n d l
  exact ⟨s,f.1,(substitution tape f).mpr (truth t f.2.1 k)⟩

end
end F1PA.Reading.Matrix

