import F1PA.MatrixQuantifier
/-! Semantic invariant of each of the four kinds of substitution row.
The same statement handles positive and negative occurrences of a
subformula, including the antecedent of an implication. -/
namespace F1PA.Reading.Matrix
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u v w p r s B : M}

def Valid (r : M) :=
  (∃ a i s, r = tag 0 [a,i,s] ∧ Drops a i s) ∨
  (∃ v c, r = tag 1 [v,c] ∧ ∀ s, Term c s v) ∨
  (∃ a h x y, r = tag 2 [a,h,x,y] ∧ ∀ s t, Frames a h s t → Twin x s y t) ∨
  (∃ a h p q, r = tag 3 [a,h,p,q] ∧ ∀ s t, Frames a h s t → Agree p s q t)

theorem valid_def : Definable (Valid (M:=M)) := by
  simp only [Definable,Valid,tag,List.foldr,Term,Large]
  apply dp_or
  · apply dp_ex; apply dp_ex; apply dp_ex
    apply dp_and
    · matrix_def
    unfold Drops DropClosed
    matrix_def
  apply dp_or
  · matrix_def
  apply dp_or
  · apply dp_ex; apply dp_ex; apply dp_ex; apply dp_ex
    apply dp_and
    · matrix_def
    apply dp_all; apply dp_all
    apply dp_imp
    · apply app₄ frame_def <;> matrix_def
    apply app₄ twin_def <;> matrix_def
  apply dp_ex; apply dp_ex; apply dp_ex; apply dp_ex
  apply dp_and
  · matrix_def
  apply dp_all; apply dp_all
  apply dp_imp
  · apply app₄ frame_def <;> matrix_def
  apply app₄ agree_def <;> matrix_def

variable [IsPA M]
local macro "unpack_sub" : tactic =>
  `(tactic| (intro d; simpa [Valid,tag,Internal.pair_eq,num_inj,and_assoc] using d))

theorem dr : Valid (tag 0 [a,i,s]) → Drops a i s := by unpack_sub
theorem nr : Valid (tag 1 [v,c]) → ∀ s, Term c s v := by unpack_sub
theorem tr : Valid (tag 2 [a,h,x,y]) → ∀ s t, Frames a h s t → Twin x s y t := by unpack_sub
theorem mr : Valid (tag 3 [a,h,p,q]) → ∀ s t, Frames a h s t → Agree p s q t := by unpack_sub

theorem row (H : Sequence.Rule Valid r) : Valid r := by
  rcases H with drop|number|term|matrix
  · obtain ⟨a,i,s,rfl,d⟩ := drop
    refine .inl ⟨_,_,_,rfl,?_⟩
    rcases d with ⟨rfl,rfl⟩|⟨x,b,j,rfl,rfl,g⟩
    · exact drops_start _
    exact drops_next _ (dr g)
  · obtain ⟨v,c,rfl,d⟩ := number
    refine .inr (.inl ⟨_,_,rfl,?_⟩)
    rcases d with ⟨rfl,rfl⟩|⟨x,b,rfl,rfl,g⟩
    · exact Term.zero
    exact fun s => (nr g s).succ
  · obtain ⟨a,h,t,u,rfl,d⟩ := term
    refine .inr (.inr (.inl ⟨_,_,_,_,rfl,?_⟩))
    intro s l f
    rcases d with ⟨i,rfl,d⟩|⟨rfl,rfl⟩|⟨x,y,rfl,rfl,p⟩|⟨x,y,z,w,g,k,e⟩
    · rcases d with ⟨i',rfl⟩|⟨j,v,rfl,⟨b,z⟩,n⟩
      · obtain ⟨x,r,t⟩ := f.2.2.1 i i'
        exact ⟨_,Term.var r,Term.var t⟩
      exact ⟨v,Term.var (f.2.2.2 j v _ (dr z)),nr n _⟩
    · exact ⟨_,Term.zero _,Term.zero _⟩
    · exact (tr p _ _ f).next
    exact (tr g _ _ f).combine (tr k _ _ f) e
  obtain ⟨a,h,p,q,rfl,d⟩ := matrix
  refine .inr (.inr (.inr ⟨_,_,_,_,rfl,?_⟩))
  intro s t f
  rcases d with ⟨rfl,rfl⟩|⟨x,y,z,w,d⟩
  · exact Agree.of_common (Verdict.bottom _) (Verdict.bottom _)
  rcases d with ⟨l,g,k⟩|⟨l,g,k⟩|⟨l,g,k⟩
  · obtain ⟨_,m,n⟩ := tr g _ _ f
    obtain ⟨_,u,v⟩ := tr k _ _ f
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Agree.of_common (Verdict.eq m u) (Verdict.eq n v)
    exact Agree.of_common (Verdict.less m u) (Verdict.less n v)
  · obtain ⟨m,n⟩ := mr g _ _ f
    obtain ⟨u,v⟩ := mr k _ _ f
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Agree.of_common (m.impl u) (n.impl v)
    exact Agree.of_common (m.conj u) (n.conj v)
  exact Agree.quant (tr g _ _ f) (fun i => mr k _ _ (f.push i)) l

end
end F1PA.Reading.Matrix

