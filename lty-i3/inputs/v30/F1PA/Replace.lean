import F1PA.ZFHilbert
import F1PA.Prepared

/-! Lift one proof of the fixed implication to the external numeral schemes
and then to arbitrary proof tapes. The replacement induction is internal. -/
namespace F1PA.ZF
open LTF.A.Model
open LTF.A.Model.Sequence (Prov)
open LTF.B.FromTape.Source
open LTF.Transfer.Tapes (replaceRows monotone)
open Laver.Arith (Form Sub Proof PA)
noncomputable section
variable {M : Type} [Ops M] [IsPA M]

theorem replace_axiom (d : TheoremOf .cone (uniform (M:=M))) {m a : M}
    (pos : lt (num 0) m) (numeral : Row .cone 4 [m,num 0,a])
    (wf : Formed .cone (sentence .seg a)) : TheoremOf .cone (sentence .seg a) := by
  have t := specialize d (of_sentence wf)
  have w := (of_imp (typed t)).1
  have c : TheoremOf .cone (sentence .cone a) :=
    proof_in ⟨w,.inr (.inr (.inl ⟨m,a,pos,numeral,rfl⟩))⟩
  exact proof_in ⟨wf,.inr (.inr (.inr (.inl ⟨_,c,t⟩)))⟩

theorem replace_row (d : TheoremOf .cone (uniform (M:=M))) (r : M)
    (s : step .seg (Prov (step .cone)) r) : Prov (step .cone) r := by
  rcases s with aux|⟨q,rfl,formed,reason⟩
  · exact append_row (.inl aux)
  rcases reason with logi|zf|⟨m,a,pos,got,rfl⟩|other
  · exact proof_in ⟨formed,.inl logi⟩
  · exact proof_in ⟨formed,.inr (.inl zf)⟩
  · exact replace_axiom d pos got formed
  · exact proof_in ⟨formed,.inr (.inr (.inr other))⟩

theorem convert (d : TheoremOf .cone (uniform (M:=M))) (q : M)
    (p : TheoremOf .seg q) : TheoremOf .cone q :=
  replaceRows (defProv .cone) (monotone (finite .seg)) (replace_row d) p

theorem convert_tape (d : TheoremOf .cone (uniform (M:=M))) (q r : M)
    (p : sat (Internal.values q r) (Prf .seg)) :
    ∃ e, sat (Internal.values q e) (Prf .cone) :=
  (code_iff .cone q).mpr (convert d q ((code_iff .seg q).mp ⟨r,p⟩))

theorem translation_of_models
    (h : ∀ (A : Type) [Ops A] [IsPA A], TheoremOf .cone (uniform (M:=A))) :
    PA ProofTranslation := by
  apply completeness
  intro A _ _
  change ∀ q r : A, sat (Internal.values q r) (Prf .seg) →
    sat (Internal.values q r) (.ex ((Prf .cone).sub qe))
  intro q r p
  obtain ⟨e,g⟩ := convert_tape (h A) q r p
  rw [sat_ex]
  refine ⟨e,?_⟩
  rw [sat_sub]
  have a : (fun i => val (ext e (Internal.values q r)) (qe i)) = Internal.values q e := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  rw [a]; exact g

end
end F1PA.ZF
