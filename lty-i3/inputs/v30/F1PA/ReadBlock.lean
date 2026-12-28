import F1PA.ReadProof

namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov Read Seen Good)
open LTF.B.FromTape.Source
noncomputable section
set_option maxHeartbeats 1100000
variable {M X : Type} [Ops M] {p q a b c h i j x y z m : M} {k : Kind}

open LTF.A.Model.Sequence (tag)
open F1PA.Internal (dt_pair)
variable {n : Nat} {f g : M}

theorem dt_tag3 (k : Nat) {a b c : (Fin n → M) → M} (p : DT a) (q : DT b) (r : DT c) :
    DT (fun e => tag k [a e,b e,c e]) :=
  dt_pair (dt_const _) (dt_pair p (dt_pair q (dt_pair r (dt_const _))))

namespace Translation
open LTF.Transfer.Tapes
open F1PA.Tr (valRow matRow blkRow prov_def)

theorem finite : Finitary (Tr.rules (M:=M)) := by
  intro r
  unfold Tr.rules valRow matRow blkRow
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

variable [IsPA M]

theorem last {r : M} (h : Prov Tr.rules r) : Tr.rules (Prov Tr.rules) r := by
  obtain ⟨B,l,c,tape,i,hi,_,rd⟩ := h
  obtain ⟨t,rt,st⟩ := tape.2.2 i hi
  rw [rd.unique rt]
  refine Tr.mono ?_ t st
  rintro u ⟨j,hj,ru⟩
  let P := fun a => lt a l → ∀ b, Read B c a b → Prov Tr.rules b
  have d : Definable P := by
    unfold Definable P
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const l)
    apply dp_all
    exact dp_imp (app₂ (LTF.H.digit_def B c) (dt_var 1) (dt_var 0))
      (app₁ prov_def (dt_var 0))
  suffices P j from this (lt_trans hj hi) _ ru
  apply strong_induction_on j d
  intro v ih vl b rb
  obtain ⟨w,rw',sw⟩ := tape.2.2 v vl
  rw [rb.unique rw']
  apply close finite
  refine Tr.mono ?_ w sw
  rintro z ⟨y,yv,ry⟩
  exact ih y yv (lt_trans yv vl) _ ry

theorem block (t : Prov Tr.rules (tag 2 [h,pair m p,f])) :
    (m = num 0 ∧ Prov Tr.rules (tag 1 [h,p,f])) ∨
    (∃ j g, m = S j ∧ Prov Tr.rules (tag 2 [S h,pair j p,g]) ∧
      f = ZCode.ex h (ZCode.conj (ZCode.isNat h) g)) := by
  rcases last t with ⟨_,_,_,_,e,_⟩|⟨_,_,_,e,_⟩|⟨h',b',f',e,k',p',rfl,d⟩
  · simp [tag,Internal.pair_eq,num_inj] at e
  · simp [tag,Internal.pair_eq,num_inj] at e
  · simp only [tag,List.foldr,Internal.pair_eq] at e
    rcases e with ⟨_,rfl,⟨rfl,rfl⟩,rfl,_⟩
    exact d

end Translation

namespace Interpretation
variable (V : Interpretation M X)

/-- An internal natural is a value accepted by the guard of the
actual translation. The index of its witnessing name may be nonstandard. -/
def Numeric (u : X) := ∃ i s, V.good s ∧ s i = u ∧ V.holds (ZCode.isNat i) s
def Hit (h f : M) := ∃ s, V.good s ∧ (∀ i, lt i h → V.Numeric (s i)) ∧ V.holds f s

variable [IsPA M]
theorem open_one (t : V.Hit h (ZCode.ex h (ZCode.conj (ZCode.isNat h) g))) : V.Hit (S h) g := by
  obtain ⟨s,gs,nums,r⟩ := t
  obtain ⟨x,hx⟩ := (V.exists_ gs _ _).mp r
  have gx := V.update gs h x
  obtain ⟨nx,truth⟩ := (V.conj gx _ _).mp hx
  refine ⟨_,gx,?_,truth⟩
  intro i hi
  rcases lt_succ.mp hi with ih | rfl
  · rw [away _ _ (diff ih)]
    exact nums i ih
  · exact ⟨_,_,gx,rfl,nx⟩

/-- The outer witness count is a PA variable. The induction invariant
only quantifies over the current stack depth and the current formula. -/
theorem open_block (D : Definable₂ V.Hit)
    (t : Prov Tr.rules (tag 2 [h,pair m p,f])) (u : V.Hit h f) :
    ∃ g, Prov Tr.rules (tag 1 [add h m,p,g]) ∧ V.Hit (add h m) g := by
  let P (m : M) := ∀ h f, Prov Tr.rules (tag 2 [h,pair m p,f]) → V.Hit h f →
    ∃ g, Prov Tr.rules (tag 1 [add h m,p,g]) ∧ V.Hit (add h m) g
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_all; apply dp_imp
    · exact app₁ Tr.prov_def (dt_tag3 2 (dt_var 1)
        (dt_pair (dt_var 2) (dt_const p)) (dt_var 0))
    apply dp_imp
    · exact app₂ D (dt_var 1) (dt_var 0)
    apply dp_ex; apply dp_and
    · exact app₁ Tr.prov_def (dt_tag3 1 (dt_add (dt_var 2) (dt_var 3))
        (dt_const p) (dt_var 0))
    · exact app₂ D (dt_add (dt_var 2) (dt_var 3)) (dt_var 0)
  suffices P m from this h f t u
  apply induction_on m dp
  · intro a b tr hit
    rcases Translation.block tr with ⟨_,d⟩ | ⟨j,_,e,_⟩
    · rw [add_zero]; exact ⟨_,d,hit⟩
    · exact False.elim (succ_ne_zero j e.symm)
  · intro j ih a b tr hit
    rcases Translation.block tr with ⟨e,_⟩ | ⟨i,g,e,d,rfl⟩
    · exact False.elim (succ_ne_zero j e)
    · have eq := succ_inj e
      subst i
      rw [add_succ,← succ_add]
      exact ih _ g d (V.open_one hit)

end Interpretation

end
end F1PA.Reading

