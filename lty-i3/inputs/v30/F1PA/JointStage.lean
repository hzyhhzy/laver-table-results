import F1PA.CommonStage
/-! Boundedly many requirements can have witnesses of unbounded size.
Only their index set is assumed internally bounded. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

namespace Process
variable [IsPA M] (P : Process M)

theorem jointly (n : M) {Q : M → M → Prop} (D : Definable₂ Q)
    (mono : ∀ i c d, P.Ext c d → Q i c → Q i d)
    (s : ∀ a, lt a n → ∃ i c, P.Stage i c ∧ Q a c) :
    ∃ i c, P.Stage i c ∧ ∀ a, lt a n → Q a c := by
  let R := fun n => ∃ i c, P.Stage i c ∧ ∀ a, lt a n → Q a c
  have g : Definable R := by
    unfold Definable R
    apply dp_ex; apply dp_ex
    apply dp_and (app₂ P.stage_def (dt_var 1) (dt_var 0))
    apply dp_all
    exact dp_imp (dp_lt (dt_var 0) (dt_var 3)) (app₂ D (dt_var 0) (dt_var 1))
  let B := fun n => (∀ a, lt a n → ∃ i c, P.Stage i c ∧ Q a c) → R n
  have b : Definable B := by
    unfold Definable B
    apply dp_imp _ (app₁ g (dt_var 0))
    apply dp_all
    apply dp_imp (dp_lt (dt_var 0) (dt_var 1))
    apply dp_ex; apply dp_ex
    exact dp_and (app₂ P.stage_def (dt_var 1) (dt_var 0))
      (app₂ D (dt_var 2) (dt_var 0))
  suffices B n from this s
  apply induction_on n b
  · exact fun _ => ⟨_,_,P.initial_stage,fun a h => (not_lt_zero _ h).elim⟩
  intro t ih v
  obtain ⟨i,c,k,z⟩ := ih (fun a h => v a (lt_trans h (lt_succ_self t)))
  obtain ⟨j,d,r,m⟩ := v t (lt_succ_self _)
  obtain ⟨l,e,x,y,w⟩ := P.joins k r
  refine ⟨_,_,x,?_⟩
  intro a h
  rcases lt_succ.mp h with f|rfl
  · exact mono _ _ _ y (z _ f)
  exact mono _ _ _ w m

end Process

structure TestCodes (M : Type) [Ops M] where
  mark : M → M → M
  arith : Definable₂ (fun q z => ∃ p a, q = pair p a ∧ z = mark p a)

namespace TestCodes
variable [IsPA M] (T : TestCodes M) (P : Process M)
variable {r : Nat} {p b u : (Fin r → M) → M}

theorem dp_mark (v : DT p) (w : DT b) (z : DT u) :
    DP (fun e => u e = T.mark (p e) (b e)) := by
  apply dp_change (app₂ T.arith (dt_pair v w) z)
  intro e
  constructor
  · rintro ⟨x,y,h,f⟩
    obtain ⟨rfl,rfl⟩ := pair_inj h
    exact f
  exact fun h => ⟨_,_,rfl,h⟩

theorem dp_has (c : DT u) (v : DT p) (w : DT b) :
    DP (fun e => P.has (u e) (T.mark (p e) (b e))) := by
  have h : DP (fun e => ∃ y, y = T.mark (p e) (b e) ∧ P.has (u e) y) := by
    apply dp_ex
    exact dp_and (T.dp_mark (raiseDT v) (raiseDT w) (dt_var 0))
      (app₂ P.hasDef (raiseDT c) (dt_var 0))
  exact dp_change h (by intro e; simp)

theorem truth_def : Definable₂ (fun p a => P.Selected (T.mark p a)) := by
  unfold Definable₂ Process.Selected
  apply dp_ex; apply dp_ex
  exact dp_and (app₂ P.stage_def (dt_var 1) (dt_var 0))
    (T.dp_has P (dt_var 0) (dt_var 2) (dt_var 3))

end TestCodes
end
end F1PA.Reading
