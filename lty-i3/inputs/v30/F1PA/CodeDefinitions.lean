import F1PA.AssignmentCodes
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov tag)
open F1PA.Internal (dt_tag2 dt_tag4)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M X : Type} [Ops M] {n : Nat} {k : Kind}
variable {V : Interpretation M X} {a b c x y z i j p q s : (Fin n → M) → M}


theorem raiseDT (h : DT x) : DT (n:=n+1) (fun e => x (fun i => e i.succ)) := by
  obtain ⟨L,u⟩ := h
  refine ⟨L,fun ρ hr => ?_⟩
  obtain ⟨t,d⟩ := u ρ hr
  exact ⟨t.lift,fun e => (val_lift (join ρ (fun i => e i.succ)) (e 0) t).trans (d _)⟩

namespace Codes
variable [IsPA M] (C : Codes V)

theorem dp_same (u : DT a) (v : DT i) (w : DT b) (p : DT j) :
    DP (fun e => C.env (a e) (i e) = C.env (b e) (j e)) := by
  apply dp_change (app₁ C.eqDef (dt_tag4 0 u v w p))
  intro e
  simp [SameValue,tag,Internal.tag,Internal.pair_eq,and_assoc]

theorem dp_named (u : DT a) (v : DT i) (w : DT b) :
    DP (fun e => C.env (a e) (i e) = V.name (b e)) := by
  apply dp_change (app₁ C.nameDef (dt_tag3 0 u v w))
  intro e
  simp [NamedValue,tag,Internal.pair_eq,and_assoc]

theorem dp_edit (u : DT a) (v : DT i) (w : DT b) (p : DT j) (d : DT c) :
    DP (fun e => C.Edit (a e) (i e) (b e) (j e) (c e)) := by
  apply dp_change _ (fun _ => (C.edit_iff ..).symm)
  apply dp_and (C.dp_same d v w p)
  apply dp_all
  exact dp_imp (dp_not (dp_eq (dt_var 0) (raiseDT v)))
    (C.dp_same (raiseDT d) (dt_var 0) (raiseDT u) (dt_var 0))

include C
omit [IsPA M] in
theorem dp_true (u : DT p) : DP (fun e => V.TrueAtAll (p e)) := by
  apply dp_change _ (fun _ => (C.all_iff _).symm)
  apply dp_all
  exact app₂ C.truthDef (raiseDT u) (dt_var 0)

theorem dp_ind (u : DT p) (v : DT i) : DP (fun e => V.Independent (p e) (i e)) := by
  apply dp_change _ (fun _ => (C.ind_iff ..).symm)
  apply dp_all; apply dp_all; apply dp_all
  apply dp_imp (C.dp_edit (dt_var 2) (raiseDT (raiseDT (raiseDT v))) (dt_var 1)
    (dt_const _) (dt_var 0))
  exact dp_iff (app₂ C.truthDef (raiseDT (raiseDT (raiseDT u))) (dt_var 0))
    (app₂ C.truthDef (raiseDT (raiseDT (raiseDT u))) (dt_var 2))

theorem dp_below (u : DT p) (v : DT i) : DP (fun e => V.Below (p e) (i e)) := by
  unfold Interpretation.Below
  apply dp_all
  exact dp_imp (dp_not (dp_lt (dt_var 0) (raiseDT v))) (C.dp_ind (raiseDT u) (dt_var 0))

theorem dp_subst (u : DT p) (v : DT i) (w : DT j) (d : DT q) :
    DP (fun e => V.Subst (p e) (i e) (j e) (q e)) := by
  apply dp_change _ (fun _ => (C.subst_iff ..).symm)
  apply dp_all; apply dp_all
  apply dp_imp (C.dp_edit (dt_var 1) (raiseDT (raiseDT v)) (dt_var 1) (raiseDT (raiseDT w)) (dt_var 0))
  exact dp_iff (app₂ C.truthDef (raiseDT (raiseDT d)) (dt_var 1))
    (app₂ C.truthDef (raiseDT (raiseDT u)) (dt_var 0))

theorem dp_names (u : DT a) (v : DT i) (w : DT p) :
    DP (fun e => V.Names (a e) (i e) (p e)) := by
  apply dp_change _ (fun _ => (C.names_iff ..).symm)
  apply dp_and (dp_lt v (dt_const _))
  apply dp_all
  exact dp_imp (C.dp_named (dt_var 0) (raiseDT v) (raiseDT u))
    (app₂ C.truthDef (raiseDT w) (dt_var 0))

theorem hit : Definable₂ V.Hit := by
  unfold Definable₂
  apply dp_change _ (fun _ => (C.hit_iff ..).symm)
  apply dp_ex
  apply dp_and
  · apply dp_all
    apply dp_imp (dp_lt (dt_var 0) (dt_var 2))
    apply dp_ex; apply dp_ex
    exact dp_and (C.dp_same (dt_var 0) (dt_var 1) (dt_var 3) (dt_var 2))
      (app₂ C.truthDef (dt_natCode (dt_var 1)) (dt_var 0))
  exact app₂ C.truthDef (dt_var 2) (dt_var 0)

theorem row (k : Kind) : Definable (V.CheckRow k) := by
  unfold Definable Interpretation.CheckRow
  apply dp_or
  · apply dp_ex; apply dp_ex
    apply dp_and (dp_eq (dt_var 2) (dt_tag2 0 (dt_var 1) (dt_var 0)))
    exact dp_and (app₁ (ZF.defProv k) (dt_tag2 0 (dt_var 1) (dt_var 0)))
      (C.dp_below (dt_var 1) (dt_var 0))
  apply dp_or
  · apply dp_ex; apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_tag2 1 (dt_var 1) (dt_var 0)))
      (C.dp_ind (dt_var 1) (dt_var 0))
  apply dp_or
  · apply dp_ex; apply dp_ex; apply dp_ex; apply dp_ex
    exact dp_and (dp_eq (dt_var 4) (dt_tag4 2 (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0)))
      (C.dp_subst (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0))
  apply dp_or
  · apply dp_ex; apply dp_ex; apply dp_ex
    exact dp_and (dp_eq (dt_var 3) (dt_tag3 3 (dt_var 2) (dt_var 1) (dt_var 0)))
      (dp_imp (C.dp_true (dt_var 2)) (C.dp_true (dt_var 0)))
  apply dp_or
  · apply dp_ex; apply dp_ex; apply dp_ex
    exact dp_and (dp_eq (dt_var 3) (dt_tag3 4 (dt_var 2) (dt_var 1) (dt_var 0)))
      (C.dp_names (dt_var 2) (dt_var 1) (dt_var 0))
  apply dp_ex
  exact dp_and (dp_eq (dt_var 1) (Internal.dt_pair (dt_const (num 5)) (Internal.dt_pair (dt_var 0) (dt_const (num 0))))) (C.dp_true (dt_var 0))

end Codes
end
end F1PA.Reading
