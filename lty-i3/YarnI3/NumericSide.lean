import YarnI3.NumericMeaning

/-! The five semantic tests of the reading invariant are first-order definable with one truth set as a parameter. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Numeric
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
open LTF.B.FromTape.Source (equal member impS negS allS)
open F1PA.Reading (Interpretation put here away)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V j a q : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

namespace Solution
variable [IsPA M] (h : Solution A D a b) (nat : ∀ i, r (A.bar i) D)
variable {e : M → InSet r D} {p q i j m l : M}
include h

variable {p q i j m l : I → M}


theorem valid_def (u : Var Γ (fun e => A.bar (p e))) :
    Local r Γ (fun e => (h.model nat).TrueAtAll (p e)) := by
  simp only [h.valid_iff]
  apply Local.all
  exact (Local.maps (Var.top _) (.const _) (.const _)).imp
    (Local.at_ (.const _) u.wk (Var.top _))

theorem independent_def (u : Var Γ (fun e => A.bar (p e))) (v : Var Γ (fun e => A.bar (i e))) :
    Local r Γ (fun e => (h.model nat).Independent (p e) (i e)) := by
  simp only [h.independent_iff]
  apply Local.all
  apply Local.imp (Local.maps (Var.top _) (.const _) (.const _))
  apply Local.all
  apply Local.imp ((Local.maps (Var.top _) (.const _) (.const _)).both
    (Local.agree v.wk.wk (Var.top id).wk (Var.top _)))
  exact (Local.at_ (.const _) u.wk.wk (Var.top _)).iff
    (Local.at_ (.const _) u.wk.wk (Var.top id).wk)

theorem below_def (u : Var Γ (fun e => A.bar (p e))) (v : Var Γ (fun e => A.bar (l e))) :
    Local r Γ (fun e => (h.model nat).Below (p e) (l e)) := by
  unfold Interpretation.Below
  apply Local.forallM A
  exact (Local.lt A (Var.top A.bar) v.wk).neg.imp
    (h.independent_def nat u.wk (Var.top A.bar))

theorem subst_def (u : Var Γ (fun e => A.bar (p e))) (v : Var Γ (fun e => A.bar (i e)))
    (s : Var Γ (fun e => A.bar (j e))) (t : Var Γ (fun e => A.bar (q e))) :
    Local r Γ (fun e => (h.model nat).Subst (p e) (i e) (j e) (q e)) := by
  simp only [h.subst_iff]
  apply Local.all
  apply Local.imp (Local.maps (Var.top _) (.const _) (.const _))
  apply Local.all
  apply Local.imp (Local.at_ (Var.top id).wk s.wk.wk (Var.top _))
  apply Local.all
  apply Local.imp (reset_def w D (Var.top id).wk.wk v.wk.wk.wk (Var.top id).wk (Var.top _))
  exact (Local.at_ (.const _) t.wk.wk.wk (Var.top id).wk.wk).iff
    (Local.at_ (.const _) u.wk.wk.wk (Var.top _))

theorem names_def (u : Var Γ (fun e => A.bar (m e))) (v : Var Γ (fun e => A.bar (i e)))
    (t : Var Γ (fun e => A.bar (p e))) :
    Local r Γ (fun e => (h.model nat).Names (m e) (i e) (p e)) := by
  simp only [h.names_iff]
  apply Local.both (Local.lt A v (a₂:=fun _ => num 2) (.const _))
  apply Local.all
  apply Local.imp (Local.maps (Var.top _) (.const _) (.const _))
  exact (Local.at_ (Var.top _) v.wk u.wk).imp (Local.at_ (.const _) t.wk (Var.top _))

end Solution

end Numeric

end
end YarnI3
