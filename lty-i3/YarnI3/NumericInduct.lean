import YarnI3.NumericTags

/-! Induction on proof rows uses the ambient ZF model's separation scheme with the whole truth set as parameter. -/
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


theorem row_def (v : Var Γ (fun e => A.bar (p e))) :
    Local r Γ (fun e => (h.model nat).CheckRow .seg (p e)) := by
  unfold Interpretation.CheckRow
  apply Local.either
  · apply Local.existsM A; apply Local.existsM A
    apply Local.both (node A 0 v.wk.wk (Var.top A.bar).wk (Var.top A.bar))
    exact (formation A (Var.top A.bar).wk (Var.top A.bar)).both
      (h.below_def nat (Var.top A.bar).wk (Var.top A.bar))
  apply Local.either
  · apply Local.existsM A; apply Local.existsM A
    exact (node A 1 v.wk.wk (Var.top A.bar).wk (Var.top A.bar)).both
      (h.independent_def nat (Var.top A.bar).wk (Var.top A.bar))
  apply Local.either
  · apply Local.existsM A; apply Local.existsM A; apply Local.existsM A; apply Local.existsM A
    apply Local.both (tag4 A 2 v.wk.wk.wk.wk (Var.top A.bar).wk.wk.wk (Var.top A.bar).wk.wk
      (Var.top A.bar).wk (Var.top A.bar))
    exact h.subst_def nat (Var.top A.bar).wk.wk.wk (Var.top A.bar).wk.wk
      (Var.top A.bar).wk (Var.top A.bar)
  apply Local.either
  · apply Local.existsM A; apply Local.existsM A; apply Local.existsM A
    apply Local.both (tag3 A 3 v.wk.wk.wk (Var.top A.bar).wk.wk (Var.top A.bar).wk (Var.top A.bar))
    exact (h.valid_def nat (Var.top A.bar).wk.wk).imp (h.valid_def nat (Var.top A.bar))
  apply Local.either
  · apply Local.existsM A; apply Local.existsM A; apply Local.existsM A
    apply Local.both (tag3 A 4 v.wk.wk.wk (Var.top A.bar).wk.wk (Var.top A.bar).wk (Var.top A.bar))
    exact h.names_def nat (Var.top A.bar).wk.wk (Var.top A.bar).wk (Var.top A.bar)
  apply Local.existsM A
  exact (unary A 5 v.wk (Var.top A.bar)).both (h.valid_def nat (Var.top A.bar))

theorem induction : Universal.TapeInduction (h.model nat) := by
  intro B l c P s i
  apply A.strong (P:=P) _ s i
  unfold P
  apply Local.imp (Local.lt A (Var.root A.bar) (a₂:=fun _ => l) (.const _))
  apply Local.forallM A
  exact (tape_entry A B c (Var.root A.bar).wk (Var.top A.bar)).imp (h.row_def nat (Var.top A.bar))

end Solution

end Numeric

end
end YarnI3
