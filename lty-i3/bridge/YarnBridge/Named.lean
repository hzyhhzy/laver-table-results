import YarnBridge.Descending

/-! A small calculus for definable terms. Renaming lets a term's graph be used under extra quantifiers without any choice of syntax depending on the valuation. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open LTF.HUGE.Standard.Template
namespace Define
variable {I J K : Type} {Γ : F1PA.Sets.Scope I X} {Δ : F1PA.Sets.Scope J X}
  {x y z w : I → X} {D : X}

def Subst (Γ : F1PA.Sets.Scope I X) (Δ : F1PA.Sets.Scope J X) (f : J → I) :=
  ∀ ⦃x⦄, Var Γ x → Var Δ (fun j => x (f j))

structure Term (r : X → X → Prop) (Γ : F1PA.Sets.Scope I X) (x : I → X) : Prop where
  graph : ∀ {J : Type} {Δ : F1PA.Sets.Scope J X} (f : J → I), Subst Γ Δ f →
    ∀ {y}, Var Δ y → Local r Δ (fun j => x (f j) = y j)

namespace Term
theorem atom (h : Var Γ x) : Term r Γ x :=
  ⟨fun {_ _} _ p {_} v => Local.eq (p h) v⟩
theorem param (a : X) : Term r Γ (fun _ => a) := atom (.const a)
theorem bind (b : J → X) : Term r (More Γ b) (fun t => b t.2) := atom (.top b)

theorem subst (h : Term r Γ x) {f : J → I} (p : Subst Γ Δ f) :
    Term r Δ (fun j => x (f j)) :=
  ⟨fun {_ _} g u {_} v => h.graph (fun z => f (g z)) (fun _ w => u (p w)) v⟩

theorem wk (h : Term r Γ x) {b : J → X} : Term r (More Γ b) (fun e => x e.1) :=
  h.subst (fun _ m => m.wk)

theorem elim (h : Term r Γ x) {P : I → X → Prop}
    (b : Local r (More Γ id) (fun e => P e.1 e.2)) :
    Local r Γ (fun i => P i (x i)) := by
  have w : Local r (More Γ id) (fun e => x e.1 = e.2) :=
    h.graph Prod.fst (fun _ v => v.wk) (Var.top id)
  apply (Local.ex (R:=fun i a => x i = a ∧ P i a) (w.both b)).change
  exact fun i => ⟨fun ⟨_,e,t⟩ => e.symm ▸ t,fun t => ⟨_,rfl,t⟩⟩

theorem eq (a : Term r Γ x) (b : Term r Γ y) : Local r Γ (fun e => x e = y e) := by
  apply b.elim (P:=fun e v => x e = v)
  exact a.graph Prod.fst (fun _ h => h.wk) (Var.top id)

theorem mem (a : Term r Γ x) (b : Term r Γ y) : Local r Γ (fun e => r (x e) (y e)) := by
  apply a.elim (P:=fun e v => r v (y e))
  apply b.wk.elim (P:=fun e v => r e.2 v)
  exact Local.mem (Var.top id).wk (Var.top id)

theorem atGraph (a : Term r Γ x) (b : Term r Γ y) (c : Term r Γ z) :
    Local r Γ (fun e => At r (x e) (y e) (z e)) := by
  apply a.elim (P:=fun e v => At r v (y e) (z e))
  apply b.wk.elim (P:=fun e v => At r e.2 v (z e.1))
  apply c.wk.wk.elim (P:=fun e v => At r e.1.2 e.2 v)
  exact Local.at_ (Var.top id).wk.wk (Var.top id).wk (Var.top id)

theorem succ (a : Term r Γ x) (b : Term r Γ y) : Local r Γ (fun e => Succ r (x e) (y e)) := by
  apply a.elim (P:=fun e v => Succ r v (y e))
  apply b.wk.elim (P:=fun e v => Succ r e.2 v)
  exact Local.succ (Var.top id).wk (Var.top id)

end Term

end Define

end
end YarnBridge
