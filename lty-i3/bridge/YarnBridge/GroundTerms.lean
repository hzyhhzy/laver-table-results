import YarnBridge.LocalCode

/-! The natural successor and the critical sequence have definable graphs in the ambient model, as do check names, the original action and normalization of a name. -/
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

open scoped F1PA.Sets.World
attribute [local instance] World.pa
variable {A : World X} (C : Witness A)

open LTF.A.Model (num S le lt le_refl zero_le lt_succ_self)

namespace Define
open LTF.CHOICE.Syntax
variable {C} {D E : Type} {Γ : F1PA.Sets.Scope D X} {Δ : F1PA.Sets.Scope E X}
  {i j : D → A.NatIn} {x y z b g q : D → C.Ground} {I : Iteration C}
variable (C)

theorem succ (h : Inside A.rel Γ i) : Inside A.rel Γ (fun e => S (i e)) := by
  refine ⟨⟨?_⟩⟩
  intro E Δ f p a m
  apply ((h.val.subst p).succ (Term.atom m)).change
  exact fun e => ⟨fun v => (A.presentation.next _).unique A.U v,
    fun v => v ▸ A.presentation.next (i (f e))⟩

theorem height (h : Inside A.rel Γ i) : Inside A.rel Γ (fun e => C.height (i e)) := by
  refine ⟨⟨?_⟩⟩
  intro E Δ f p a m
  apply (Term.atGraph (Term.param C.k) (h.val.subst p) (Term.atom m)).change
  exact fun e => ⟨fun v => C.data.orbit.1.1.unique (C.point _) v,
    fun v => v ▸ C.point (i (f e))⟩

variable {C}

theorem action (h : Inside A.rel Γ x) :
    Inside A.rel Γ (fun e => C.act (num 0) (x e)) := by
  apply inside_of (omega C)
  intro E Δ f p y m
  apply (Term.atGraph (Term.param (C.power (num 0))) (h.val.subst p) m.val).change
  exact fun _ => C.act_eq.symm

theorem check {P : D → Poset C.mem} (a : Inside A.rel Γ (fun e => (P e).base))
    (h : Inside A.rel Γ x) :
    Inside A.rel Γ (fun e => (P e).checkName (groundBase C) (x e)) := by
  apply inside_of (omega C)
  intro E Δ f p y m
  have u : Inputs A.rel Δ (fun e => three (P (f e)).base (x (f e)) (y e)) :=
    ((Inputs.const m).push (h.subst p)).push (a.subst p)
  apply (u.coded (omega C) (Coded.check (i:=0) (j:=1) (k:=2))).change
  exact fun e => checkIff _ _ _ _

theorem clean (a : Inside A.rel Γ b) (h : Inside A.rel Γ x) :
    Inside A.rel Γ (fun e => Collapse.Trim.clean (groundBase C) (b e) (x e)) := by
  apply inside_of (omega C)
  intro E Δ f p y m
  have u : Inputs A.rel Δ (fun e => three (b (f e)) (x (f e)) (y e)) :=
    ((Inputs.const m).push (h.subst p)).push (a.subst p)
  apply (u.coded (omega C) (Coding.clean (i:=0) (j:=1) (k:=2))).change
  exact fun e => ⟨(Collapse.Trim.spec (groundBase C) _ _).unique (groundBase C),
    fun v => v ▸ Collapse.Trim.spec (groundBase C) (b (f e)) (x (f e))⟩

theorem at_ (a : Inside A.rel Γ b) (h : Inside A.rel Γ x) (m : Inside A.rel Γ y) :
    Local A.rel Γ (fun e => At C.mem (b e) (x e) (y e)) :=
  (((Inputs.const m).push h).push a).coded (omega C) (Coding.atGraph (i:=0) (j:=1) (k:=2))

end Define

end
end YarnBridge
