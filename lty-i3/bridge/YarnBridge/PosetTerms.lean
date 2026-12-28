import YarnBridge.GroundTerms

/-! Definable selection of the actual poset at a critical point, independent of which iteration history produced it. -/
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
variable (I)

theorem selected (h : Inside A.rel Γ i)
    (a : Inside A.rel Γ b) (t : Inside A.rel Γ g) :
    Local A.rel Γ (fun e => (I.Q (i e)).base = b e ∧ (I.Q (i e)).graph = g e) := by
  let R := fun e γ => I.rule.Select C.mem (C.height (i e)) γ (b e) (g e)
  have d : Local A.rel Γ (fun e => ∃ γ, R e γ) := by
    apply exInside (omega C)
    exact ((((Inputs.const t.wk).push a.wk).push Inside.bind).push (height C h).wk).coded
      (omega C) (I.rule.selectCode (a:=0) (c:=1) (j:=2) (k:=3))
  apply d.change
  intro e
  obtain ⟨γ,c⟩ := I.selected (i e)
  constructor
  · rintro ⟨_,u⟩
    exact (c.unique (groundBase C) u).2
  rintro ⟨v,w⟩
  exact ⟨γ,by unfold R; rw [← v,← w]; exact c⟩

theorem base (h : Inside A.rel Γ i) :
    Inside A.rel Γ (fun e => (I.Q (i e)).base) := by
  apply inside_of (omega C)
  intro E Δ f p u t
  let R := fun e g => (I.Q (i (f e))).base = u e ∧ (I.Q (i (f e))).graph = g
  have w : Local A.rel Δ (fun e => ∃ g, R e g) := by
    apply exInside (omega C)
    exact selected I (h.subst p).wk t.wk Inside.bind
  exact w.change (fun _ => ⟨fun ⟨_,v,_⟩ => v,fun v => ⟨_,v,rfl⟩⟩)

theorem graph (h : Inside A.rel Γ i) :
    Inside A.rel Γ (fun e => (I.Q (i e)).graph) := by
  apply inside_of (omega C)
  intro E Δ f p u t
  exact (selected I (h.subst p) (base I (h.subst p)) t).change
    (fun _ => and_iff_right rfl)

variable {I}

theorem cleanPairs (h : Inside A.rel Γ b) (t : Inside A.rel Γ x) :
    Local A.rel Γ (fun e => CleanPairs C (b e) (x e)) := by
  unfold CleanPairs
  apply allInside (omega C)
  apply allInside (omega C)
  apply Local.imp (at_ t.wk.wk Inside.bind.wk Inside.bind)
  apply exInside (omega C)
  exact ((((Inputs.const Inside.bind.wk.wk).push (action (C:=C) Inside.bind)).push
      (clean h.wk.wk.wk Inside.bind)).push Inside.bind.wk).coded
    (omega C) (Coding.pairName (i:=0) (j:=1) (k:=2) (l:=3))

end Define

end
end YarnBridge
