import YarnBridge.PosetTerms

/-! Express the semantic alignment condition in the ambient model. Projection is the unique literal trim, and the image is the zeroth action. -/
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
open Lift

def CompatibleAt (I : Iteration C) (i : A.NatIn) (x : C.Ground) :=
  ∀ t, C.mem t (I.Q (S i)).base → At C.mem (I.Q (S i)).graph t x →
    ∀ y, C.mem y (I.Q i).base →
      (∃ z, Stock.Trim C.mem (C.height i) t z ∧ At C.mem (I.Q i).graph z y) →
      ∀ u, C.mem u (I.Q (S i)).base → At C.mem (I.Q (S i)).graph u t →
        ∃ v, C.mem v (I.Q (S i)).base ∧ At C.mem (I.Q (S i)).graph v u ∧
          At C.mem (I.Q (S i)).graph v (C.act (num 0) y)

theorem alignment {i : A.NatIn} (p : (I.Q (S i)).Cond) :
    CompatibleAt I i p.val ↔ I.Good i p := by
  constructor
  · intro h t y m l u k
    obtain ⟨v,b,e,g⟩ := h _ t.property m _ y.property
      ⟨_,I.trim (lt_succ_self i) t,l⟩ _ u.property k
    exact ⟨⟨v,b⟩,e,g⟩
  rintro h t mt l y my ⟨z,q,a⟩ u mu k
  let t' : (I.Q (S i)).Cond := ⟨t,mt⟩
  have e : z = ((I.next i).down t').val :=
    q.unique (groundBase C).toSets (I.trim (lt_succ_self i) t')
  subst z
  obtain ⟨v,b,w⟩ := h t' ⟨y,my⟩ l a ⟨u,mu⟩ k
  exact ⟨_,v.property,b,w⟩

theorem cut (u : Inside A.rel Γ x) (v : Inside A.rel Γ y) (t : Inside A.rel Γ z) :
    Local A.rel Γ (fun e => Stock.Trim C.mem (x e) (y e) (z e)) :=
  (((Inputs.const t).push v).push u).coded (omega C) (OrderCode.trimCode (i:=0) (j:=1) (k:=2))

theorem compatible (I : Iteration C) (d : Inside A.rel Γ i) (a : Inside A.rel Γ x) :
    Local A.rel Γ (fun e => CompatibleAt I (i e) (x e)) := by
  have b := base I (succ d)
  have g := graph I (succ d)
  unfold CompatibleAt
  apply allInside (omega C)
  apply Local.imp (Inside.bind.mem b.wk)
  apply Local.imp (at_ g.wk Inside.bind a.wk)
  apply allInside (omega C)
  apply Local.imp (Inside.bind.mem (base I d).wk.wk)
  apply Local.imp
  · apply exInside (omega C)
    exact (cut (height C d).wk.wk.wk Inside.bind.wk.wk Inside.bind).both
      (at_ (graph I d).wk.wk.wk Inside.bind Inside.bind.wk)
  apply allInside (omega C)
  apply Local.imp (Inside.bind.mem b.wk.wk.wk)
  apply Local.imp (at_ g.wk.wk.wk Inside.bind Inside.bind.wk.wk)
  apply exInside (omega C)
  exact (Inside.bind.mem b.wk.wk.wk.wk).both
    ((at_ g.wk.wk.wk.wk Inside.bind Inside.bind.wk).both
      (at_ g.wk.wk.wk.wk Inside.bind (action Inside.bind.wk.wk)))

end Define

end
end YarnBridge
