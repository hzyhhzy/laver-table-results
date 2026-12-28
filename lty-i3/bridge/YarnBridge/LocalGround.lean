import YarnBridge.Named

/-! Relativize a formula with parameters to a nonempty internal set. The bound set is a single constant in the ambient language. -/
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

open LaverReflection (inc allZ memZ joinZ impS)
variable {R : I → InSet r D → Prop}

theorem allInside (v : InSet r D)
    (h : Local r (More Γ (@Subtype.val X (fun x => r x D))) (fun e => R e.1 e.2)) :
    Local r Γ (fun i => ∀ x, R i x) := by
  obtain ⟨L,a⟩ := h
  refine ⟨D::L,?_⟩
  intro i s u p
  have o : Provides i s L := fun t k => p t (List.mem_cons_of_mem _ k)
  obtain ⟨d,b⟩ := p D (by simp)
  obtain ⟨z,w⟩ := a _ _ (u.raise _) (o.raise _)
  refine ⟨allZ (fun x => joinZ impS (memZ x d) z),?_⟩
  intro e
  obtain ⟨q,c,_⟩ := w (e,v)
  let P := fun y => Holds r (put (s e) i y) q
  have t : View r i (s e) (allZ fun x => joinZ impS (memZ x d) z)
      (∀ y, r y D → P y) := by
    apply View.all
    intro y
    exact (View.mem Slot.top (b e).wk).imp ⟨q,c,Iff.rfl⟩
  apply t.changeProp
  constructor
  · exact fun a y => ((w (e,y)).atForm c).mp (a _ y.property)
  exact fun a y m => ((w (e,⟨y,m⟩)).atForm c).mpr (a _)

theorem exInside (v : InSet r D)
    (h : Local r (More Γ (@Subtype.val X (fun x => r x D))) (fun e => R e.1 e.2)) :
    Local r Γ (fun i => ∃ x, R i x) :=
  (allInside (R:=fun i x => ¬ R i x) v h.neg).neg.change
    (fun _ => ⟨fun h => Classical.byContradiction fun n => h (fun x v => n ⟨x,v⟩),
      fun ⟨x,m⟩ h => h x m⟩)

structure Inside (r : X → X → Prop) (Γ : F1PA.Sets.Scope I X) {D : X} (x : I → InSet r D) : Prop where
  val : Term r Γ (fun i => (x i).val)

namespace Inside
variable {x y z : I → InSet r D}

theorem param (a : InSet r D) : Inside r Γ (fun _ => a) := ⟨Term.param _⟩
theorem bind : Inside r (More Γ (@Subtype.val X (fun x => r x D))) (fun t => t.2) :=
  ⟨Term.bind _⟩

theorem subst (h : Inside r Γ x) {f : J → I} (p : Subst Γ Δ f) :
    Inside r Δ (fun j => x (f j)) := ⟨h.val.subst p⟩
theorem wk (h : Inside r Γ x) {b : J → X} : Inside r (More Γ b) (fun e => x e.1) :=
  ⟨h.val.wk⟩
theorem eq (a : Inside r Γ x) (b : Inside r Γ y) : Local r Γ (fun e => x e = y e) :=
  (a.val.eq b.val).change fun _ => ⟨Subtype.ext,congrArg Subtype.val⟩
theorem mem (a : Inside r Γ x) (b : Inside r Γ y) :
    Local r Γ (fun e => Rel r D (x e) (y e)) := a.val.mem b.val
end Inside

end Define

end
end YarnBridge
