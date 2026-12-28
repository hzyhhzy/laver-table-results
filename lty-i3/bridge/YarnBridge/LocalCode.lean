import YarnBridge.LocalGround

/-! Use every uniformly coded predicate as an ambient set formula, with named terms in its argument slots. -/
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

open LTF.CHOICE.Syntax

theorem inside_of (v : InSet r D) {x : I → InSet r D}
    (h : ∀ {J : Type} {Δ : F1PA.Sets.Scope J X} (f : J → I), Subst Γ Δ f →
      ∀ {y : J → InSet r D}, Inside r Δ y → Local r Δ (fun j => x (f j) = y j)) :
    Inside r Γ x := by
  refine ⟨⟨?_⟩⟩
  intro J Δ f p y t
  let R := fun i (z : InSet r D) => x (f i) = z ∧ z.val = y i
  have k : Local r Δ (fun i => ∃ z, R i z) := by
    apply exInside v
    unfold R
    exact (h (fun i => f i.1) (fun _ w => (p w).wk) Inside.bind).both
      (Inside.bind.val.eq (Term.atom t.wk))
  apply k.change
  exact fun i => ⟨fun ⟨_,e,m⟩ => (congrArg Subtype.val e).trans m,fun m => ⟨_,rfl,m⟩⟩

structure Inputs (r : X → X → Prop) (Γ : F1PA.Sets.Scope I X) {D : X}
    (a : I → Nat → InSet r D) : Prop where
  get : ∀ n, Inside r Γ (fun i => a i n)

namespace Inputs
variable {a : I → Nat → InSet r D} {x y : I → InSet r D}

theorem push (h : Inputs r Γ a) (t : Inside r Γ x) :
    Inputs r Γ (fun i => Syntax.push (a i) (x i)) := by
  constructor
  rintro (_|n)
  · exact t
  exact h.get n

theorem const (h : Inside r Γ x) : Inputs r Γ (fun i _ => x i) := ⟨fun _ => h⟩

theorem wk (h : Inputs r Γ a) {b : J → X} : Inputs r (More Γ b) (fun e => a e.1) :=
  ⟨fun n => (h.get n).wk⟩

theorem expr (v : InSet r D) (h : Inputs r Γ a) (q : Expr) :
    Local r Γ (fun e => Syntax.sat (Rel r D) (a e) q) := by
  induction q generalizing I with
  | eq i j => exact (h.get i).eq (h.get j)
  | mem i j => exact (h.get i).mem (h.get j)
  | neg q ih => exact (ih h).neg
  | both q t ih jh => exact (ih h).both (jh h)
  | ex q ih =>
    change Local r Γ (fun e => ∃ y, Syntax.sat (Rel r D) (Syntax.push (a e) y) q)
    apply exInside v
    exact ih (h.wk.push Inside.bind)

theorem coded (v : InSet r D) {P : Syntax.Predicate} (d : Coded P) (h : Inputs r Γ a) :
    Local r Γ (fun e => P (Rel r D) (a e)) := by
  obtain ⟨q,m⟩ := d
  exact (expr v h q).change (fun _ => (m _ _).symm)

end Inputs

end Define

end
end YarnBridge
