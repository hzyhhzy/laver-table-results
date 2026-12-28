import YarnI3.StageRegular
import YarnI3.TraceDown
import YarnHu.LTF.CHOICE.Vaught

/-! Compile a pure predicate of two variables using slots zero and one. The ambient parameters may be arbitrary. -/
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

open ImageFormula

theorem binary_image (a : X) {P : X → X → Prop}
    (d : TypedPure r id (fun z : X × X => P z.2 z.1)) :
    ∃ (b : Nat → X) (p : Fm), ∀ x y, Holds r (setAt (setAt b 0 x) 1 y) p ↔ P x y := by
  let L := fun (y : X) (b : Nat → X) => b 0 = y
  have slots : Slots (id : X → X) 1 L := by
    intro v h
    cases SlotVar.simple h with
    | param x => exact .inl ⟨x,fun _ => rfl⟩
    | root => exact .inr ⟨0,by decide,fun _ _ e => e⟩
  have stable : Stable 1 L := by
    intro y b h i hi z
    unfold L
    rw [setAt,ite_eq_right (by omega : 0 ≠ i)]
    exact h
  obtain ⟨k,l,b,p,t⟩ := express a d slots.bind stable.bind 2 (Nat.le_refl _)
  refine ⟨b,p,fun x y => t (y,x) _ (by simp [ImageFormula.Bind,L,setAt]) ?_⟩
  intro i hi _
  simp [setAt,show i ≠ 0 by omega,show i ≠ 1 by omega]

theorem sep_of_pure (P : PureZF r) : CutsFor r := by
  intro D d b
  obtain ⟨a,p,h⟩ := ImageFormula.image b d
  exact cut P b (i:=N 0) (s:=a) (φ:=fun _ => N p.code) (fun x => ⟨p,rfl,h x⟩)

theorem isElem (J : SemanticMap r s) : Elementary r s J.fn := fun a p => J.preserves p a

theorem fromElem {f : X → Y} (E : Elementary r s f) : ∀ p a,
    Holds r a p ↔ Holds s (fun i => f (a i)) p := fun p a => E a p

end
end YarnBridge
