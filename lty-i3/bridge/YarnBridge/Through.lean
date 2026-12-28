import YarnBridge.Collect
import YarnHu.YarnChoice.Enumerated
import YarnHu.LTF.CHOICE.LiftForce

/-! External enumerations give generics through each condition. A generic quotient still has an external enumeration. -/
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

open YarnI3.DescentModel (countable)
open YarnChoice.Enumerated

theorem count_image (e : countable X) (f : X → Y) (h : ∀ y, ∃ x, f x = y) : countable Y := by
  obtain ⟨a,d⟩ := e
  refine ⟨fun i => f (a i),fun y => ?_⟩
  obtain ⟨x,rfl⟩ := h y
  obtain ⟨i,g⟩ := d x
  exact ⟨i,congrArg f g⟩

open Classical in
theorem count_sub (e : countable X) {P : X → Prop} (x : Subtype P) : countable (Subtype P) := by
  apply count_image e (fun z => if h : P z then ⟨z,h⟩ else x)
  exact fun y => ⟨y.val,by rw [dite_eq_left y.property]⟩

theorem count_extension (e : countable X) {P : Poset r} {H : P.Cond → Prop} (D : P.Context H) :
    countable D.Universe := count_image e D.eval D.rep

theorem count_rich (e : countable X) : Lift.Rich r := by
  obtain ⟨a,d⟩ := e
  intro P p
  let D := fun i (q : P.Cond) => r q.val (a i)
  have g := generic P.order D p
  refine ⟨filter P.order D p,⟨g.toFilter,?_⟩,start _ _ _⟩
  intro b q m t
  obtain ⟨i,rfl⟩ := d b
  exact g.meetBelow i q m t

theorem count_through (e : countable X) (B : Base r) (P : Poset r) (p : P.Cond) :
    ∃ (H : P.Cond → Prop) (D : P.Context H), H p ∧ Lift.Rich D.mem := by
  obtain ⟨H,g,t⟩ := count_rich e P p
  have D : P.Context H := ⟨B.rows,B.sep,g⟩
  exact ⟨H,D,t,count_rich (count_extension e D)⟩

theorem ground_count (e : countable X) : countable C.Ground :=
  count_sub e (C.height (LTF.A.Model.num 0))

theorem ground_rich (e : countable X) : Lift.Rich C.mem := count_rich (ground_count C e)

end
end YarnBridge
