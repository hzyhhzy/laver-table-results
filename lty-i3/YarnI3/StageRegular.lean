import YarnI3.GroundAction

/-! Regularity relative to the entire lower rank. The bounding ordinal is obtained from a rank containing the whole graph. -/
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

namespace FiniteLift
open scoped F1PA.Sets.World
open LTF.A.Model (num S le lt add lt_succ_self le_refl)
open ArrayRows.Model
variable {A : World X}
attribute [local instance] World.pa

namespace Witness
variable (C : Witness A)

theorem ordinal_low (i : A.NatIn) : Sub A.rel (C.κ i) (C.V i) :=
  (C.level i).contains A.U (C.lim i).1.1

theorem regular (i : A.NatIn) {a f : X} (m : A.rel a (C.V i)) (g : Maps A.rel f a (C.κ i)) :
    ∃ b, A.rel b (C.κ i) ∧ ∀ x y, At A.rel f x y → A.rel y b := by
  have t := C.closed i m (g.weaken (C.ordinal_low i))
  obtain ⟨b,L,h,k,u⟩ := (C.level i).down A.U (C.lim i) t
  have o := (C.lim i).1.lower h
  refine ⟨b,h,fun x y q => ?_⟩
  exact k.ord_height A.U o ((C.lim i).1.lower (g.2 x y q))
    (q.inside (k.transitive o.1) u).2

theorem ground_limit (i : A.NatIn) : Limit C.mem (C.height i) := by
  refine ⟨(C.outer.ordinal _).mpr (C.lim i).1,?_,?_⟩
  · exact fun e => (C.lim i).2.1 fun x h =>
      e ⟨x,C.outer.trans _ (C.height i).property _ h⟩ h
  intro x h
  obtain ⟨y,u,t⟩ := (C.lim i).2.2 _ h
  exact ⟨⟨y,C.outer.trans _ (C.height i).property _ u⟩,u,t⟩

theorem ground_regular (i : A.NatIn) {a f : C.Ground}
    (m : C.mem a (C.stage i)) (g : Maps C.mem f a (C.height i)) :
    ∃ b, C.mem b (C.height i) ∧ ∀ x y, At C.mem f x y → C.mem y b := by
  obtain ⟨b,h,w⟩ := C.regular i m ((C.outer.maps _ _ _).mp g)
  exact ⟨⟨b,C.outer.trans _ (C.height i).property _ h⟩,h,
    fun _ _ u => w _ _ ((C.outer.graph _ _ _).mp u)⟩

theorem higher (i : A.NatIn) : C.mem (C.height i) (C.stage (S i)) :=
  C.ordinal_low (S i) _ (C.up i)

theorem ground_back {i : A.NatIn} (x : C.Ground) :
    C.mem x (C.stage i) ↔ ∃ y, (C.groundMap i).fn y = x :=
  ⟨fun h => ⟨⟨x.val,h⟩,rfl⟩,fun ⟨y,t⟩ => t ▸ y.property⟩

theorem ground_member {i : A.NatIn} (x : InSet A.rel (C.V i)) (y : C.Ground) :
    C.mem y ((C.groundMap i).fn x) ↔
      ∃ z, Rel A.rel (C.V i) z x ∧ (C.groundMap i).fn z = y := by
  constructor
  · exact fun h => ⟨⟨y.val,(C.frame i).trans _ x.property _ h⟩,h,rfl⟩
  rintro ⟨z,h,rfl⟩
  exact h

end Witness

end FiniteLift

end
end YarnI3
