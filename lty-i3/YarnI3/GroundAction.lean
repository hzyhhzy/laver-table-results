import YarnI3.CofinalUnion

/-! Elementary self-maps on the cofinal union and their set-sized restrictions. The index is always an internal natural. -/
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

open LTF.A.Model (zero_le)

abbrev Ground := InSet A.rel C.v
abbrev mem := Rel A.rel C.v

def height (i : A.NatIn) : C.Ground := ⟨C.κ i,(C.elem i).1.1.dom (C.shift i)⟩
def stage (i : A.NatIn) : C.Ground := ⟨C.V i,C.chain.inside i⟩

theorem ground_stage (i : A.NatIn) : Level C.mem (C.height i) (C.stage i) :=
  (C.outer.level _ _).mpr (C.level i)

def act (i : A.NatIn) (x : C.Ground) : C.Ground :=
  ⟨_,(C.elem i).1.2 _ _ ((C.elem i).1.1.get x.property).choose_spec⟩

theorem value (i : A.NatIn) (x : C.Ground) :
    At A.rel (C.power i) x.val (C.act i x).val :=
  ((C.elem i).1.1.get x.property).choose_spec

def move (i : A.NatIn) : SemanticMap C.mem C.mem where
  fn := C.act i
  preserves p a := A.presentation.carry_external (C.elem i) a _ (fun n => C.value i (a n)) p

theorem act_eq {i : A.NatIn} {x y : C.Ground} :
    C.act i x = y ↔ At A.rel (C.power i) x.val y.val :=
  ⟨fun e => e ▸ C.value i x,fun h => Subtype.ext ((C.elem i).1.1.unique (C.value i x) h)⟩

theorem act_fixed {i : A.NatIn} {x : C.Ground} (h : C.mem x (C.stage i)) : C.act i x = x :=
  C.act_eq.mpr (C.fixed i x.val h)

theorem act_height {i j : A.NatIn} (h : le i j) : C.act i (C.height j) = C.height (S j) :=
  C.act_eq.mpr (C.data.shift A.presentation h (C.term _) (C.point _) (C.point _))

theorem act_stage {i j : A.NatIn} (h : le i j) : C.act i (C.stage j) = C.stage (S j) := by
  have q := ((C.move i).level (C.height j) (C.stage j)).mp (C.ground_stage j)
  change Level C.mem (C.act i _) (C.act i _) at q
  rw [C.act_height h] at q
  exact Subtype.ext (((C.outer.level _ _).mp q).unique A.U (C.lim (S j)).1.1 (C.level _))

theorem act_start : C.power (num 0) = C.j :=
  C.data.powers.1.unique (C.term _) (C.data.power_zero A.presentation)

theorem graph_ground (i : A.NatIn) (d : C.Ground) :
    ∃ f, Maps C.mem f d (C.act i d) ∧
      ∀ x y, At C.mem f x y ↔ C.mem x d ∧ C.act i x = y := by
  obtain ⟨f,k⟩ := (C.elem i).1.1.truncate A.U (C.outer.trans _ d.property)
  have m : Maps A.rel f d.val (C.act i d).val := by
    refine ⟨k.1,fun _ _ t => ?_⟩
    exact (C.elem i).preserves A.U (k.2 _ _ t) (C.value i d) (k.1.dom t)
  let g : C.Ground := ⟨f,C.outer.maps_mem d.property (C.act i d).property m⟩
  refine ⟨g,(C.outer.maps _ _ _).mpr m,fun x y => ?_⟩
  rw [C.outer.graph,C.act_eq]
  exact ⟨fun h => ⟨k.1.dom h,k.2 _ _ h⟩,fun h => (k.at_iff (C.elem i).1.1 h.1).mpr h.2⟩

end Witness

end FiniteLift

end
end YarnI3
