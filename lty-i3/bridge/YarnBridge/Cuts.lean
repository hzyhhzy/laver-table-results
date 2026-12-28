import YarnBridge.CriticalOrder
import YarnHu.YarnChoice.Commuting

/-! A projection between any two critical orders, and every consecutive triple in a common bounded frame with its full master data. -/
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

open LTF.CHOICE.Syntax Lift
open YarnI3.DescentModel (countable)

namespace Iteration
variable {C} (I : Iteration C)

open LTF.A.Model (le_of_lt lt_trans)
open YarnChoice

theorem cuts {i j : A.NatIn} (h : lt i j) :
    ∃ π : Projection (I.Q i).order (I.Q j).order, Prefix (C.height i) π ∧ Literal π := by
  let L := I.part (S j)
  have f := lt_trans h (lt_succ_self _)
  rw [I.same f,I.same (lt_succ_self j)]
  let a := I.site f
  let b := I.site (lt_succ_self j)
  have m : C.mem a.val b.val := rising h
  exact ⟨L.U.F.between L.U.limits m,L.U.F.trimBetween L.U.limits m,
    literal_prefix L.U.F L.U.limits m⟩

def cut {i j : A.NatIn} (h : lt i j) := (I.cuts h).choose

theorem trim {i j : A.NatIn} (h : lt i j) :
    Prefix (C.height i) (I.cut h) := (I.cuts h).choose_spec.1

theorem literal {i j : A.NatIn} (h : lt i j) :
    Literal (I.cut h) := (I.cuts h).choose_spec.2

theorem triple {i j k : A.NatIn} (h : lt i j) (g : lt j k) :
    ∃ π σ, Triple (groundBase C) (I.Q i) (I.Q j) (I.Q k) π σ
      (C.height i) (C.height j) (C.height k) := by
  let L := I.part (S k)
  have f := lt_trans (lt_trans h g) (lt_succ_self _)
  have b := lt_trans g (lt_succ_self _)
  have c := lt_succ_self k
  rw [I.same f,I.same b,I.same c]
  exact ⟨_,_,Triple.segment (a:=I.site f) (b:=I.site b) (c:=I.site c)
    L.U.F L.U.limits L.valid.masterData (rising h) (rising g)
    (I.direct (le_of_lt b)) (I.direct (le_of_lt c))⟩

theorem carrier {i j : A.NatIn} (h : le i j) :
    C.act i (I.Q j).base = (I.Q (S j)).base ∧
      C.act i (I.Q j).graph = (I.Q (S j)).graph := by
  obtain ⟨_,u⟩ := I.selected j
  obtain ⟨_,v⟩ := I.selected (S j)
  have m := u.move ((action C i).asTV (C.height i))
  rw [C.act_height h] at m
  exact (m.unique (groundBase C) v).2

abbrev liftAct {i j : A.NatIn} (h : le i j) :
    LTF.CHOICE.Lift.Iteration.Action C.mem id (C.act i) (C.act i) (I.Q j) (I.Q (S j)) (C.height j) (C.height (S j)) :=
  ⟨⟨fun _ _ m => m,fun _ _ => Iff.rfl,fun _ z _ => ⟨z,rfl⟩⟩,
    (action C i).asTV (C.height i),fun _ => rfl,⟨_,rfl,C.act_height h⟩,
    ⟨_,rfl,(I.carrier h).1⟩,⟨_,rfl,(I.carrier h).2⟩⟩

abbrev image (i : A.NatIn) := (I.liftAct (zero_le i)).image

theorem restricts {i j : A.NatIn} (h : le i j) :
    ∃ g, ∀ (p : (I.Q j).Cond) y,
      LTF.G.Reads C.mem g p.val y ↔ ((I.liftAct h).image p).val = y := by
  obtain ⟨g,_,k⟩ := C.graph_ground i (I.Q j).base
  exact ⟨g,fun p y => (k _ y).trans (and_iff_right p.property)⟩

end Iteration

end
end YarnBridge
