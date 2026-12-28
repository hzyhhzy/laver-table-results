import YarnBridge.OldAssignments

/-! The universal clause ranges over all assignments in the smaller rank. Initiality suffices to transport agreement off a variable. -/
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

open Collapse
variable {u : X → Y} {V n a b d p l : X} {g : Y}
namespace Preserved
variable (P : Preserved r s u V)

include P

theorem agree (x y z : X) : Agree r x y z ↔ Agree s (u x) (u y) (u z) := by
  constructor
  · rintro h i a ⟨ne,q⟩
    obtain ⟨j,b,rfl,rfl,m⟩ := oldEntry P.old q
    exact (P.read _ _ _).mp (h _ _ ⟨fun e => ne (congrArg _ e),m⟩)
  rintro h i a ⟨ne,q⟩
  exact (P.read _ _ _).mpr (h _ _ ⟨fun e => ne (P.old.inject _ _ e),(P.read _ _ _).mp q⟩)

theorem updates (h : NatSet r n) (i t d p : X) :
    (∀ a, Maps r a n V ∧ Agree r i t a → At r d p a) ↔
    (∀ a, Maps s a (u n) (u V) ∧ Agree s (u i) (u t) a → At s (u d) (u p) a) := by
  constructor
  · rintro g a ⟨m,q⟩
    obtain ⟨x,b,rfl⟩ := P.assignment h m
    exact (P.read _ _ _).mp (g _ ⟨b,(P.agree _ _ _).mpr q⟩)
  rintro g a ⟨m,q⟩
  exact (P.read _ _ _).mpr (g _ ⟨P.assigned m,(P.agree _ _ _).mp q⟩)

theorem node (x y z : X) : Node4 r x y z ↔ Node4 s (P.K.fn x) (P.K.fn y) (P.K.fn z) := by
  apply P.K.by_template (i:=N 3) (φ:=LaverReflection.binaryZ 4 (N 0) (N 1) (N 2))
    (a:=SemanticMap.triple x y z)
  · exact view_Node4 ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_Node4 ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem forall_old (h : NatSet r n) (k : Lang r n l) (v : Table r n V l d)
    (m : Maps r a n V) {i t q} (o : s i (u n) ∧ s t (u l) ∧ Node4 s q i t) :
    At s (u d) q (u a) ↔ ∀ b, Maps s b (u n) (u V) ∧ Agree s i (u a) b → At s (u d) t b := by
  obtain ⟨j,y,rfl⟩ := (initialTrace P.old _ _).mp o.1
  obtain ⟨z,w,rfl⟩ := (initialTrace P.old _ _).mp o.2.1
  obtain ⟨b,e,rfl⟩ := (initialTrace P.old _ _).mp ((P.codes h k).1.2.2.2 _ _ _ o)
  have node := P.node b j z
  rw [P.fixed (P.formula h k e),P.fixed (P.low.trans _ (P.low.nat_mem h) _ y),
    P.fixed (P.formula h k w)] at node
  exact (P.read ..).symm.trans (((v.2 _ m).2.2.2.2 _ _ _ ⟨y,w,node.mpr o.2.2⟩).trans
    (P.updates h ..))

end Preserved

end
end YarnBridge
