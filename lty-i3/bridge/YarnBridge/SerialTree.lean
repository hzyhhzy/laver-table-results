import YarnBridge.FirstStage

/-! Width one rules out a decreasing labeling, and regularity would provide one from well-foundedness. Thus the old universe already contains a nonempty serial subset of the tree. -/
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

open Extension
open LTF.A.Model (zero_lt_succ)
variable {I} {i : A.NatIn} {G : (I.Q i).Cond → Prop} {H : (I.Q (S i)).Cond → Prop}
  {J : (I.Q i).Context G} {E : (I.Q (S i)).Context H}

theorem smallQ (I : Iteration C) (i : A.NatIn) :
    C.mem (I.Q i).base ((groundBase C).stage (C.height (S i))) := by
  rw [I.same (lt_succ_self i)]
  exact (I.part (S i)).valid.small (I.direct (le_refl _)) (I.site (lt_succ_self i))
    (rising (lt_succ_self i))

theorem regular (J : (I.Q i).Context G) :
    Collapse.RegularOn J.mem (V C J i) (Extension.d C J (S i)) :=
  (J.smallForcing (groundBase C) (limit.mp (C.ground_limit (S i))) (I.smallQ i)
    (groundRegular C _)).2.1 _ (Link.lower J (lt_succ_self _))

theorem serial {G : (I.Q (num 0)).Cond → Prop} (J : (I.Q (num 0)).Context G) :
    ∃ U, Tree.SerialSet J.mem (J.check (groundBase C) (omega C)) (V C J (num 0)) U := by
  apply Classical.byContradiction
  intro w
  have m : ∃ b, J.mem b (Extension.d C J (S (num 0))) :=
    ⟨_,Link.grows J (lt_succ_self _)⟩
  exact Define.noFirst I ⟨G,J,regular J,
    Tree.scoring (J.base (groundBase C)).toSets (regular J) (lim C J _).1 m w⟩

theorem Link.serialUp {U} (L : Link I i J E)
    (s : Tree.SerialSet J.mem (J.check (groundBase C) (omega C)) (V C J i) U) :
    Tree.SerialSet E.mem (E.check (groundBase C) (omega C)) (V C E i) (L.inc.fn U) := by
  obtain ⟨b,⟨x,m⟩,k⟩ := s
  have small (y) (l : J.mem y U) : E.mem (L.inc.fn y) (V C E i) := by
    rw [← L.same]
    exact (L.inc.initial.edge _ _).mp (b _ l)
  refine ⟨?_,⟨_,(L.inc.initial.edge _ _).mp m⟩,?_⟩
  · intro z n
    obtain ⟨a,u,rfl⟩ := (Collapse.initialTrace L.inc.initial _ _).mp n
    exact small a u
  intro z n
  obtain ⟨a,u,rfl⟩ := (Collapse.initialTrace L.inc.initial _ _).mp n
  obtain ⟨y,l,t⟩ := k a u
  have p := Coding.sendEdge L.K.f t
  rw [L.fixes_omega,L.fixed (b a u),L.fixed (b y l)] at p
  exact ⟨_,(L.inc.initial.edge _ _).mp l,p⟩

end Iteration

end
end YarnBridge
