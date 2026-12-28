import YarnBridge.Identity

/-! Record the restriction of the original lift to a rank. It is nontrivial already at the zeroth critical point whenever the source is high enough. -/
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

open YarnChoice Extension
variable {I} {i : A.NatIn} {G : (I.Q i).Cond → Prop} {H : (I.Q (S i)).Cond → Prop}
  {J : (I.Q i).Context G} {E : (I.Q (S i)).Context H}

namespace Link
variable (L : Link I i J E)

open LTF.A.Model (zero_lt_succ)
variable (M : Move I i J E (num 0)) {j : A.NatIn} {f : E.Universe}

structure Tracks (j : A.NatIn) (f : E.Universe) : Prop where
  elem : Elem E.mem f (V C E j) (V C E (S j))
  read : ∀ x, J.mem x (V C J j) → At E.mem f (L.inc.fn x) (M.f.fn x)

theorem tracked (h : le j i) : ∃ f, L.Tracks M j f := by
  obtain ⟨g,e,t⟩ := L.embedding M (zero_le j) h
  exact ⟨g,e,t⟩

variable {L M}
theorem Tracks.critical (t : L.Tracks M j f) (h : lt (num 0) j) :
    At E.mem f (Extension.d C E (num 0)) (Extension.d C E (S (num 0))) := by
  have m := t.read _ ((rank C J j).contains (extensionPA C J).U (lim C J j).1.1 _ (grows J h))
  unfold Extension.d at *
  rwa [L.inc.checks,M.checks,C.act_height (zero_le _)] at m

theorem Tracks.good (t : L.Tracks M j f) (h : lt (num 0) j)
    (e : Tree.Ident E.mem (V C E j) (V C E (S j))) :
    Tree.Good E.mem (E.check (groundBase C) (omega C)) (Extension.d C E j) (Extension.d C E (S j)) f := by
  refine ⟨limit.mpr (lim C E j),limit.mpr (lim C E (S j)),
    ((E.initial (groundBase C)).edge _ _).mp (below C j),grows E (lt_succ_self j),
    _,_,rank C E j,rank C E (S j),e,t.elem,_,grows E h,?_⟩
  intro p
  have b := t.elem.1.1.unique (t.critical h) p
  have m := grows E (lt_succ_self (num 0))
  rw [b] at m
  exact (E.base (groundBase C)).toSets.irrefl _ m

theorem Tracks.small (t : L.Tracks M j f) (h : lt (S j) (S i)) :
    E.mem f (V C E (S i)) :=
  (frame C E _).maps_mem (lower E (LTF.A.Model.lt_trans (lt_succ_self _) h)) (lower E h) t.elem.1

end Link

end Iteration

end
end YarnBridge
