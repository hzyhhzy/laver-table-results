import YarnBridge.Tree

/-! Consecutive critical stages in an extension have an internally elementary identity embedding. It persists under one more prefix extension. -/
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


theorem prior (I : Iteration C) (i : A.NatIn) {H : (I.Q (S i)).Cond → Prop}
    (E : (I.Q (S i)).Context H) : (I.Q i).Context ((I.next i).project H) :=
  Prefix.context (groundBase C) (I.trim (lt_succ_self i)) E

theorem fromPrior (I : Iteration C) (i : A.NatIn) {H : (I.Q (S i)).Cond → Prop}
    (E : (I.Q (S i)).Context H) : Link I i (I.prior i E) E := ⟨rfl⟩

namespace Link
variable (L : Link I i J E)

include L in
theorem identity : Tree.Ident E.mem (V C E i) (V C E (S i)) := by
  obtain ⟨f,e,t⟩ := L.embedding L.K (le_refl i) (le_refl i)
  refine ⟨f,e,?_⟩
  intro x m
  obtain ⟨y,b,rfl⟩ := L.old m
  have u := t _ b
  rwa [L.fixed b] at u

include L in
theorem priorIdentity {j : A.NatIn} (h : lt j i)
    (p : Tree.Ident J.mem (V C J j) (V C J (S j))) :
    Tree.Ident E.mem (V C E j) (V C E (S j)) := by
  obtain ⟨a⟩ := L.preserved (.inl h)
  have k := LTF.A.Model.succ_le_of_lt h
  obtain ⟨b⟩ := L.preserved k
  obtain ⟨f,g,t⟩ := p
  have v := a.upIdentity b g t
  rw [L.earlier (.inl h),L.earlier k] at v
  exact ⟨_,v⟩

end Link

theorem oldIdentity (I : Iteration C) (j : A.NatIn)
    {T : (I.Q (S (S j))).Cond → Prop} (D : (I.Q (S (S j))).Context T) :
    Tree.Ident D.mem (V C D j) (V C D (S j)) :=
  (I.fromPrior _ D).priorIdentity (lt_succ_self _) (I.fromPrior _ (I.prior _ D)).identity

end Iteration

end
end YarnBridge
