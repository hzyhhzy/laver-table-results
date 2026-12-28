import YarnBridge.ExtendValue

/-! One ground relation for all internal indices. From the third index onward each witness extends to a lower value on a precisely specified successor vertex. -/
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

def Options (I : Iteration C) (i : A.NatIn) (x : C.Ground) :=
  let z := (num 0 : A.NatIn)
  (i = z ∧ I.Start x) ∨ (i = S z ∧ I.Gate z 1 x) ∨
    (i = S (S z) ∧ I.Gate (S z) 0 x) ∨
      ∃ j, i = S (S (S j)) ∧ I.Active (S j) x

def Family (I : Iteration C) (i : A.NatIn) (x : X) :=
  ∃ u : C.Ground, u.val = x ∧ C.mem u (C.height (S i)) ∧ I.Options i u

theorem options_next {u : C.Ground} (m : C.mem u (C.height (S i))) (h : I.Options i u) :
    ∃ y, C.mem y (C.height (S (S i))) ∧ C.mem y (C.act i u) ∧ I.Options (S i) y := by
  rcases h with ⟨rfl,s⟩ | ⟨rfl,s⟩ | ⟨rfl,s⟩ | ⟨j,rfl,s⟩
  · obtain ⟨_,b,k,g⟩ := s.next m
    exact ⟨_,b,k,.inr (.inl ⟨rfl,g⟩)⟩
  · obtain ⟨_,b,k,g⟩ := s.next m
    exact ⟨_,b,k,.inr (.inr (.inl ⟨rfl,g⟩))⟩
  · obtain ⟨_,b,k,g⟩ := s.enter
    exact ⟨_,b,k,.inr (.inr (.inr ⟨num 0,rfl,g⟩))⟩
  obtain ⟨_,b,k,g⟩ := s.next (zero_lt_succ j)
  exact ⟨_,b,k,.inr (.inr (.inr ⟨S j,rfl,g⟩))⟩

theorem descending {x : X} (h : I.Family i x) :
    ∃ y z, I.Family (S i) y ∧ At A.rel (C.power i) x z ∧ A.rel y z := by
  obtain ⟨u,rfl,m,b⟩ := h
  obtain ⟨y,b,k,t⟩ := options_next m b
  exact ⟨y.val,(C.act i u).val,⟨y,rfl,b,t⟩,C.value i u,k⟩

def HasFirst (I : Iteration C) :=
  ∃ (G : (I.Q (num 0)).Cond → Prop) (J : (I.Q (num 0)).Context G),
    Collapse.RegularOn J.mem (V C J (num 0)) (Extension.d C J (S (num 0))) ∧
    ∃ f, Scored C J (num 0) f

theorem first (e : I.HasFirst) : ∃ y, I.Family (num 0) y := by
  obtain ⟨G,J,m,f,t⟩ := e
  obtain ⟨a,l,b⟩ := Tree.first_room t (limit.mpr (lim C J _)) m
  obtain ⟨x,k,rfl⟩ := (J.checkTrace (groundBase C) _ _).mp l
  obtain ⟨p,_,g⟩ := (reserve_iff J 2 x).mp ⟨f,t,b⟩
  exact ⟨_,x,rfl,k,.inl ⟨rfl,p,g⟩⟩

theorem contradiction (e : I.HasFirst) (d : Witness.DefFamily (A:=A) I.Family) : False := by
  refine C.no_family I.Family d (first e) ?_ (fun _ _ => descending)
  rintro i x ⟨u,rfl,m,_⟩
  exact m

end Iteration

end
end YarnBridge
