import YarnBridge.TreeStep

/-! The vertex at stage j+2 uses just the last two forcings. Adjacent vertices compare after taking a single projection, including for nonstandard j. -/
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
variable {I} {j : A.NatIn}
  {H : (I.Q (S (S j))).Cond → Prop} {E : (I.Q (S (S j))).Context H}

def Tip (I : Iteration C) (j : A.NatIn) {H : (I.Q (S (S j))).Cond → Prop}
    (E : (I.Q (S (S j))).Context H) (p : E.Universe) :=
  ∃ (M : Move I (S j) (I.prior _ E) E (num 0)) (f : E.Universe),
    (I.fromPrior _ E).Tracks M j f ∧
    Tree.Node E.mem p (Extension.d C E j) (Extension.d C E (S j)) f

theorem tip {x} (a : I.Good (S j) x) (m : H x) (E : (I.Q (S (S j))).Context H) :
    ∃ p, I.Tip j E p := by
  obtain ⟨M⟩ := (I.fromPrior _ E).jExists a m
  obtain ⟨f,t⟩ := (I.fromPrior _ E).tracked M (.inl (lt_succ_self j))
  obtain ⟨p,_,q⟩ := t.vertex (lt_succ_self j)
  exact ⟨p,M,f,t,q⟩

theorem Tip.mem {p : E.Universe} (t : I.Tip j E p) :
    E.mem p (V C E (S (S j))) := by
  obtain ⟨_,_,v,n⟩ := t
  obtain ⟨y,m,b⟩ := v.vertex (lt_succ_self j)
  exact (b.unique (extensionPA C E).U n) ▸ m

theorem Tip.follows {T : (I.Q (S (S (S j)))).Cond → Prop} {D : (I.Q (S (S (S j)))).Context T}
    (R : Link I (S (S j)) E D) (h : lt (num 0) j)
    {x : E.Universe} {y : D.Universe} (p : I.Tip j E x) (q : I.Tip (S j) D y) :
    Tree.Follows D.mem (D.check (groundBase C) (omega C)) (R.K.f.fn x) y := by
  have eq := R.projects
  subst H
  obtain ⟨_,_,u,a⟩ := p
  obtain ⟨_,_,v,b⟩ := q
  exact u.follows v (lt_succ_self j) h (I.oldIdentity _ E) (I.oldIdentity _ D) a b

end Iteration

end
end YarnBridge
