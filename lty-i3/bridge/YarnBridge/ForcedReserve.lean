import YarnBridge.Claims

/-! The three initial claims are represented in the ground model by ordinary forcing translations. A strengthening inside the filter can preserve any active condition. -/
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

open Coding

def reserveArgs (I : Iteration C) (i : A.NatIn) (x : C.Ground) :=
  four ((I.Q i).checkName (groundBase C) (omega C))
    ((I.Q i).checkName (groundBase C) (C.height i))
    ((I.Q i).checkName (groundBase C) (C.height (S i)))
    ((I.Q i).checkName (groundBase C) x)

def BoundAt (I : Iteration C) (i : A.NatIn) (n : Nat) (x : C.Ground) (p : (I.Q i).Cond) :=
  atName (forced (initCode n)) (I.Q i) (I.reserveArgs i x) p.val

theorem reserve_iff (J : (I.Q i).Context G) (n : Nat) (x : C.Ground) :
    I.Reserve i J n x ↔ ∃ p, G p ∧ I.BoundAt i n x p := by
  apply Iff.trans _ ((forcing (initCode n)).truth J (I.reserveArgs i x))
  change _ ↔ ∃ W f, Level J.mem (Extension.d C J i) W ∧
    Tree.Score J.mem (J.check (groundBase C) (omega C)) W (Extension.d C J (S i)) f ∧
    Tree.Room J.mem f (J.check (groundBase C) x) n
  constructor
  · rintro ⟨f,s,a⟩
    exact ⟨_,f,rank C J _,s,a⟩
  rintro ⟨W,f,u,s,a⟩
  have e := u.unique (extensionPA C J).U (lim C J _).1.1 (rank C J _)
  subst W
  exact ⟨f,s,a⟩

def Gate (I : Iteration C) (i : A.NatIn) (n : Nat) (x : C.Ground) :=
  ∃ p, I.Good i p ∧ I.BoundAt (S i) n x p

theorem gate {x : C.Ground} {n : Nat} (s : I.Reserve (S i) E n x)
    {p} (g : I.Good i p) (m : H p) : I.Gate i n x := by
  obtain ⟨q,h,d⟩ := (reserve_iff E _ _).mp s
  obtain ⟨z,_,l,b⟩ := E.gen.directed m h
  exact ⟨z,I.stronger g l,(forcing (initCode n)).mono (I.Q _) E.rows E.sep _ b d⟩

def Start (I : Iteration C) (x : C.Ground) := ∃ p, I.BoundAt (num 0) 2 x p

end Iteration

end
end YarnBridge
