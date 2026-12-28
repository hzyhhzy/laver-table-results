import YarnBridge.StablePrefix

/-! An adjacent pair of generic extensions carries a canonical initial inclusion and the critical lift. Aligned pairs also carry the lift of the original embedding. -/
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


structure Link (I : Iteration C) (i : A.NatIn)
    {G : (I.Q i).Cond → Prop} {H : (I.Q (S i)).Cond → Prop}
    (_J : (I.Q i).Context G) (_E : (I.Q (S i)).Context H) : Prop where
  projects : (I.next i).project H = G

structure Move (I : Iteration C) (i : A.NatIn)
    {G : (I.Q i).Cond → Prop} {H : (I.Q (S i)).Cond → Prop}
    (J : (I.Q i).Context G) (E : (I.Q (S i)).Context H) (k : A.NatIn) where
  f : SemanticMap J.mem E.mem
  names : ∀ x, f.fn (J.eval x) = E.eval (C.act k x)
  checks : ∀ x, f.fn (J.check (groundBase C) x) = E.check (groundBase C) (C.act k x)

theorem Move.rankAt {k l : A.NatIn} (M : Move I i J E k) (a : le k l) :
    M.f.fn (V C J l) = V C E (S l) := by
  have m := (M.f.level _ _).mp (rank C J l)
  have g : M.f.fn (d C J l) = d C E (S l) := by
    unfold Extension.d
    rw [M.checks,C.act_height a]
  rw [g] at m
  exact m.unique (extensionPA C E).U (lim C E _).1.1 (rank C E _)

namespace Link
variable (L : Link I i J E)

def inc : Inclusion (groundBase C) J E :=
  Classical.choice ((I.literal (lt_succ_self i)).includeInto (groundBase C) J E L.projects)

theorem same : L.inc.fn (V C J i) = V C E i :=
  stable C _ (I.part (S i)).valid E (a:=I.site (lt_succ_self i))
    (I.direct (.inl (lt_succ_self i))) (I.same _) (I.trim _) (I.literal _) J L.projects L.inc

theorem hasMove {k : A.NatIn} (a : le k i)
    (h : ∀ x, G x → H ((I.liftAct a).image x)) : Nonempty (Move I i J E k) := by
  obtain ⟨u,v⟩ := I.carrier a
  obtain ⟨f,b,e,c⟩ := (action C k).liftExtension (groundBase C) (groundBase C)
    J E u v (fun x m => ⟨_,h x m,rfl⟩)
  exact ⟨⟨⟨f,fun p y => e y p⟩,b,c⟩⟩

include L in
theorem kExists : Nonempty (Move I i J E i) := by
  apply hasMove (le_refl i)
  intro x b
  rw [← L.projects] at b
  obtain ⟨q,m,h⟩ := b
  obtain ⟨p,e,l⟩ := I.literal (lt_succ_self i) x
  have eq : p = (I.liftAct (le_refl i)).image x :=
    Subtype.ext (e.trans (C.act_fixed (I.low _ x)).symm)
  exact eq ▸ E.gen.up ((l q).mpr h) m

def K := Classical.choice L.kExists

include L in
theorem jExists {p : (I.Q (S i)).Cond} (g : I.Good i p) (m : H p) :
    Nonempty (Move I i J E (num 0)) := by
  apply hasMove (zero_le i)
  intro x b
  exact I.extend g E m _ (L.projects.symm ▸ b)

end Link

end Iteration

end
end YarnBridge
