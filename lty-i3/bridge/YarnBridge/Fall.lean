import YarnBridge.Value

/-! Comparison of the new vertex with the last bound, and of a successor vertex with its predecessor. The inequalities are reflected to ordinals in the ground universe. -/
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

theorem readScore {f} (s : Scored C E (S (S j)) f) {p} (t : I.Tip j E p) :
    ∃ x, C.mem x (C.height (S (S (S j)))) ∧ At E.mem f p (E.check (groundBase C) x) := by
  obtain ⟨a,h⟩ := s.1.1.get t.mem
  obtain ⟨x,u,rfl⟩ := (E.checkTrace (groundBase C) _ _).mp (s.1.2 _ _ h)
  exact ⟨x,u,h⟩

theorem Link.enter {G : (I.Q (S j)).Cond → Prop} {J : (I.Q (S j)).Context G}
    (L : Link I (S j) J E) {x} (a : I.Reserve (S j) J 0 x)
    {p} (g : I.Good (S j) p) (m : H p) :
    ∃ y, C.mem y (C.height (S (S (S j)))) ∧ C.mem y (C.act (S j) x) ∧ I.Value j E y := by
  obtain ⟨f,s,b⟩ := a
  have t := L.send s
  have h := Coding.sendRoom L.K.f b
  rw [L.K.checks] at h
  obtain ⟨z,q⟩ := tip g m E
  obtain ⟨y,l,k⟩ := readScore t q
  exact ⟨y,l,((E.initial (groundBase C)).edge _ _).mpr (h _ _ k),_,z,t,q,k⟩

theorem Link.fall {T : (I.Q (S (S (S j)))).Cond → Prop} {D : (I.Q (S (S (S j)))).Context T}
    (L : Link I (S (S j)) E D) (h : lt (num 0) j) {x} (a : I.Value j E x)
    {p} (g : I.Good (S (S j)) p) (m : T p) :
    ∃ y, C.mem y (C.height (S (S (S (S j))))) ∧
      C.mem y (C.act (S (S j)) x) ∧ I.Value (S j) D y := by
  obtain ⟨f,w,s,b,d⟩ := a
  have t := L.send s
  obtain ⟨z,q⟩ := tip g m D
  obtain ⟨y,l,k⟩ := readScore t q
  have u := (L.K.f.atPair ..).mp d
  rw [L.K.checks] at u
  have v := t.2 _ _ _ _ u k (Tip.follows L h b q)
  exact ⟨y,l,((D.initial (groundBase C)).edge _ _).mpr v,_,z,t,q,k⟩

end Iteration

end
end YarnBridge
