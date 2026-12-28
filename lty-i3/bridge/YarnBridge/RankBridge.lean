import YarnBridge.InternalMove

/-! Rank closure and the transition from literal inclusions to internally elementary embeddings for all earlier critical levels. -/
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

open LTF.A.Model (le_trans)
variable {j k : A.NatIn}

theorem grows {P : Poset C.mem} {F : P.Cond → Prop} (D : P.Context F)
    (h : lt j k) : D.mem (Extension.d C D j) (Extension.d C D k) :=
  ((D.initial (groundBase C)).edge _ _).mp (rising h)

theorem lower {P : Poset C.mem} {F : P.Cond → Prop} (D : P.Context F)
    (h : lt j k) : D.mem (V C D j) (V C D k) := by
  apply ((D.base (groundBase C)).memStage (lim C D k).1 _).mpr
  unfold V
  rw [(D.base (groundBase C)).height (lim C D j).1]
  exact grows D h

theorem nested {P : Poset C.mem} {F : P.Cond → Prop} (D : P.Context F)
    (h : le j k) : Sub D.mem (V C D j) (V C D k) := by
  rcases h with e|rfl
  · exact (frame C D k).trans _ (lower D e)
  exact fun _ m => m

theorem preserved (h : le j i) : Nonempty (Preserved J.mem E.mem L.inc.fn (V C J j)) := by
  have st := (atDirect C _ (I.part (S i)).valid E (I.direct (le_trans h (.inl (lt_succ_self i))))).1
  refine ⟨⟨L.inc.initial,frame C J _,?_,?_,L.K.f,fun _ m => L.fixed (nested J h _ m)⟩⟩
  · rw [L.earlier h]
    exact frame C E j
  rw [L.earlier h]
  exact close C E st

theorem protects (M : Move I i J E k) (a : le k i) {x} (m : J.mem x (V C J k)) :
    M.f.fn x = L.inc.fn x := by
  obtain ⟨_,g,t⟩ := L.graph M (V C J k)
  have w := L.earlier a
  unfold V Extension.d at w
  rw [← L.inc.checks (C.height k)] at w
  refine fixed_below _ _ (extensionPA C E).U L.inc.initial M.f (lim C J k).1 w ?_ g t m
  intro b h
  obtain ⟨x,y,rfl⟩ := (J.checkTrace (groundBase C) _ _).mp h
  rw [M.checks,L.inc.checks,C.act_fixed (C.ordinal_low k x y)]

theorem embedding (M : Move I i J E k) (a : le k j) (h : le j i) :
    ∃ f, Elem E.mem f (V C E j) (V C E (S j)) ∧
      ∀ x, J.mem x (V C J j) → At E.mem f (L.inc.fn x) (M.f.fn x) := by
  obtain ⟨P⟩ := L.preserved h
  obtain ⟨f,g,t⟩ := L.graph M (V C J j)
  have p := P.elementary M.f (frame C J k) (fun _ => L.protects M (le_trans a h)) (frame C J (S j))
    (lower J (lt_succ_self _)) g t
  rw [L.earlier h,M.rankAt a] at p
  exact ⟨f,p,t⟩

end Link

end Iteration

end
end YarnBridge
