import YarnBridge.Scoring

/-! The rank attached to a vertex or to an initial bound is always a checked ordinal. Move the same labeling to the next extension. -/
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

abbrev Scored (C : Witness A) {P : Poset C.mem} {G : P.Cond → Prop} (J : P.Context G)
    (i : A.NatIn) (f : J.Universe) :=
  Tree.Score J.mem (J.check (groundBase C) (omega C)) (V C J i) (Extension.d C J (S i)) f

def Reserve (I : Iteration C) (i : A.NatIn) {G : (I.Q i).Cond → Prop}
    (J : (I.Q i).Context G) (n : Nat) (x : C.Ground) :=
  ∃ f, Scored C J i f ∧ Tree.Room J.mem f (J.check (groundBase C) x) n

def Value (I : Iteration C) (j : A.NatIn) {G : (I.Q (S (S j))).Cond → Prop}
    (J : (I.Q (S (S j))).Context G) (x : C.Ground) :=
  ∃ f p, Scored C J (S (S j)) f ∧ I.Tip j J p ∧ At J.mem f p (J.check (groundBase C) x)

namespace Link
variable (L : Link I i J E)

theorem fixes_omega : L.K.f.fn (J.check (groundBase C) (omega C)) =
    E.check (groundBase C) (omega C) := by
  rw [L.K.checks,C.act_fixed (C.ordinal_low i _ (below C i))]

theorem send {f} (s : Scored C J i f) : Scored C E (S i) (L.K.f.fn f) := by
  have k := Coding.sendScore L.K.f s
  rw [L.fixes_omega,L.K.rankAt (le_refl i)] at k
  unfold Extension.d at k
  rwa [L.K.checks,C.act_height (.inl (lt_succ_self i))] at k

include L in
theorem spend {x : C.Ground} {n : Nat} (h : C.mem x (C.height (S i)))
    (r : I.Reserve i J (n+1) x) :
    ∃ y, C.mem y (C.height (S (S i))) ∧ C.mem y (C.act i x) ∧ I.Reserve (S i) E n y := by
  obtain ⟨f,t,a⟩ := r
  have w := Coding.sendRoom L.K.f a
  rw [L.K.checks] at w
  obtain ⟨z,k,b⟩ := w
  obtain ⟨y,m,rfl⟩ := (E.checkTrace (groundBase C) _ _).mp k
  have up : C.mem (C.act i x) (C.act i (C.height (S i))) := ((C.move i).mem ..).mp h
  rw [C.act_height (.inl (lt_succ_self i))] at up
  exact ⟨y,(C.ground_limit _).1.1 _ up _ m,m,_,L.send t,b⟩

end Link

end Iteration

end
end YarnBridge
