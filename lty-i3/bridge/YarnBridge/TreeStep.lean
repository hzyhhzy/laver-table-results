import YarnBridge.Extends

/-! The critical lift fixes the old vertex. Inside the next extension, the vertex from the newly lifted original embedding is a successor in the tree. -/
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

open LTF.A.Model (zero_lt_succ lt_trans le_of_lt)
variable {T : (I.Q (S (S i))).Cond → Prop} {D : (I.Q (S (S i))).Context T}
  {L} {R : Link I (S i) E D} {M : Move I i J E (num 0)}
  {N : Move I (S i) E D (num 0)} {j : A.NatIn} {f : E.Universe} {g : D.Universe}


theorem Tracks.later (t : L.Tracks M j f) (R : Link I (S i) E D) (h : lt j i) (z : lt (num 0) j)
    (e : Tree.Ident E.mem (V C E j) (V C E (S j))) :
    Tree.Good D.mem (D.check (groundBase C) (omega C)) (Extension.d C D j) (Extension.d C D (S j))
      (R.inc.fn f) := by
  have a := lt_trans h (lt_succ_self i)
  have b := LTF.A.Model.succ_lt_succ h
  obtain ⟨U⟩ := R.preserved (.inl a)
  obtain ⟨W⟩ := R.preserved (.inl b)
  have v := U.upElem W t.elem
  rw [R.earlier (.inl a),R.earlier (.inl b)] at v
  have w := R.priorIdentity a e
  refine ⟨limit.mpr (lim C D j),limit.mpr (lim C D (S j)),
    ((D.initial (groundBase C)).edge _ _).mp (below C j),grows D (lt_succ_self j),
    _,_,rank C D j,rank C D (S j),w,v,_,grows D z,?_⟩
  intro p
  have c := t.critical z
  have u : At D.mem (R.inc.fn f) (R.inc.fn (Extension.d C E (num 0)))
      (R.inc.fn (Extension.d C E (S (num 0)))) := R.inc.initial.read_up c
  unfold Extension.d at u
  rw [R.inc.checks,R.inc.checks] at u
  have m := grows D (lt_succ_self (num 0))
  unfold Extension.d at m
  rw [v.1.1.unique u p] at m
  exact (D.base (groundBase C)).toSets.irrefl _ m

theorem Tracks.follows (t : L.Tracks M j f) (v : R.Tracks N (S j) g)
    (h : lt j i) (z : lt (num 0) j)
    (e : Tree.Ident E.mem (V C E j) (V C E (S j)))
    (b : Tree.Ident D.mem (V C D (S j)) (V C D (S (S j))))
    {p : E.Universe} {q : D.Universe}
    (x : Tree.Node E.mem p (Extension.d C E j) (Extension.d C E (S j)) f)
    (y : Tree.Node D.mem q (Extension.d C D (S j)) (Extension.d C D (S (S j))) g) :
    Tree.Follows D.mem (D.check (groundBase C) (omega C)) (R.K.f.fn p) q := by
  obtain ⟨p',m,x'⟩ := t.vertex h
  have eq := x.unique (extensionPA C E).U x'
  subst p'
  rw [R.fixed m]
  have u := x.up R.inc.initial
  unfold Extension.d at u
  rw [R.inc.checks,R.inc.checks] at u
  exact ⟨_,_,_,_,_,u,y,t.later R h z e,v.good (zero_lt_succ _) b,t.continues v (le_of_lt h)⟩

end Link

end Iteration

end
end YarnBridge
