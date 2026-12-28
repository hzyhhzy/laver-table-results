import YarnBridge.PartialLift

/-! Consecutive restrictions of the original lift extend one another after transport through the canonical prefix. -/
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


theorem Tracks.continues (t : L.Tracks M j f) (v : R.Tracks N (S j) g) (h : le j i) :
    Sub D.mem (R.inc.fn f) g := by
  intro p m
  obtain ⟨w,k,rfl⟩ := (Collapse.initialTrace R.inc.initial _ _).mp m
  obtain ⟨x,mx,y,o⟩ := t.elem.1.1.1 _ k
  have xy := (o.entry (extensionPA C E).U f).mp k
  rw [← L.earlier h] at mx
  obtain ⟨a,ma,rfl⟩ := (Collapse.initialTrace L.inc.initial _ _).mp mx
  have eq := t.elem.1.1.unique xy (t.read _ ma)
  subst y
  have me := (L.inc.initial.edge _ _).mp ma
  rw [L.earlier h] at me
  have low := nested E (j:=j) (.inl (lt_succ_self j)) _ me
  have b := v.read _ low
  rw [L.square R M N] at b
  have pair : OP D.mem (R.inc.fn w) (R.inc.fn (L.inc.fn a)) (R.inc.fn (M.f.fn a)) :=
    R.inc.initial.pair_up o
  exact (pair.entry (extensionPA C D).U g).mpr b

theorem Tracks.vertex (t : L.Tracks M j f) (h : lt j i) :
    ∃ p, E.mem p (V C E (S i)) ∧ Tree.Node E.mem p (Extension.d C E j) (Extension.d C E (S j)) f := by
  obtain ⟨p,m⟩ := Tree.node (extensionPA C E).U (Extension.d C E j) (Extension.d C E (S j)) f
  have k := LTF.A.Model.succ_lt_succ h
  have low := (rank C E (S i)).contains (extensionPA C E).U (lim C E _).1.1
  exact ⟨p,m.mem (frame C E (S i)) (low _ (grows E (lt_trans h (lt_succ_self _))))
    (low _ (grows E k)) (t.small k),m⟩

end Link

end Iteration

end
end YarnBridge
