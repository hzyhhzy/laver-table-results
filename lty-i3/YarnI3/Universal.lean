import YarnI3.PureZF
import F1PA.ReadProof

/-!
A single family of pure ZF proof checks for arbitrary presented orders.
An order is identified by the open formula Q(x,y) for a descending step.
One proof rules out a total descending function. For each queried edge
there is a second proof certifying Q at its two numeral arguments.
This removes the PR syntax tree from the object-language verifier.
-/
namespace YarnI3.Universal
open F1PA.Sets
open LTF.HUGE.Standard.Template
open LTF.HUGE.Standard (PureZF Proved completeness)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open LTF.A.Model (Ops num)
open LTF.HUGE.Finite
open LTF.HUGE.Rows (TheoremAt plain)
open LTF.B.FromTape.Source (impS negS allS)
open LaverReflection (Z N memZ atZ omegaZ maps succZ joinZ andS)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
local infixr:40 " ⋏ " => joinZ andS
variable {X M : Type} {r : X → X → Prop} {s : Nat → X}

def Head (r : X → X → Prop) (s : Nat → X) :=
  ChoiceIn r ∧ I3 r ∧ Omega r (s 2) ∧ Maps r (s 3) (s 2) (s 2)

def Guard (r : X → X → Prop) (s : Nat → X) :=
  r (s 4) (s 2) ∧ Succ r (s 4) (s 5) ∧ At r (s 3) (s 4) (s 0) ∧ At r (s 3) (s 5) (s 1)

def Edge (D : Presentation) (r : X → X → Prop) (s : Nat → X) :=
  D.Dom r (s 0) ∧ D.Dom r (s 1) ∧ D.Less r (s 1) (s 0)

def headZ := choiceZ ⋏ i3Z ⋏ omegaZ (N 2) ⋏ maps (N 3) (N 2) (N 2)
def guardZ := memZ (N 4) (N 2) ⋏ succZ (N 4) (N 5) ⋏
  atZ (N 3) (N 4) (N 0) ⋏ atZ (N 3) (N 5) (N 1)
def edgeZ (D : Presentation) := D.domZ (N 0) ⋏ D.domZ (N 1) ⋏ D.lessZ (N 1) (N 0)

theorem head_view : View r (N 6) s headZ (Head r s) := by
  apply View.both view_choice
  apply View.both view_i3
  apply View.both (view_Omega ⟨by decide,rfl⟩)
  exact view_Maps ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem guard_view : View r (N 6) s guardZ (Guard r s) := by
  apply View.both (View.mem ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
  apply View.both (view_Succ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
  apply View.both (view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
  exact view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem edge_view (D : Presentation) : View r (N 6) s (edgeZ D) (Edge D r s) := by
  apply View.both (D.view_dom ⟨by decide,rfl⟩)
  apply View.both (D.view_dom ⟨by decide,rfl⟩)
  exact D.view_less ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

def head : Fm := Classical.choose (head_view (r := fun _ _ : Unit => False) (s := fun _ => ()))
def guard : Fm := Classical.choose (guard_view (r := fun _ _ : Unit => False) (s := fun _ => ()))
def edge (D : Presentation) : Fm :=
  Classical.choose (edge_view (r := fun _ _ : Unit => False) (s := fun _ => ()) D)

theorem head_true : Holds r s head ↔ Head r s :=
  head_view.atForm (Classical.choose_spec (head_view (r := fun _ _ : Unit => False)
    (s := fun _ => ()))).1

theorem guard_true : Holds r s guard ↔ Guard r s :=
  guard_view.atForm (Classical.choose_spec (guard_view (r := fun _ _ : Unit => False)
    (s := fun _ => ()))).1

theorem edge_true (D : Presentation) : Holds r s (edge D) ↔ Edge D r s :=
  (edge_view D).atForm (Classical.choose_spec (edge_view (r := fun _ _ : Unit => False)
    (s := fun _ => ()) D)).1

/-- The premise may be any fixed first-order formula. The tag can be nonstandard in
the arithmetics where this ambient formula is used. -/
def denyWith (premise q : Fm) : Fm :=
  .imp premise (.neg (.all 4 (.all 5 (.all 0 (.all 1 (.imp guard q))))))

def denyFrom [Ops M] (premise : Fm) (q : M) : M :=
  impS (num premise.code) (negS (allS (num 4) (allS (num 5)
    (allS (num 0) (allS (num 1) (impS (num guard.code) q))))))

theorem deny_with_code (p q : Fm) : (denyWith p q).code = denyFrom p q.code := rfl

def denyFm := denyWith head
def denyCode [Ops M] (q : M) := denyFrom head q

theorem deny_code (q : Fm) : (denyFm q).code = denyCode q.code := rfl

/-- Repackage any checked proof, retaining the choice and I3 assumptions
inside the formula and using no extra rule in the pure tape. -/
theorem deny {D : Presentation} {d} (p : D.Proves d) :
    TheoremAt plain (denyCode (edge D).code) := by
  rw [← deny_code]
  apply completeness
  intro X r U s
  change Holds r s head → ¬ Holds r s
    (.all 4 (.all 5 (.all 0 (.all 1 (.imp guard (edge D))))))
  intro a test
  obtain ⟨ac,i3,w,f⟩ := head_true.mp a
  apply (check_in_pure p U ac i3).2
  refine ⟨_,_,w,f,?_⟩
  intro i li
  obtain ⟨j,next⟩ := F1PA.Sets.succ U i
  obtain ⟨x,l⟩ := f.1.get li
  obtain ⟨y,m⟩ := f.1.get (w.next U li next)
  let v := setAt (setAt (setAt (setAt s 4 i) 5 j) 0 x) 1 y
  have g : Guard r v := ⟨li,next,l,m⟩
  have e : Edge D r v := (edge_true D).mp (test i j x y (guard_true.mpr g))
  exact ⟨j,x,y,next,l,m,e⟩

end
end YarnI3.Universal
