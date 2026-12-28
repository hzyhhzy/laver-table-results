import YarnI3.PRGraph

/-!
The theory in the comparison. The proof checker is the upstream Hilbert
checker in pure ZF mode. AC and I3 are the two antecedents of its conclusion.
All quantification over syntax inside the rank-embedding formula is internal.
-/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard.Template
open LaverReflection (T Z N eqZ memZ allZ all₂ all₃ exZ ex₂ ex₃ onSet inSet joinZ
  andS orS impS notZ functionOn emptyZ succZ atZ maps natZ omegaZ limitZ level elementary)
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 2500000

local infixr:40 " ⋏ " => joinZ andS
local infixr:35 " ⋎ " => joinZ orS
local infixr:30 " ⟹ " => joinZ impS

variable {X : Type} {r : X → X → Prop} {i : T} {s : Nat → X}

def ChoiceIn (r : X → X → Prop) : Prop :=
  ∀ A, (∀ a, r a A → ∃ y, r y a) →
    ∃ f, Fn r f A ∧ ∀ a, r a A → ∃ y, r y a ∧ At r f a y

def choiceZ : Z :=
  allZ fun A => (onSet A fun a => exZ fun y => memZ y a) ⟹
    (exZ fun f => functionOn f A ⋏ (onSet A fun a => inSet a fun y => atZ f a y))

theorem view_choice : View r i s choiceZ (ChoiceIn r) := by
  apply View.all
  intro A
  apply View.imp
  · apply View.all
    intro a
    apply View.imp (View.mem Slot.top Slot.top.wk)
    apply View.ex
    intro y
    exact View.mem Slot.top Slot.top.wk
  apply View.ex
  intro f
  apply View.both (view_Fn Slot.top Slot.top.wk)
  apply View.all
  intro a
  apply View.imp (View.mem Slot.top Slot.top.wk.wk)
  apply View.ex
  intro y
  exact View.both (View.mem Slot.top Slot.top.wk) (view_At Slot.top.wk.wk Slot.top.wk Slot.top)

/-- A limit rank above omega, a set-coded elementary self-embedding,
and a moved ordinal below the height. No iterability axiom is included. -/
def I3 (r : X → X → Prop) : Prop :=
  ∃ w l v j, Omega r w ∧ Limit r l ∧ r w l ∧ Level r l v ∧
    Elem r j v v ∧ ∃ a, r a l ∧ ¬ At r j a a

def i3Z : Z :=
  ex₃ fun w l v => exZ fun j => omegaZ w ⋏ limitZ l ⋏ memZ w l ⋏ level l v ⋏
    elementary j v v ⋏ (inSet l fun a => notZ (atZ j a a))

theorem view_i3 : View r i s i3Z (I3 r) := by
  apply View.ex
  intro w
  apply View.ex
  intro l
  apply View.ex
  intro v
  apply View.ex
  intro j
  apply View.both (view_Omega Slot.top.wk.wk.wk)
  apply View.both (view_Limit Slot.top.wk.wk)
  apply View.both (View.mem Slot.top.wk.wk.wk Slot.top.wk.wk)
  apply View.both (view_Level Slot.top.wk.wk Slot.top.wk)
  apply View.both (view_Elem Slot.top Slot.top.wk Slot.top.wk)
  apply View.ex
  intro a
  exact View.both (View.mem Slot.top Slot.top.wk.wk.wk) (view_At Slot.top.wk Slot.top Slot.top).neg

theorem i3_of_core {w l v j k p : X} (c : Core r w l v j k p) : I3 r := by
  obtain ⟨W,L,h,V,E,orbit,_⟩ := c
  obtain ⟨maps,⟨o,a,_,oa,_,moved,_⟩,_⟩ := orbit
  exact ⟨w,l,v,j,W,L,h,V,E,a,maps.2 o a oa,moved⟩

theorem i3_of_segment {m : X} (h : HasSeg r m) : I3 r := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := h
  exact i3_of_core c

namespace Presentation
variable (D : Presentation)

def Dom (r : X → X → Prop) (x : X) : Prop :=
  NatSet r x ∧ D.domain.Accepts r (cons x Fin.elim0)
def Less (r : X → X → Prop) (x y : X) : Prop :=
  D.compare.Accepts r (cons x (cons y Fin.elim0))

def domZ (x : T) := natZ x ⋏ D.domain.acceptsZ (cons x Fin.elim0)
def lessZ (x y : T) := D.compare.acceptsZ (cons x (cons y Fin.elim0))

theorem view_dom {a : T} {x : X} (h : Slot i s a x) :
    View r i s (D.domZ a) (D.Dom r x) := by
  apply View.both (view_NatSet h)
  apply PR.view_accept
  intro j
  cases j using Fin.cases with
  | zero => exact h
  | succ k => exact Fin.elim0 k

theorem view_less {a b : T} {x y : X} (h : Slot i s a x) (k : Slot i s b y) :
    View r i s (D.lessZ a b) (D.Less r x y) := by
  apply PR.view_accept
  intro j
  cases j using Fin.cases with
  | zero => exact h
  | succ j =>
    cases j using Fin.cases with
    | zero => exact k
    | succ j => exact Fin.elim0 j

def LinearIn (r : X → X → Prop) :=
  (∀ x, D.Dom r x → ¬ D.Less r x x) ∧
  (∀ x y, D.Dom r x → D.Dom r y → D.Less r x y ∨ x = y ∨ D.Less r y x) ∧
  (∀ x y z, D.Dom r x → D.Dom r y → D.Dom r z →
    D.Less r x y → D.Less r y z → D.Less r x z)

def linearZ :=
  (allZ fun x => D.domZ x ⟹ notZ (D.lessZ x x)) ⋏
  (all₂ fun x y => D.domZ x ⟹ D.domZ y ⟹ D.lessZ x y ⋎ eqZ x y ⋎ D.lessZ y x) ⋏
  (all₃ fun x y z => D.domZ x ⟹ D.domZ y ⟹ D.domZ z ⟹
    D.lessZ x y ⟹ D.lessZ y z ⟹ D.lessZ x z)

theorem view_linear : View r i s D.linearZ (D.LinearIn r) := by
  apply View.both
  · apply View.all
    intro x
    exact (D.view_dom Slot.top).imp (D.view_less Slot.top Slot.top).neg
  apply View.both
  · apply View.all
    intro x
    apply View.all
    intro y
    apply View.imp (D.view_dom Slot.top.wk)
    apply View.imp (D.view_dom Slot.top)
    exact (D.view_less Slot.top.wk Slot.top).either
      ((View.eq Slot.top.wk Slot.top).either (D.view_less Slot.top Slot.top.wk))
  apply View.all
  intro x
  apply View.all
  intro y
  apply View.all
  intro z
  apply View.imp (D.view_dom Slot.top.wk.wk)
  apply View.imp (D.view_dom Slot.top.wk)
  apply View.imp (D.view_dom Slot.top)
  apply View.imp (D.view_less Slot.top.wk.wk Slot.top.wk)
  apply View.imp (D.view_less Slot.top.wk Slot.top)
  exact D.view_less Slot.top.wk.wk Slot.top

def DescentIn (r : X → X → Prop) (w f : X) :=
  Maps r f w w ∧ ∀ j, r j w → ∃ k x y,
    Succ r j k ∧ At r f j x ∧ At r f k y ∧ D.Dom r x ∧ D.Dom r y ∧ D.Less r y x

def descentZ (w f : T) :=
  maps f w w ⋏ (onSet w fun j => ex₃ fun k x y =>
    succZ j k ⋏ atZ f j x ⋏ atZ f k y ⋏ D.domZ x ⋏ D.domZ y ⋏ D.lessZ y x)

theorem view_descent {tw tf : T} {w f : X} (hw : Slot i s tw w) (hf : Slot i s tf f) :
    View r i s (D.descentZ tw tf) (D.DescentIn r w f) := by
  apply View.both (view_Maps hf hw hw)
  apply View.all
  intro j
  apply View.imp (View.mem Slot.top hw.wk)
  apply View.ex
  intro k
  apply View.ex
  intro x
  apply View.ex
  intro y
  apply View.both (view_Succ Slot.top.wk.wk.wk Slot.top.wk.wk)
  apply View.both (view_At hf.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk)
  apply View.both (view_At hf.wk.wk.wk.wk Slot.top.wk.wk Slot.top)
  apply View.both (D.view_dom Slot.top.wk)
  apply View.both (D.view_dom Slot.top)
  exact D.view_less Slot.top Slot.top.wk

def WellOrderedIn (r : X → X → Prop) :=
  D.LinearIn r ∧ ¬ ∃ w f, Omega r w ∧ D.DescentIn r w f

def woZ := D.linearZ ⋏ notZ (ex₂ fun w f => omegaZ w ⋏ D.descentZ w f)

theorem view_wo : View r i s D.woZ (D.WellOrderedIn r) := by
  apply View.both D.view_linear
  apply View.neg
  apply View.ex
  intro w
  apply View.ex
  intro f
  exact View.both (view_Omega Slot.top.wk) (D.view_descent Slot.top.wk Slot.top)

/-- Numeric target for the pure ZF checker, evaluated at binder depth zero. -/
def targetCode := ix ((choiceZ ⟹ i3Z ⟹ D.woZ) (N 0))

def Proves (d : Nat) : Prop := LTF.B.Prf .zf d D.targetCode = true

theorem decoded (s : Nat → X) (r : X → X → Prop) :
    ∃ a : LTF.B.Fm, a.code = D.targetCode ∧
      (a.Holds r s ↔ (ChoiceIn r → I3 r → D.WellOrderedIn r)) :=
  View.imp view_choice (View.imp view_i3 D.view_wo)

theorem proof_sound {d : Nat} (p : D.Proves d) (M : LTF.B.Satisfies r .zf)
    (ac : ChoiceIn r) (large : I3 r) : D.WellOrderedIn r := by
  let w := Classical.choose large
  obtain ⟨a,e,v⟩ := D.decoded (fun _ => w) r
  unfold Proves at p
  rw [← e] at p
  exact v.mp (LTF.B.prf_sound M p _) ac large

end Presentation
end
end YarnI3
