import YarnI3.Primitive
import F1PA.SetSchemes

/-! Compile primitive recursion into pure membership using an actual graph
on the successor of the iteration count in the object universe. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard.Template
open LaverReflection (T Z eqZ memZ allZ exZ ex₃ onSet joinZ andS impS
  functionOn emptyZ succZ atZ inc)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

local infixr:40 " ⋏ " => joinZ andS
local infixr:30 " ⟹ " => joinZ impS
variable {X : Type} {r : X → X → Prop} {n : Nat} {i : T} {s : Nat → X}

def Iterate (r : X → X → Prop) (base : X → Prop) (step : X → X → X → Prop) (m y : X) :=
  ∃ d f o, Succ r m d ∧ Fn r f d ∧ F1PA.Sets.Empty r o ∧
    (∃ z, base z ∧ At r f o z) ∧ At r f m y ∧
    ∀ j, r j m → ∃ k a b, Succ r j k ∧ At r f j a ∧ At r f k b ∧ step j a b

def iterZ (base : T → Z) (step : T → T → T → Z) (m y : T) :=
  ex₃ fun d f o => succZ m d ⋏ functionOn f d ⋏ emptyZ o ⋏
    (exZ fun z => base z ⋏ atZ f o z) ⋏ atZ f m y ⋏
    (onSet m fun j => ex₃ fun k a b =>
      succZ j k ⋏ atZ f j a ⋏ atZ f k b ⋏ step j a b)

namespace PR
def Graph (r : X → X → Prop) : {n : Nat} → PR n → (Fin n → X) → X → Prop
  | _, .zero, _, y => F1PA.Sets.Empty r y
  | _, .arg j, x, y => x j = y
  | _, .succ p, x, y => ∃ z, p.Graph r x z ∧ Succ r z y
  | _, .loop a z f, x, y =>
      ∃ m, a.Graph r x m ∧ Iterate r (z.Graph r x)
        (fun j b => f.Graph r (cons j (cons b x))) m y

def formula : {n : Nat} → PR n → (Fin n → T) → T → Z
  | _, .zero, _, y => emptyZ y
  | _, .arg j, x, y => eqZ (x j) y
  | _, .succ p, x, y => exZ fun z => p.formula x z ⋏ succZ z y
  | _, .loop a z f, x, y =>
      exZ fun m => a.formula x m ⋏ iterZ (z.formula x)
        (fun j b => f.formula (cons j (cons b x))) m y

theorem view (p : PR n) {tx : Fin n → T} {x : Fin n → X} {ty : T} {y : X}
    (hx : ∀ j, Slot i s (tx j) (x j)) (hy : Slot i s ty y) :
    View r i s (p.formula tx ty) (p.Graph r x y) := by
  induction p generalizing i s ty y with
  | zero => exact view_Empty hy
  | arg j => exact View.eq (hx j) hy
  | succ p ih =>
    rw [formula,Graph]
    apply View.ex
    intro z
    exact View.both (ih (fun j => (hx j).wk) Slot.top) (view_Succ Slot.top hy.wk)
  | loop a z f ha hz hf =>
    rw [formula,Graph]
    apply View.ex
    intro m
    apply View.both (ha (fun j => (hx j).wk) Slot.top)
    unfold iterZ Iterate
    apply View.ex
    intro d
    apply View.ex
    intro g
    apply View.ex
    intro o
    apply View.both (view_Succ Slot.top.wk.wk.wk Slot.top.wk.wk)
    apply View.both (view_Fn Slot.top.wk Slot.top.wk.wk)
    apply View.both (view_Empty Slot.top)
    apply View.both
    · apply View.ex
      intro v
      exact View.both (hz (fun j => (hx j).wk.wk.wk.wk.wk) Slot.top)
        (view_At Slot.top.wk.wk Slot.top.wk Slot.top)
    apply View.both (view_At Slot.top.wk Slot.top.wk.wk.wk hy.wk.wk.wk.wk)
    apply View.all
    intro j
    apply View.imp (View.mem Slot.top Slot.top.wk.wk.wk.wk)
    apply View.ex
    intro k
    apply View.ex
    intro u
    apply View.ex
    intro v
    apply View.both (view_Succ Slot.top.wk.wk.wk Slot.top.wk.wk)
    apply View.both (view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk)
    apply View.both (view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk Slot.top)
    apply hf _ Slot.top
    intro q
    cases q using Fin.cases with
    | zero => exact Slot.top.wk.wk.wk
    | succ q =>
      cases q using Fin.cases with
      | zero => exact Slot.top.wk
      | succ q => exact (hx q).wk.wk.wk.wk.wk.wk.wk.wk

def Accepts (p : PR n) (r : X → X → Prop) (x : Fin n → X) :=
  ∃ y, F1PA.Sets.Empty r y ∧ p.Graph r x y

def acceptsZ (p : PR n) (x : Fin n → T) : Z := exZ fun y => emptyZ y ⋏ p.formula x y

theorem view_accept (p : PR n) {tx : Fin n → T} {x : Fin n → X}
    (hx : ∀ j, Slot i s (tx j) (x j)) :
    View r i s (p.acceptsZ tx) (p.Accepts r x) := by
  apply View.ex
  intro y
  exact View.both (view_Empty Slot.top) (p.view (fun j => (hx j).wk) Slot.top)

end PR
end
end YarnI3
