import YarnI3.OrderMinimum
import YarnI3.SelfFormulas

/-! Compilation of the least-element definition of well-order. A proof in the original calculus exists exactly when it exists with this definition, uniformly in the choice of the I3 sentence. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Normal
open LTF.A.Model (Ops IsPA num S lt le)
variable {M I : Type} [Ops M] [IsPA M] {Γ : Scope I X}
  {w l v j a b x y z k d u f : X} {A : F1PA.Sets.Presentation r w M} {i : M}

open LaverReflection (allZ exZ memZ notZ joinZ impS andS)
local infixr:40 " ⋏ " => joinZ andS
local infixr:30 " ⟹ " => joinZ impS
variable {ι : T} {ρ : Nat → X} (D : YarnI3.Presentation)

def leastZ := allZ fun d =>
  (allZ fun x => memZ x d ⟹ D.domZ x) ⟹ (exZ fun x => memZ x d) ⟹
  exZ fun y => memZ y d ⋏ (allZ fun z => memZ z d ⟹ notZ (D.lessZ z y))

theorem view_least : View r ι ρ (leastZ D) (Absoluteness.Minimum D r) := by
  apply View.all; intro d
  apply View.imp
  · apply View.all; intro x
    exact (View.mem Slot.top Slot.top.wk).imp (D.view_dom Slot.top)
  apply View.imp
  · apply View.ex; intro x
    exact View.mem Slot.top Slot.top.wk
  apply View.ex; intro y
  apply View.both (View.mem Slot.top Slot.top.wk)
  apply View.all; intro z
  exact (View.mem Slot.top Slot.top.wk.wk).imp (D.view_less Slot.top Slot.top.wk).neg

def leastWO := D.linearZ ⋏ leastZ D

theorem view_leastWO (U : PureZF r) : View r ι ρ (leastWO D) (D.WellOrderedIn r) :=
  (D.view_linear.both (view_least D)).changeProp (Absoluteness.well_iff U).symm

theorem built_leastWO : Syntax.Built ι (leastWO D) :=
  Syntax.both ⟨_,D.view_linear⟩ ⟨_,view_least D⟩

namespace Convention
variable (C : Convention)

def withLeast (C : Convention) (D : YarnI3.Presentation) :=
  choiceZ ⟹ C.statement ⟹ leastWO D
def leastCode (C : Convention) (D : YarnI3.Presentation) := ix (C.withLeast D (N 0))
def HasProof (C : Convention) (D : YarnI3.Presentation) :=
  ∃ d, Prf .zf d (C.leastCode D) = true

theorem built_withLeast : Syntax.Built (N 0) (C.withLeast D) :=
  Syntax.arrow ⟨_,view_choice⟩ (Syntax.arrow C.built (built_leastWO D))

theorem view_withLeast (U : PureZF r) : View r (N 0) ρ (C.withLeast D)
    (ChoiceIn r → I3 r → D.WellOrderedIn r) :=
  View.imp view_choice (View.imp (C.valid U ρ) (view_leastWO D U))

theorem proof_iff : C.HasProof D ↔ Plain.Consequence D := by
  obtain ⟨_,p,c,_⟩ := C.built_withLeast D
  unfold HasProof leastCode
  rw [← c,Hilbert.complete]
  constructor
  · intro h X A
    exact ((C.view_withLeast D (ρ:=fun _ => A.w) A.U).atForm c).mp (h _ _ A.U _)
  intro h X r U s
  obtain ⟨w,o⟩ := omega_exists U (s 0)
  exact ((C.view_withLeast D (ρ:=s) U).atForm c).mpr (h (X:=X) ⟨r,w,U,o⟩)

theorem proof_iff_descent : C.HasProof D ↔ C.Proved D :=
  (C.proof_iff D).trans (C.proved_iff D).symm

end Convention

end Normal

end
end YarnI3
