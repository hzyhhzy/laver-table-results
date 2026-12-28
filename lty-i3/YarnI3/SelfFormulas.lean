import YarnI3.SelfRestriction
import YarnI3.TapeCompleteness

/-! Formalize both conventions in the same language of pure membership. Equivalence here includes unbounded quantification over formulas inside each universe. -/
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

open LaverReflection (exZ ex₂ ex₃ inSet atZ omegaZ limitZ memZ level elementary notZ
  joinZ impS andS)
local infixr:40 " ⋏ " => joinZ andS
local infixr:30 " ⟹ " => joinZ impS
variable {ι : T} {ρ : Nat → X}

def cofinalZ : Z := ex₃ fun w l v => ex₂ fun j k =>
  omegaZ w ⋏ limitZ l ⋏ memZ w l ⋏ level l v ⋏ elementary j v v ⋏ F1PA.orbit w l j k

def nontrivialZ : Z := ex₃ fun l v j =>
  limitZ l ⋏ level l v ⋏ elementary j v v ⋏ inSet v fun x => notZ (atZ j x x)

theorem view_cofinal : View r ι ρ cofinalZ (CofinalI3 r) := by
  apply View.ex; intro w
  apply View.ex; intro l
  apply View.ex; intro v
  apply View.ex; intro j
  apply View.ex; intro k
  apply View.both (view_Omega Slot.top.wk.wk.wk.wk)
  apply View.both (view_Limit Slot.top.wk.wk.wk)
  apply View.both (View.mem Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk)
  apply View.both (view_Level Slot.top.wk.wk.wk Slot.top.wk.wk)
  apply View.both (view_Elem Slot.top.wk Slot.top.wk.wk Slot.top.wk.wk)
  exact view_Orbit Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk Slot.top

theorem view_nontrivial : View r ι ρ nontrivialZ (NontrivialI3 r) := by
  apply View.ex; intro l
  apply View.ex; intro v
  apply View.ex; intro j
  apply View.both (view_Limit Slot.top.wk.wk)
  apply View.both (view_Level Slot.top.wk.wk Slot.top.wk)
  apply View.both (view_Elem Slot.top Slot.top.wk Slot.top.wk)
  apply View.ex; intro x
  exact View.both (View.mem Slot.top Slot.top.wk.wk) (view_At Slot.top.wk Slot.top Slot.top).neg

/-- A convention for the extra axiom. Its semantic equivalence is required only in ZF universes. -/
structure Convention where
  statement : Z
  built : Syntax.Built (N 0) statement
  valid : ∀ {X : Type} {r : X → X → Prop} (_U : PureZF r) (s : Nat → X),
    View r (N 0) s statement (I3 r)

def cofinal : Convention :=
  ⟨cofinalZ,⟨_,view_cofinal⟩,fun U _ => view_cofinal.changeProp (cofinal_iff U)⟩

def nontrivial : Convention :=
  ⟨nontrivialZ,⟨_,view_nontrivial⟩,fun U _ => view_nontrivial.changeProp (nontrivial_iff U)⟩

def original : Convention := ⟨i3Z,⟨_,view_i3⟩,fun _ _ => view_i3⟩

namespace Convention
variable (C : Convention) (D : YarnI3.Presentation)

def target := choiceZ ⟹ C.statement ⟹ D.woZ
def code := ix (C.target D (N 0))
def Proved := ∃ d, Prf .zf d (C.code D) = true

theorem built_target : Syntax.Built (N 0) (C.target D) :=
  Syntax.arrow ⟨_,view_choice⟩ (Syntax.arrow C.built ⟨_,D.view_wo⟩)

theorem view_target (U : PureZF r) : View r (N 0) ρ (C.target D)
    (ChoiceIn r → I3 r → D.WellOrderedIn r) :=
  View.imp view_choice (View.imp (C.valid U ρ) D.view_wo)

theorem proved_iff : C.Proved D ↔ Plain.Consequence D := by
  obtain ⟨_,p,c,_⟩ := C.built_target D
  unfold Proved code
  rw [← c,Hilbert.complete]
  constructor
  · intro h X A
    exact ((C.view_target D (ρ:=fun _ => A.w) A.U).atForm c).mp (h _ _ A.U _)
  intro h X r U s
  obtain ⟨w,o⟩ := omega_exists U (s 0)
  exact ((C.view_target D (ρ:=s) U).atForm c).mpr (h (X:=X) ⟨r,w,U,o⟩)

theorem same : C.Proved D ↔ ∃ d, D.Proves d :=
  (C.proved_iff D).trans (Hilbert.consequence_iff D).symm

theorem sound (S : Sound) : Plain.LogicalSound C.Proved :=
  fun D e => Hilbert.sound_iff.mp S D ((C.proved_iff D).mp e)

theorem equal_PTO (S : Sound) (R : Plain.LogicalSound C.Proved) :
    Plain.ordinal R = PTO S :=
  (Plain.equal_ordinal R (Hilbert.sound_iff.mp S) C.proved_iff).trans
    (Hilbert.PTO_eq_logical S _).symm

end Convention

end Normal

end
end YarnI3
