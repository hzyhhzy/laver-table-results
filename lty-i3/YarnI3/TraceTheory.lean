import YarnI3.TraceSentences
import YarnI3.PlainBound

/-! A finite numerical proof in ZF with finitely many trace instances. The index m names the positive width m+1, including the width-one instance at zero. -/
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

open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
open LaverReflection (finiteZ exZ joinZ andS impS)
open LTF.A.Model (num)
open LTF.HUGE.Rows (TheoremAt plain)

namespace Traces

def instanceZ (m : Nat) : Z := exZ fun t =>
  joinZ andS (finiteZ m t) (AxiomAtZ t)

theorem view_instance (A : World X) (m : Nat) {i : T} {s : Nat → X} :
    View A.rel i s (instanceZ m) (HoldsAt A m) := by
  have h : View A.rel i s (instanceZ m)
      (∃ t, t = (num m : A.NatIn).val ∧ AxiomAt A.rel t) := by
    apply View.ex
    intro t
    exact (A.presentation.literal m Slot.top).both (view_AxiomAt Slot.top)
  exact h.changeProp (by simp [HoldsAt])

theorem built (m : Nat) {i : T} : Syntax.Built i (instanceZ m) := by
  apply Syntax.ex
  exact Syntax.both (Syntax.finite m Syntax.top) ⟨_,view_AxiomAt Syntax.top⟩

def withAxioms : List Nat → Z → Z
  | [], q => q
  | n::ns,q => joinZ impS (instanceZ n) (withAxioms ns q)

def Proves (D : YarnI3.Presentation) :=
  ∃ ns : List Nat, TheoremAt plain (ix (withAxioms ns D.woZ (N 0)))

def Reliable : Prop := ∀ D : YarnI3.Presentation, Proves D → D.sound

theorem view_axioms (A : World X) {s : Nat → X} {i : T}
    (D : YarnI3.Presentation) (ns : List Nat) : View A.rel i s (withAxioms ns D.woZ)
      ((∀ m ∈ ns, HoldsAt A m) → D.WellOrderedIn A.rel) := by
  induction ns with
  | nil => exact D.view_wo.changeProp (by simp)
  | cons n ns ih =>
    apply ((view_instance A n).imp ih).changeProp
    simp only [List.forall_mem_cons,and_imp]

theorem axioms_built (D : YarnI3.Presentation) (ns : List Nat) {i : T} :
    Syntax.Built i (withAxioms ns D.woZ) := by
  induction ns with
  | nil => exact ⟨_,D.view_wo⟩
  | cons n ns ih => exact Syntax.arrow (built n) ih

def Entails (D : YarnI3.Presentation) (ns : List Nat) :=
  ∀ {X : Type} (A : World X), (∀ m ∈ ns, HoldsAt A m) → D.WellOrderedIn A.rel

theorem entails (D : YarnI3.Presentation) (ns : List Nat) :
    TheoremAt plain (ix (withAxioms ns D.woZ (N 0))) ↔ Entails D ns := by
  obtain ⟨p,a,c,_⟩ := axioms_built D ns (i:=N 0)
  rw [← c]
  constructor
  · intro h X A s
    exact ((view_axioms A (s:=fun _ => A.w) D ns).atForm c).mp
      (Plain.sound h _ _ A.U _) s
  intro h
  apply LTF.HUGE.Standard.completeness
  intro X r U s
  obtain ⟨w,t⟩ := omega_exists U (s 0)
  let A : World X := ⟨r,w,U,t⟩
  exact ((view_axioms A (s:=s) D ns).atForm c).mpr (h A)

theorem proves_iff (D : YarnI3.Presentation) :
    Proves D ↔
      ∃ ns : List Nat, Entails D ns := by
  unfold Proves
  simp only [entails]

theorem single (D : YarnI3.Presentation) (k : Nat)
    (valid : ∀ {X : Type} (A : World X), HoldsAt A k → D.WellOrderedIn A.rel) :
    Proves D :=
  ⟨[k],(entails D [k]).mpr fun A h => valid A (h k (by simp))⟩

open YarnI3.Bounded

theorem search_proved (k : Nat) : Proves (searchOrder k) :=
  single _ (k+1) fun A s => search_valid A k s

theorem words_proved (k : Nat) : Proves (KB.wordOrder (k+1)) :=
  single _ k fun A s => word_valid A k s

theorem tests (R : Reliable) : Tests :=
  ⟨fun k => R _ (search_proved k),fun k => R _ (words_proved k)⟩

theorem existence (R : Reliable) : ∃ H : Dyadic.Periods, WellFounded (Dyadic.yarn H).lt :=
  (tests R).existence

end Traces

end
end YarnI3
