import YarnI3.Comparison
import YarnI3.UpperSerial
import F1PA.SetSyntax

/-! The standard-numeral fragment of the segment theory. A numeral is bound outside the segment sentence. Proofs here use v30's pure ZF calculus, with no axiom of choice in the object theory. -/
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

namespace SegmentTheory

def instanceZ (m : Nat) : Z := exZ fun t =>
  joinZ andS (finiteZ m t) (F1PA.extra .seg t)

def HoldsAt (A : World X) (m : Nat) := HasSeg A.rel (num m : A.NatIn).val

theorem view_instance (A : World X) (m : Nat) {i : T} {s : Nat → X} :
    View A.rel i s (instanceZ m) (HoldsAt A m) := by
  have h : View A.rel i s (instanceZ m)
      (∃ t, t = (num m : A.NatIn).val ∧ HasSeg A.rel t) := by
    apply View.ex
    intro t
    exact (A.presentation.literal m Slot.top).both (view_HasSeg Slot.top)
  exact h.changeProp (by simp [HoldsAt])

theorem built (m : Nat) {i : T} : Syntax.Built i (instanceZ m) := by
  apply Syntax.ex
  exact Syntax.both (Syntax.finite m Syntax.top) ⟨_,view_HasSeg Syntax.top⟩

def withAxioms : List Nat → Z → Z
  | [], q => q
  | n::ns,q => joinZ impS (instanceZ n) (withAxioms ns q)

def Proves (D : YarnI3.Presentation) :=
  ∃ ns : List Nat, (∀ i ∈ ns, 0 < i) ∧
    TheoremAt plain (ix (withAxioms ns D.woZ (N 0)))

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

theorem prove (D : YarnI3.Presentation) (ns : List Nat) (pos : ∀ i ∈ ns, 0 < i)
    (valid : ∀ {X : Type} (A : World X), (∀ m ∈ ns, HoldsAt A m) → D.WellOrderedIn A.rel) :
    Proves D := by
  obtain ⟨_,a,c,_⟩ := axioms_built D ns (i:=N 0)
  refine ⟨ns,pos,?_⟩
  rw [← c]
  apply LTF.HUGE.Standard.completeness
  intro X r U s
  obtain ⟨w,t⟩ := omega_exists U (s 0)
  let A : World X := ⟨r,w,U,t⟩
  exact ((view_axioms A (s:=s) D ns).atForm c).mpr (valid A)

theorem single (D : YarnI3.Presentation) {m : Nat} (pos : 0 < m)
    (valid : ∀ {X : Type} (A : World X), HoldsAt A m → D.WellOrderedIn A.rel) :
    Proves D :=
  prove D [m] (by simp [pos]) fun A h => valid A (h m (by simp))

end SegmentTheory

end
end YarnI3
