import F1PA.SetSyntax

namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.A.Model (Ops IsPA num S add mul pow lt val sat)
open Laver.Arith (Term Form)
open LaverReflection (T Z N inc exZ ex₂ allZ eqZ memZ joinZ andS impS notZ natZ finiteZ addZ mulZ powZ)
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
variable {X M : Type} [Ops M] {r : X → X → Prop} {w l v j k p : X} {n : Nat}
variable {i a b c : T} {s : Nat → X} {x y z : X}

/-- Separate the existence of the internal arithmetic structure from
the actual assertion about Laver tables in Lemma 24.1. -/
def ArithmeticExist : Prop :=
  ∀ (X : Type) (r : X → X → Prop), PureZF r → ∀ w, Omega r w →
    ∃ (M : Type) (_ : Ops M) (_ : IsPA M), Nonempty (Presentation r w M)

def Lemma24 : Prop :=
  ∀ (X : Type) (r : X → X → Prop) (w l v j k p : X), Core r w l v j k p →
    ∀ (M : Type) [Ops M] [IsPA M] (A : Presentation r w M),
    Nonempty (Critical A.arithmetic l k p)

open Presentation (evalF)
open LTF.B.Fm (setAt)
def belowZ (m : T) := allZ fun b =>
  joinZ impS (natZ b) (joinZ impS (memZ b m) (evalF (fun _ => b) certificate))
def haltBody := belowZ (N 0) (N 1)
def upperMatrix := joinZ impS (extra .seg (N 0)) (belowZ (N 0))

theorem matrix_built : Syntax.Built (N 1) upperMatrix := by
  have h : Syntax.Var (N 1) (N 0) := ⟨by decide,rfl⟩
  apply Syntax.arrow ⟨_,view_HasSeg h⟩
  apply Syntax.all
  apply Syntax.arrow ⟨_,view_NatSet Syntax.top⟩
  apply Syntax.arrow ⟨_,View.mem Syntax.top h.wk⟩
  exact Syntax.formula certificate (fun _ => Syntax.top)

variable [IsPA M] (A : Presentation r w M)

omit [IsPA M] in
theorem view_conclusion (s : Nat → X) (m : X) :
    View r (N 1) (setAt s 0 m) upperMatrix
      (HasSeg r m → ∀ b, r (A.bar b) m → sat (Internal.push Internal.empty b) certificate) := by
  have h : Slot (N 1) (setAt s 0 m) (N 0) m := ⟨by decide,rfl⟩
  apply View.imp (view_HasSeg h)
  apply A.universal
  intro b
  apply View.imp (View.mem Slot.top h.wk)
  apply A.formula
  intro t
  cases t using Fin.cases with
  | zero => exact Slot.top
  | succ j => exact Fin.elim0 j

theorem below (D : Lemma24) {m : X} (hs : HasSeg r m) (b : M)
    (bm : r (A.bar b) m) : sat (Internal.push Internal.empty b) certificate := by
  obtain ⟨nm,_,w',l,v,j,k,p,C,no⟩ := hs
  have ww : w' = w := ext A.U fun x => (C.1 x).trans (A.omega x).symm
  subst w'
  obtain ⟨t,rfl⟩ := A.full m ((A.omega _).mpr nm)
  obtain ⟨G⟩ := D X r w l v j k p C M A
  have h := Critical.stops A.U C G ((A.order b t).mp bm) no
  have eq := LTF.A.Model.sat_iff (Internal.push Internal.empty b) Halt certificate
  exact (eq.mp (LTF.A.Model.sound certificate_pa (Internal.empty (M:=M)) b)).mp
    ((Machine.start b).mpr h)

/-- A single pure ZF proof, independent of the input integer. The exact
open conclusion quantifies over all internal x in the width m. -/
theorem fixed_upper (a : ArithmeticExist) (d : Lemma24) : ZF.PureConsequence haltBody := by
  obtain ⟨_,B,c,_⟩ := matrix_built
  refine ⟨.all 0 B,ixAll c,LTF.HUGE.Standard.completeness ?_⟩
  intro X r U s m
  obtain ⟨w,hw⟩ := omega_exists U m
  obtain ⟨T,ops,pa,⟨A⟩⟩ := a X r U w hw
  exact ((view_conclusion A s m).atForm c).mpr (fun hs b bm => below A d hs b bm)

theorem upper_lines (a : ArithmeticExist) (d : Lemma24) :
    Laver.Arith.PA (.all (ZF.consequenceLine haltBody)) :=
  ZF.consequence_pa (fixed_upper a d)

end
end F1PA.Sets

