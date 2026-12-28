import YarnI3.FixedSentence
import YarnI3.TapeCompleteness
import YarnI3.Models

/-! A conventional numerical code for ZF plus one extra sentence. Equivalence with validity in all models is proved with the same proof checker as the I3 comparison. -/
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

open LTF.HUGE.Rows (TheoremAt plain)
open LTF.A.Model (S)
open YarnI3.Universal YarnI3.Dyadic
open scoped LTF.HUGE.Finite F1PA.Sets.World
attribute [local instance] World.pa
namespace Sentence
open LaverReflection (joinZ impS andS)
variable (P : Sentence)

def target (D : YarnI3.Presentation) := joinZ impS P.text D.woZ
def code (D : YarnI3.Presentation) := ix (P.target D (N 0))
def Proves (D : YarnI3.Presentation) := ∃ d, Prf .zf d (P.code D) = true
def Reliable := Plain.LogicalSound P.Proves
def ordinal (h : P.Reliable) := Plain.ordinal (Q:=P.Proves) h

theorem code_iff (D : YarnI3.Presentation) : P.Proves D ↔ P.Implies D := by
  have z : Syntax.Built (N 0) (P.target D) := Syntax.arrow P.built ⟨_,D.view_wo⟩
  obtain ⟨_,q,c,_⟩ := z
  unfold Proves code
  rw [← c,Hilbert.complete]
  constructor
  · intro p X A h
    have t := P.meaning A (fun _ => A.w) (i:=N 0)
    exact ((t.imp D.view_wo).atForm c).mp (p _ _ A.U _) h
  intro h X r U s
  obtain ⟨w,W⟩ := omega_exists U (s 0)
  let A : World X := ⟨r,w,U,W⟩
  exact (((P.meaning A s (i:=N 0)).imp D.view_wo).atForm c).mpr (h A)

theorem model (A : World X) (wf : Absoluteness.CorrectOrdinals A.rel) (h : P.test A) :
    P.Reliable :=
  fun D p => Absoluteness.sound A wf ((P.code_iff D).mp p A h)

def both (Q : Sentence) : Sentence where
  text := joinZ andS P.text Q.text
  built := Syntax.both P.built Q.built
  test A := P.test A ∧ Q.test A
  meaning A s := (P.meaning A s).both (Q.meaning A s)

end Sentence

end
end YarnI3
