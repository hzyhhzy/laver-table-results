import YarnI3.PlainBound
import YarnI3.ArrayReading

/-! A single standard sentence may serve as the premise for an entire class of orders, even if the associated proof codes have no common bound. -/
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
structure Sentence where
  text : Z
  built : ∀ {i : T}, Syntax.Built i text
  test : ∀ {X : Type}, World X → Prop
  meaning : ∀ {X : Type} (A : World X) (s : Nat → X) {i : T}, View A.rel i s text (test A)

namespace Sentence
open LaverReflection (joinZ andS omegaZ maps)
local infixr:40 " ⋏ " => joinZ andS
variable (P : Sentence)

theorem transfer (A : World X) (B : World Y) (f : SemanticMap A.rel B.rel) :
    P.test A ↔ P.test B :=
  f.by_template (i:=N 0) (P.meaning A (fun _ => A.w)) (P.meaning B _)

def setup := P.text ⋏ omegaZ (N 2) ⋏ maps (N 3) (N 2) (N 2)

theorem aux {s : Nat → X} :
    View r (N 6) s (omegaZ (N 2) ⋏ maps (N 3) (N 2) (N 2))
      (Omega r (s 2) ∧ Maps r (s 3) (s 2) (s 2)) :=
  (view_Omega ⟨by decide,rfl⟩).both
    (view_Maps ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)

theorem header_exists : ∃ p : Fm, p.code = ix (P.setup (N 6)) := by
  have h : Syntax.Built (N 6) P.setup := Syntax.both P.built ⟨_,aux⟩
  obtain ⟨_,p,c,_⟩ := h
  exact ⟨p,c⟩

def header := P.header_exists.choose

theorem read (A : World X) (s : Nat → X) : Holds A.rel s P.header ↔
    P.test A ∧ Omega A.rel (s 2) ∧ Maps A.rel (s 3) (s 2) (s 2) :=
  ((P.meaning A s).both aux).atForm P.header_exists.choose_spec

def Implies (D : YarnI3.Presentation) :=
  ∀ {X : Type} (A : World X), P.test A → D.WellOrderedIn A.rel

theorem denial {D : YarnI3.Presentation} (p : P.Implies D) :
    TheoremAt plain (denyFrom P.header (edge D).code) := by
  rw [← deny_with_code]
  apply LTF.HUGE.Standard.completeness
  intro X r U s
  change Holds r s P.header → ¬ Holds r s
    (.all 4 (.all 5 (.all 0 (.all 1 (.imp guard (edge D))))))
  intro a test
  obtain ⟨o,v⟩ := omega_exists U (s 2)
  let A : World X := ⟨r,o,U,v⟩
  obtain ⟨h,w,f⟩ := (P.read A s).mp a
  apply (p A h).2
  refine ⟨_,_,w,f,?_⟩
  intro i li
  obtain ⟨j,next⟩ := F1PA.Sets.succ U i
  obtain ⟨x,l⟩ := f.1.get li
  obtain ⟨y,m⟩ := f.1.get (w.next U li next)
  let v := setAt (setAt (setAt (setAt s 4 i) 5 j) 0 x) 1 y
  have g : Guard r v := ⟨li,next,l,m⟩
  have e : Edge D r v := (edge_true D).mp (test i j x y (guard_true.mpr g))
  exact ⟨j,x,y,next,l,m,e⟩

end Sentence

end
end YarnI3
