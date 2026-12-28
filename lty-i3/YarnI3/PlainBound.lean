import YarnI3.PlainTruth
import YarnI3.Growth

/-! A proof-system independent upper bound. It covers every PR presentation whose well-order assertion follows semantically in exactly the pure membership language. -/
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

namespace Plain
open F1PA.Reading
open LTF.HUGE.Standard (Valid TrueIn Proved)
open LTF.HUGE.Rows (TheoremAt plain)
open LTF.B.FromTape.Source (equal member negS impS allS)
open LTF.A.Model (num)
open scoped LTF.HUGE.Finite F1PA.Sets.World
attribute [local instance] World.pa

open YarnI3.Universal YarnI3.Dyadic

theorem denial {D : YarnI3.Presentation} (p : Consequence D) :
    TheoremAt plain (denyCode (edge D).code) := by
  rw [← deny_code]
  apply LTF.HUGE.Standard.completeness
  intro X r U s
  change Holds r s head → ¬ Holds r s
    (.all 4 (.all 5 (.all 0 (.all 1 (.imp guard (edge D))))))
  intro a test
  obtain ⟨ac,i3,w,f⟩ := head_true.mp a
  apply (p (X:=X) ⟨r,s 2,U,w⟩ ac i3).2
  refine ⟨_,_,w,f,?_⟩
  intro i li
  obtain ⟨j,next⟩ := F1PA.Sets.succ U i
  obtain ⟨x,l⟩ := f.1.get li
  obtain ⟨y,m⟩ := f.1.get (w.next U li next)
  let v := setAt (setAt (setAt (setAt s 4 i) 5 j) 0 x) 1 y
  have g : Guard r v := ⟨li,next,l,m⟩
  have e : Edge D r v := (edge_true D).mp (test i j x y (guard_true.mpr g))
  exact ⟨j,x,y,next,l,m,e⟩


def bundle (d : {D : YarnI3.Presentation // Consequence D}) : BoundProof :=
  ⟨d.val,denial d.property⟩

def LogicalSound (Q : YarnI3.Presentation → Prop) : Prop :=
  ∀ D, Q D → D.sound

def family {Q : YarnI3.Presentation → Prop} (R : LogicalSound Q)
    (d : {D : YarnI3.Presentation // Q D}) : WO :=
  d.val.order (R d.val d.property)

def ordinal {Q : YarnI3.Presentation → Prop} (R : LogicalSound Q) :=
  WO.typeOf (WO.sup (family R))

theorem compare {P Q : YarnI3.Presentation → Prop} (R : LogicalSound P)
    (S : LogicalSound Q) (h : ∀ D, P D → Q D) : ordinal R ≤ ordinal S :=
  WO.type_le.mpr (WO.sup_monotone (fun d => ⟨d.val,h d.val d.property⟩)
    (fun _ => WO.le_refl _))

theorem equal_ordinal {P Q : YarnI3.Presentation → Prop} (R : LogicalSound P)
    (S : LogicalSound Q) (h : ∀ D, P D ↔ Q D) : ordinal R = ordinal S :=
  WO.type_eq.mpr ⟨WO.type_le.mp (compare R S (fun D => (h D).mp)),
    WO.type_le.mp (compare S R (fun D => (h D).mpr))⟩

theorem le_logical (S : Sound) (R : LogicalSound Consequence) : PTO S ≤ ordinal R :=
  WO.type_le.mpr (WO.sup_monotone (fun d => ⟨d.D,from_checker d.valid⟩)
    (fun _ => WO.le_refl _))

variable {H : Periods} (wf : WellFounded (yarn H).lt) (no : ¬ Rich H)
include wf no

theorem reliable : LogicalSound Consequence := by
  intro D h
  obtain ⟨X,A,ac,i3⟩ := model_of_not_rich wf no
  exact ⟨Presentation.linear_standard A D (h A ac i3).1,
    well_of_not_rich wf no ⟨D,denial h⟩⟩

theorem strict (R : LogicalSound Consequence) : ordinal R < LTY H wf := by
  apply Classical.byContradiction
  intro bad
  apply no
  intro f h k n _
  apply (fast_iff ..).mpr
  apply Classical.byContradiction
  intro empty
  apply bad
  apply WO.type_lt.mpr
  apply WO.sup_lt_iff.mpr
  let s := time h k
  let b := c H (time h k + width h n)
  exact ⟨(yarn H).pt s b,fun d => (budget H h).bound_of_exclusion wf (family R d)
    (charge (bundle d) f) s b (fun a => empty ⟨bundle d,a⟩)⟩

end Plain

end
end YarnI3
