import YarnBridge.Normalized
import YarnI3.StableYarn

/-! Comparison in the conventions of the manuscripts, using the zero-based Laver actions and the cofinal internal critical sequence. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open YarnI3.Dyadic YarnI3.Normal

def ManuscriptTarget : Prop :=
  ∃ (D : Tower) (_ : StableRows D) (wf : WellFounded D.lt)
    (S : Plain.LogicalSound cofinal.Proved), Plain.ordinal S < sequenceOrdinal D wf

theorem strict_of_stable {D : Tower} (p : StableRows D) (wf : WellFounded D.lt) :
    ∃ S : Plain.LogicalSound cofinal.Proved, Plain.ordinal S < sequenceOrdinal D wf := by
  have H := p.periods
  have eq := p.unique (stable_rows H)
  subst D
  exact ⟨_,cofinal_strict wf⟩

theorem manuscript_iff : ManuscriptTarget ↔ Target := by
  constructor
  · rintro ⟨D,p,wf,_⟩
    have H := p.periods
    have eq := p.unique (stable_rows H)
    subst D
    exact target_iff.mpr ⟨H,wf⟩
  rintro ⟨H,wf,_,_⟩
  exact ⟨_,stable_rows H,wf,_,cofinal_strict wf⟩

theorem manuscript_iff_sound : ManuscriptTarget ↔ Traces.Reliable :=
  manuscript_iff.trans target_iff_trace_sound

theorem manuscript (R : Traces.Reliable) :
    Laver.LT ∧ ∃ (D : Tower) (_ : StableRows D) (wf : WellFounded D.lt)
      (S : Plain.LogicalSound cofinal.Proved) (B : SegmentTheory.Reliable),
      Plain.ordinal S < sequenceOrdinal D wf ∧ sequenceOrdinal D wf = Traces.PTO₁ R ∧
      Traces.PTO₁ R = SegmentTheory.PTOseg B := by
  obtain ⟨H,wf,S,p,q⟩ := cofinal_comparison R
  let B := SegmentTheory.reliable_of_wf wf
  exact ⟨periods_iff_LT.mp H,_,stable_rows H,wf,S,B,p,q,(SegmentTheory.equals_trace B R).symm⟩

theorem v30_comparison (U : F1.Finite.Family.Unbounded) (wf : WellFounded (fromTerms U).lt) :
    ∃ S : Plain.LogicalSound cofinal.Proved,
      Plain.ordinal S < sequenceOrdinal (fromTerms U) wf :=
  strict_of_stable (terms_stable U) wf

end
end YarnBridge
