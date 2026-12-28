import YarnI3.WideTraceModel
import YarnI3.FixedSound
import YarnI3.KBSound

/-! Equality of the first yarn order type with the proof-theoretic ordinal of the first trace-chain theory. The soundness assumption is equivalent to the existence of the well-ordered yarn. -/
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

namespace Traces
open YarnI3.Dyadic
variable {H : Periods}

theorem admitted (H : Periods) : Fixed.Admits H Proves := by
  intro D p
  obtain ⟨ns,t⟩ := (proves_iff D).mp p
  obtain ⟨m,h⟩ := ArrayRows.Model.trace_fragment ns
  refine ⟨m,?_⟩
  intro J e
  exact ⟨m+4,t (J.world (m+4)) fun k q => J.realizes_trace (by omega) (h k q)⟩

theorem reliable_of_wf (wf : WellFounded (yarn H).lt) : Reliable :=
  Fixed.reliable wf (admitted H)

theorem reliable_iff : Reliable ↔ ∃ H : Periods, WellFounded (yarn H).lt :=
  ⟨existence,fun ⟨_,h⟩ => reliable_of_wf h⟩

theorem reliable_iff_tests : Reliable ↔ Tests :=
  reliable_iff.trans Bounded.KB.tests_iff.symm

def PTO₁ (R : Reliable) := Plain.ordinal (Q:=Proves) R

theorem LTY_eq_PTO₁ (wf : WellFounded (yarn H).lt) (R : Reliable) :
    LTY H wf = PTO₁ R :=
  WO.type_eq.mpr ⟨WO.type_le.mp (Bounded.KB.below_trace wf R),
    WO.type_le.mp (Fixed.bound wf (admitted H) R)⟩

theorem strict_for_proof (wf : WellFounded (yarn H).lt) {D : YarnI3.Presentation}
    (p : Proves D) : WO.typeOf (D.order (reliable_of_wf wf D p)) < LTY H wf :=
  WO.type_lt.mpr (Fixed.few_bound wf (Fixed.few p (admitted H) wf) _)

end Traces

end
end YarnI3
