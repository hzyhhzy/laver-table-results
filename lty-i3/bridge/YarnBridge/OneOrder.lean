import YarnBridge.FiniteWidths
import YarnI3.SingleStrength

/-! A single PR linear order captures the precise existence premise. Its code uses no set theory proof search, correctness predicate or transfinite definition. -/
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

open YarnI3.Bounded.KB.Series YarnI3.Dyadic

theorem target_iff_one : Target ↔ WellFounded test.lt :=
  target_iff.trans test_iff_exists.symm

theorem manuscript_iff_one : ManuscriptTarget ↔ WellFounded test.lt :=
  manuscript_iff.trans target_iff_one

theorem of_one (h : WellFounded test.lt) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      PTO S < LTY H wf ∧ LTY H wf < WO.typeOf (test.order ⟨test_linear,h⟩) := by
  obtain ⟨H,wf,S,l⟩ := target_iff_one.mpr h
  exact ⟨H,wf,S,l,test_above wf _⟩

theorem not_i3 {D : YarnI3.Presentation} (s : D.sound) (S : Sound)
    (l : PTO S < WO.typeOf (D.order s)) : ¬ Plain.Consequence D := by
  intro p
  obtain ⟨d,h⟩ := (Hilbert.consequence_iff D).mpr p
  exact WO.lt_iff.mp (WO.type_lt.mp l) (WO.le_sup (orders S) ⟨D,d,h⟩)

theorem test_not_i3 (R : Traces.Reliable) : ¬ Plain.Consequence test := by
  obtain ⟨H,wf,S,l,h⟩ := of_one (test_iff_trace.mpr R)
  exact not_i3 (test_sound R) S (WO.type_lt.mpr
    (WO.lt_le (WO.type_lt.mp l) (WO.le_of_lt (WO.type_lt.mp h))))

theorem separating_order (R : Traces.Reliable) :
    ∃ (k : Nat) (D : YarnI3.Presentation), D.sound ∧ Traces.AtWidth k D ∧
      SegmentTheory.AtWidth k D ∧ ¬ Plain.Consequence D ∧ ∀ d, ¬ D.Proves d := by
  obtain ⟨_,_,S,k,D,p,a,b,h,_⟩ := single_order R
  have q := not_i3 p S h
  exact ⟨k,D,p,a,b,q,fun _ v => q (Plain.from_checker v)⟩

theorem universal_trace_chain (R : Traces.uniform.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      PTO S < LTY H wf ∧ LTY H wf < Traces.uniform.ordinal R := by
  obtain ⟨H,wf,S,l⟩ := target_of_trace_sound (Traces.uniform_reliable R)
  exact ⟨H,wf,S,l,uniform_trace_gt R wf⟩

theorem universal_segment_chain (R : SegmentTheory.uniform.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      PTO S < LTY H wf ∧ LTY H wf < SegmentTheory.uniform.ordinal R := by
  obtain ⟨H,wf,S,l⟩ := target_of_segment_sound (SegmentTheory.uniform_reliable R)
  exact ⟨H,wf,S,l,uniform_segment_gt R wf⟩

end
end YarnBridge
