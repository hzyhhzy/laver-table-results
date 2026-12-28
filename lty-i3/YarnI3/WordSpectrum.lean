import YarnI3.TraceStrict
import YarnI3.SegmentStrict

/-! The explicit monotone sequence of PR orders on finite records has precisely the first yarn as its supremum. Both single-width theories certify the corresponding term. -/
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
namespace Bounded.KB
open LTF.A.Model (lt le Ops IsPA)
variable {M : Type} [Ops M] [IsPA M] {u n m : M} {H : Periods}

theorem Node.mono (h : Node m u) (l : le m n) : Node n u := by
  obtain ⟨d,p,q,g⟩ := h
  refine ⟨d,p,q,?_⟩
  intro i z
  obtain ⟨b,a,e,t,f,v,c⟩ := g i z
  exact ⟨b,a,e,t,f,fun o => LTF.A.Model.lt_of_lt_of_le (v o) l,c⟩

theorem words_mono (R : Traces.Tests) {j k : Nat} (h : j ≤ k) : wordFamily R j ≤ wordFamily R k := by
  let f : (wordOrder (j+1)).Elem → (wordOrder (k+1)).Elem := fun x =>
    ⟨x.val,word_domain.mpr ((word_domain.mp x.property).mono (pa_le.mpr (Nat.succ_le_succ h)))⟩
  exact ⟨⟨f,fun p => word_less.mpr (word_less.mp p)⟩⟩

theorem width_certificates (k : Nat) :
    Traces.AtWidth k (wordOrder (k+1)) ∧ SegmentTheory.AtWidth k (wordOrder (k+1)) :=
  ⟨(Traces.width_iff ..).mpr fun A h => Traces.word_valid A k h,
    (SegmentTheory.width_iff ..).mpr fun A h => word_valid A h⟩

theorem word_le_trace (R : Traces.Reliable) (k : Nat) :
    wordFamily (Traces.tests R) k ≤ Traces.fragment R k :=
  WO.le_sup (Plain.family (Traces.reliable_by_width.mp R k)) ⟨_,(width_certificates k).1⟩

theorem word_le_segment (B : SegmentTheory.Reliable) (k : Nat) :
    wordFamily (segment_tests B) k ≤ SegmentTheory.fragment B k :=
  WO.le_sup (Plain.family (SegmentTheory.reliable_by_width.mp B k)) ⟨_,(width_certificates k).2⟩

theorem words_lt (wf : WellFounded (yarn H).lt) (R : Traces.Tests) (k : Nat) :
    wordFamily R k < (yarn H).order wf := by
  let h := Traces.reliable_of_wf wf
  exact WO.le_lt (word_le_trace h k) (WO.type_lt.mp (Traces.fragment_lt k wf h))

theorem sup_words (wf : WellFounded (yarn H).lt) (R : Traces.Tests) :
    WO.typeOf (WO.sup (wordFamily R)) = LTY H wf :=
  WO.type_eq.mpr ⟨WO.sup_le fun k => WO.le_of_lt (words_lt wf R k),
    WO.type_le.mp (below_words wf R)⟩

theorem cofinal (wf : WellFounded (yarn H).lt) (R : Traces.Tests) (B : WO)
    (l : B < (yarn H).order wf) : ∃ k, ∀ j, k ≤ j →
      B < wordFamily R j ∧ wordFamily R j < (yarn H).order wf := by
  obtain ⟨k,p⟩ := WO.lt_sup_iff.mp (WO.lt_le l (WO.type_le.mp (below_words wf R)))
  exact ⟨k,fun j h => ⟨WO.lt_le p (words_mono R h),words_lt wf R j⟩⟩

end Bounded.KB

end
end YarnI3
