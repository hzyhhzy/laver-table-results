import YarnI3.OrdinalLabels
import YarnI3.SegmentEquality

/-! Ordinal-correct models of individual widths suffice. The ambient set theory, models, and ordinal-correctness witnesses can vary with the width. -/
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

namespace Absoluteness
open LTF.A.Model (Ops IsPA num S lt le)
variable {I : Type} {Γ : Scope I X} {u v t : I → X}
  {D : YarnI3.Presentation} {w d b c x y z f g h p q a : X}

def WidthModels : Prop :=
  ∀ k : Nat, ∃ (X : Type) (A : World X), CorrectOrdinals A.rel ∧ Traces.HoldsAt A k

def SegmentModels : Prop :=
  ∀ k : Nat, ∃ (X : Type) (A : World X), CorrectOrdinals A.rel ∧ SegmentTheory.HoldsAt A (k+1)

theorem of_models (h : WidthModels) : Traces.Reliable := by
  apply Traces.reliable_iff_tests.mpr
  constructor
  · intro k
    obtain ⟨_,A,w,t⟩ := h (k+1)
    exact sound A w (Traces.search_valid A k t)
  intro k
  obtain ⟨_,A,w,t⟩ := h k
  exact sound A w (Traces.word_valid A k t)

theorem of_segment_models (h : SegmentModels) : Traces.Reliable := by
  apply Traces.reliable_iff_tests.mpr
  constructor
  · intro k
    obtain ⟨_,A,w,t⟩ := h 0
    exact sound A w (Bounded.search_valid A t k)
  intro k
  obtain ⟨_,A,w,t⟩ := h k
  exact sound A w (Bounded.KB.word_valid A t)

theorem of_model (A : World X) (wf : WellFounded A.rel) (h : ∀ k, Traces.HoldsAt A k) :
    Traces.Reliable :=
  of_models fun k => ⟨X,A,correct wf,h k⟩

theorem of_segment_model (A : World X) (wf : WellFounded A.rel)
    (h : ∀ k, SegmentTheory.HoldsAt A (k+1)) : Traces.Reliable :=
  of_segment_models fun k => ⟨X,A,correct wf,h k⟩

theorem i3_sound (A : World X) (wf : CorrectOrdinals A.rel) (ac : ChoiceIn A.rel)
    (j : I3 A.rel) : Sound :=
  fun p => sound A wf (Plain.from_checker p.valid A ac j)

end Absoluteness

end
end YarnI3
