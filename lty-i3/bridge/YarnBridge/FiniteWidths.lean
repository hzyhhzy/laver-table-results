import YarnBridge.Ordinary
import YarnI3.WordSpectrum

/-! A single primitive recursive order on finite records strictly dominates the entire ZFC + I3 ordinal. Both schemes prove it already at one width. Every sufficiently large width works. -/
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

open YarnI3.Dyadic YarnI3.Bounded.KB

theorem records_above (R : Traces.Reliable) (S : Sound) :
    ∃ k : Nat, ∀ j, k ≤ j →
      PTO S < WO.typeOf (wordFamily (Traces.tests R) j) ∧
      WO.typeOf (wordFamily (Traces.tests R) j) < Traces.PTO₁ R := by
  obtain ⟨H,wf⟩ := Traces.existence R
  rw [← Traces.LTY_eq_PTO₁ wf R]
  exact cofinal wf (Traces.tests R) (WO.sup (orders S)) (WO.type_lt.mp (strict wf S))

theorem finite_widths (R : Traces.Reliable) (B : SegmentTheory.Reliable) (S : Sound) :
    ∃ k : Nat, ∀ j, k ≤ j →
      PTO S < WO.typeOf (Traces.fragment R j) ∧
      WO.typeOf (Traces.fragment R j) < Traces.PTO₁ R ∧
      PTO S < WO.typeOf (SegmentTheory.fragment B j) ∧
      WO.typeOf (SegmentTheory.fragment B j) < SegmentTheory.PTOseg B := by
  obtain ⟨k,a⟩ := records_above R S
  refine ⟨k,?_⟩
  intro j p
  have gt := WO.type_lt.mp (a j p).1
  exact ⟨WO.type_lt.mpr (WO.lt_le gt (word_le_trace R j)),Traces.strict_width j R,
    WO.type_lt.mpr (WO.lt_le gt (word_le_segment B j)),SegmentTheory.strict_width j B⟩

theorem single_order (R : Traces.Reliable) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound)
      (k : Nat) (D : YarnI3.Presentation) (p : D.sound),
      Traces.AtWidth k D ∧ SegmentTheory.AtWidth k D ∧
      PTO S < WO.typeOf (D.order p) ∧ WO.typeOf (D.order p) < LTY H wf ∧
      ∃ x : D.Elem, ∀ d : Checked, orders S d ≤ (D.order p).cut x := by
  obtain ⟨H,wf⟩ := Traces.existence R
  let S := sound wf
  obtain ⟨k,a⟩ := records_above R S
  have l := (a k (Nat.le_refl k)).1
  obtain ⟨p,q⟩ := width_certificates k
  exact ⟨H,wf,S,k,wordOrder (k+1),(Traces.tests R).words k,p,q,l,
    WO.type_lt.mpr (words_lt wf (Traces.tests R) k),WO.sup_lt_iff.mp (WO.type_lt.mp l)⟩

end
end YarnBridge
