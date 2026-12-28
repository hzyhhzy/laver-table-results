import YarnI3.KBReady

/-! Each stage-zero position is bounded by a finite-width provable word order. Consequently the order type of the first yarn is at most the proof-theoretic ordinal of each of the two theories. -/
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

namespace Bounded.KB
open YarnI3.Dyadic
open LTF.A.Model (pair num lt)
open scoped LTF.HUGE.Finite
variable {m i b e j c d u v w : Nat} {H : Periods}

variable {x : (yarn H).Point} (well : WellFounded (yarn H).lt)

theorem Ready.fits (sound : (wordOrder m).sound) (h : Ready H m x u) :
    WO.Fits ((yarn H).order well) ((wordOrder m).order sound) x
      ⟨u,word_domain.mpr h.1⟩ := by
  induction x using well.induction generalizing u with
  | h x ih =>
    apply WO.Fits.step
    intro y p
    obtain ⟨v,k,r⟩ := h.lower p
    exact ⟨⟨v,word_domain.mpr k.1⟩,word_less.mpr r,ih y p k⟩

def wordFamily (R : Traces.Tests) (b : Nat) := (wordOrder (b+1)).order (R.words b)

theorem below_words (R : Traces.Tests) :
    LTY H well ≤ WO.typeOf (WO.sup (wordFamily R)) := by
  apply WO.type_le.mpr
  apply WO.le_iff.mpr
  intro x
  obtain ⟨b,l⟩ := (yarn H).cofinal 0 x
  obtain ⟨_,p⟩ := start_ready H (Nat.lt_succ_self b)
  obtain ⟨a,_,q⟩ := (p.fits well (R.words b)).down l
  exact ⟨_,q.trans (WO.Fits.of_emb (WO.inclusion (wordFamily R) b) a)⟩

theorem below_theory {Q : YarnI3.Presentation → Prop} (S : Plain.LogicalSound Q)
    (R : Traces.Tests) (ok : ∀ k, Q (wordOrder (k+1))) :
    LTY H well ≤ Plain.ordinal S :=
  WO.type_le.mpr (WO.le_trans (WO.type_le.mp (below_words well R))
    (WO.sup_monotone (fun k => ⟨wordOrder (k+1),ok k⟩) (fun _ => WO.le_refl _)))

theorem below_trace (R : Traces.Reliable) : LTY H well ≤ Plain.ordinal (Q:=Traces.Proves) R :=
  below_theory well R (Traces.tests R) Traces.words_proved

theorem segment_tests (R : SegmentTheory.Reliable) : Traces.Tests :=
  ⟨fun k => R _ (search_proved k),fun k => R _ (word_proved (Nat.succ_pos k))⟩

theorem below_segment (R : SegmentTheory.Reliable) :
    LTY H well ≤ Plain.ordinal (Q:=SegmentTheory.Proves) R :=
  below_theory well R (segment_tests R) (fun k => word_proved (Nat.succ_pos k))

end Bounded.KB

end
end YarnI3
