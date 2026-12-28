import YarnI3.SentenceBound
import YarnI3.TraceWidths

/-! Every fixed trace width has an ordinal strictly below the first yarn, uniformly over all its well-order assertions. -/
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
namespace Traces
variable {H : Periods} (k : Nat)

def sentence : Sentence where
  text := instanceZ k
  built := built k
  test := fun A => HoldsAt A k
  meaning A _ := view_instance A k

theorem within (H : Periods) : (sentence k).Within H := by
  refine ⟨k,?_⟩
  intro J e
  exact ⟨k+4,J.realizes_trace (by omega) (Nat.le_refl k)⟩

theorem uniform_cut (wf : WellFounded (yarn H).lt) (R : Reliable) :
    ∃ a : (yarn H).Point, ∀ D, ∀ p : AtWidth k D,
      D.order (R D p.proves) ≤ ((yarn H).order wf).cut a := by
  obtain ⟨a,t⟩ := (sentence k).common wf (within k H)
  exact ⟨a,fun D p => t D ((width_iff ..).mp p)⟩

theorem fragment_lt (wf : WellFounded (yarn H).lt) (R : Reliable) :
    WO.typeOf (fragment R k) < LTY H wf :=
  (sentence k).strict wf (within k H) (reliable_by_width.mp R k) (fun D => (width_iff k D).mp)

theorem strict_width (R : Reliable) : WO.typeOf (fragment R k) < PTO₁ R := by
  obtain ⟨H,h⟩ := existence R
  rw [← LTY_eq_PTO₁ h R]
  exact fragment_lt k h R

theorem later_width (R : Reliable) : ∃ j, k < j ∧ fragment R k < fragment R j := by
  have l := strict_width k R
  rw [union_ordinal R] at l
  obtain ⟨j,a⟩ := WO.lt_sup_iff.mp (WO.type_lt.mp l)
  exact ⟨j,Nat.lt_of_not_ge (fun p => WO.lt_iff.mp a (fragment_mono R p)),a⟩

end Traces

end
end YarnI3
