import YarnI3.WideScheme
import YarnI3.TraceEquality

/-! The original positive-width segment scheme and the first trace theory have the same proof-theoretic ordinal. Both use pure ZF. -/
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

namespace SegmentTheory
open YarnI3.Dyadic
open scoped F1PA.Sets.World
attribute [local instance] World.pa
variable {H : Periods}

theorem admitted (H : Periods) : Fixed.Admits H Proves := by
  intro D p
  obtain ⟨ns,h,t⟩ := (Plain.segment_proof D).mp p
  obtain ⟨m,b⟩ := ArrayRows.Model.trace_fragment ns
  refine ⟨m,?_⟩
  intro J e
  refine ⟨m+5,t (J.world (m+5)) ?_⟩
  intro k q
  have z : J.bar (m+5) (LTF.A.Model.num k) =
      (LTF.A.Model.num k : (J.world (m+5)).NatIn).val := congrArg Subtype.val (J.toNat_num _ _)
  unfold HoldsAt
  rw [← z]
  exact J.many_segments (by omega : m ≤ J.extra) (h k q) (Nat.le_trans (b k q) (Nat.le_succ m))

theorem reliable_of_wf (wf : WellFounded (yarn H).lt) : Reliable :=
  Fixed.reliable wf (admitted H)

theorem reliable_iff : Reliable ↔ ∃ H : Periods, WellFounded (yarn H).lt :=
  ⟨Bounded.KB.existence,fun ⟨_,h⟩ => reliable_of_wf h⟩

theorem reliable_iff_trace : Reliable ↔ Traces.Reliable :=
  reliable_iff.trans Traces.reliable_iff.symm

def PTOseg (R : Reliable) := Plain.ordinal (Q:=Proves) R

theorem LTY_eq_PTOseg (wf : WellFounded (yarn H).lt) (R : Reliable) :
    LTY H wf = PTOseg R :=
  WO.type_eq.mpr ⟨WO.type_le.mp (Bounded.KB.below_segment wf R),
    WO.type_le.mp (Fixed.bound wf (admitted H) R)⟩

theorem equals_trace (S : Reliable) (T : Traces.Reliable) : PTOseg S = Traces.PTO₁ T := by
  obtain ⟨H,h⟩ := reliable_iff.mp S
  exact (LTY_eq_PTOseg h S).symm.trans (Traces.LTY_eq_PTO₁ h T)

end SegmentTheory

end
end YarnI3
