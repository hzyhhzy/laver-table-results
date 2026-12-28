import YarnBridge.FromSegments
import YarnI3.PlainBound

/-! The bound also holds for all first-order consequences of the displayed axioms, independently of the original checker. Completeness and soundness identify this family with the pure numerical one. -/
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

open YarnI3.Dyadic
open scoped LTF.HUGE.Finite

variable {H : Periods} (wf : WellFounded (yarn H).lt)

include wf
theorem logical_sound : Plain.LogicalSound Plain.Consequence :=
  Plain.reliable wf (not_rich wf)

theorem logical_strict : Plain.ordinal (logical_sound wf) < LTY H wf :=
  Plain.strict wf (not_rich wf) _

def PureProof (D : YarnI3.Presentation) :=
  LTF.HUGE.Rows.TheoremAt LTF.HUGE.Rows.plain D.targetCode

theorem pure_sound : Plain.LogicalSound PureProof :=
  fun D d => logical_sound wf D ((Plain.i3_iff _).mp d)

theorem pure_eq_logical : Plain.ordinal (pure_sound wf) = Plain.ordinal (logical_sound wf) :=
  Plain.equal_ordinal _ _ Plain.i3_iff

theorem pure_strict : Plain.ordinal (pure_sound wf) < LTY H wf :=
  (pure_eq_logical wf).symm ▸ logical_strict wf

theorem full_bound : PTO (sound wf) ≤ Plain.ordinal (pure_sound wf) ∧
    Plain.ordinal (pure_sound wf) < LTY H wf :=
  ⟨by rw [pure_eq_logical wf]; exact Plain.le_logical (sound wf) (logical_sound wf),pure_strict wf⟩

theorem any_checker (Q : YarnI3.Presentation → Prop)
    (ok : ∀ D, Q D → Plain.Consequence D) :
    ∃ R : Plain.LogicalSound Q, Plain.ordinal R < LTY H wf := by
  let R : Plain.LogicalSound Q := fun D h => logical_sound wf D (ok D h)
  exact ⟨R,WO.type_lt.mpr (WO.le_lt (WO.type_le.mp (Plain.compare R (logical_sound wf) ok))
    (WO.type_lt.mp (logical_strict wf)))⟩

end
end YarnBridge
