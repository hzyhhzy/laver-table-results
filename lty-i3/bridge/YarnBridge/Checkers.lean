import YarnBridge.BothSchemes
import YarnI3.TapeCompleteness

/-! Numerical proofs, checked Hilbert tapes and semantic entailment give the very same ordinal. -/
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

theorem pure_iff_checked (D : YarnI3.Presentation) :
    PureProof D ↔ ∃ d, D.Proves d :=
  (Hilbert.checker_iff D.targetCode).symm

theorem PTO_eq_pure {H : Periods} (wf : WellFounded (yarn H).lt) (S : Sound) :
    PTO S = Plain.ordinal (pure_sound wf) :=
  (Hilbert.PTO_eq_logical S (logical_sound wf)).trans (pure_eq_logical wf).symm

theorem checker_independent {Q : YarnI3.Presentation → Prop}
    (same : ∀ D, Q D ↔ Plain.Consequence D) (S : Sound) :
    ∃ R : Plain.LogicalSound Q, PTO S = Plain.ordinal R := by
  have L := Hilbert.sound_iff.mp S
  let R : Plain.LogicalSound Q := fun D h => L D ((same D).mp h)
  exact ⟨R,(Hilbert.PTO_eq_logical S L).trans (Plain.equal_ordinal R L same).symm⟩

end
end YarnBridge
