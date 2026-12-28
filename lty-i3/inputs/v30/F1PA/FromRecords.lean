import F1PA.SelectedDiagram
import F1PA.Reverse
/-! A version of the remaining positive construction in terms of
arithmetically definable open conditions and requests. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

variable [IsPA M] {mode : Kind} {B : M}

structure Records.Laws (R : Records M) (H : R.Decisions) (mode : Kind) (B : M) : Prop where
  zf : (R.diagram H).SetRequirements mode
  widths : (R.diagram H).Widths mode B
  localRead : (R.diagram H).LocalRead R.tests R.search

theorem Records.finish (R : Records M) (H : R.Decisions) (g : R.Laws H mode B) :
    (R.diagram H).Realizations :=
  (R.diagram H).realized R.tests R.search (fun _ _ => Iff.rfl) g.localRead

def RecordConstruction (mode : Kind) : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ B : M, lt (num 1) B → ∃ R : Records M, ∃ H : R.Decisions, R.Laws H mode B

theorem diagrams_of_records (C : RecordConstruction mode) : Diagrams mode := by
  intro M _ _ t B u
  obtain ⟨R,H,l⟩ := C M t B u
  exact ⟨R.diagram H,l.zf,l.widths,R.finish H l⟩

end
end F1PA.Reading

namespace F1PA
theorem of_records (C : Reading.RecordConstruction .cone) : Target :=
  of_diagrams (Reading.diagrams_of_records C)
end F1PA
