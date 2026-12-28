import YarnI3.Fifth
import YarnI3.TraceSentences

/-! Membership traces, the full adjacent-rank assertion, and unbounded limits are preserved by semantic maps. -/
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

namespace SemanticMap
variable (D : SemanticMap r s)

theorem memTrace (x y z : X) :
    MemTrace r x y z ↔ MemTrace s (D.fn x) (D.fn y) (D.fn z) := by
  apply D.by_template (i := N 3) (φ := F1PA.Sets.memTraceZ (N 0) (N 1) (N 2))
    (a := triple x y z)
  · exact view_memTrace ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_memTrace ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem ranks (x y z w : X) :
    Traces.Ranks r x y z w ↔ Traces.Ranks s (D.fn x) (D.fn y) (D.fn z) (D.fn w) := by
  apply D.by_template (i := N 4) (φ := Traces.RanksZ (N 0) (N 1) (N 2) (N 3))
    (a := quad x y z w)
  · exact Traces.view_Ranks ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact Traces.view_Ranks ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

open LaverReflection (exZ memZ joinZ andS limitZ)
theorem largerLimit (x : X) :
    (∃ d, r x d ∧ Limit r d) ↔ ∃ d, s (D.fn x) d ∧ Limit s d := by
  apply D.by_template (i:=N 1) (φ:=exZ fun z => joinZ andS (memZ (N 0) z) (limitZ z))
    (a:=fun _ => x)
  · apply View.ex
    intro z
    have a : Slot (N 1) (fun _ => x) (N 0) x := ⟨by decide,rfl⟩
    exact (View.mem a.wk Slot.top).both (view_Limit Slot.top)
  apply View.ex
  intro z
  have a : Slot (N 1) (fun _ => D.fn x) (N 0) (D.fn x) := ⟨by decide,rfl⟩
  exact (View.mem a.wk Slot.top).both (view_Limit Slot.top)

end SemanticMap

end
end YarnI3
