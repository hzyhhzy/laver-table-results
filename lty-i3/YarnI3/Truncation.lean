import YarnI3.TrackedGraphs

/-! Restriction commutes with elementary maps at the level of actual functions in the two models. -/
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

theorem restriction (f b g : X) :
    Restricted r f b g ↔ Restricted s (D.fn f) (D.fn b) (D.fn g) := by
  apply D.by_template (i := N 3) (φ := F1PA.restricted (N 0) (N 1) (N 2))
    (a := triple f b g)
  · exact view_Restricted ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_Restricted ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

end SemanticMap

theorem restricted_unique {f d b g h : X} (Zf : PureZF r) (F : Fn r f d)
    (q : Restricted r f b g) (t : Restricted r f b h) : g = h := by
  apply F1PA.Sets.ext Zf
  intro p
  constructor
  · intro e
    obtain ⟨x,k,y,u⟩ := q.1.1 _ e
    exact (u.entry Zf _).mpr ((t.at_iff F k).mpr (q.2 _ _ ⟨_,e,u⟩))
  intro e
  obtain ⟨x,k,y,u⟩ := t.1.1 _ e
  exact (u.entry Zf _).mpr ((q.at_iff F k).mpr (t.2 _ _ ⟨_,e,u⟩))

end
end YarnI3
