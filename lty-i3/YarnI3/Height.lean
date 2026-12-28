import YarnI3.CarrySyntax
import YarnI3.Transitive

/-! A recovered ordinal height and its exact transport in both directions. Reflection only needs one existential set formula. -/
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

def frameZ (x : T) := LaverReflection.exZ fun l =>
  LaverReflection.joinZ LaverReflection.andS (LaverReflection.limitZ l) (LaverReflection.level l x)

theorem frame_view {x : X} {i a t} (h : Slot i a t x) :
    View r i a (frameZ t) (∃ l, Limit r l ∧ Level r l x) := by
  apply View.ex
  intro l
  exact View.both (view_Limit Slot.top) (view_Level Slot.top h.wk)

theorem descend (D : SemanticMap r s) (U : PureZF r) {V : X} (m : Frame s (D.fn V)) :
    Frame r V := by
  refine ⟨U,?_⟩
  have h : (∃ l, Limit r l ∧ Level r l V) ↔ ∃ l, Limit s l ∧ Level s l (D.fn V) := by
    apply D.by_template (i := N 1) (a := fun _ => V) (φ := frameZ (N 0))
    · exact frame_view ⟨by decide,rfl⟩
    exact frame_view ⟨by decide,rfl⟩
  exact h.mpr m.ht

end SemanticMap

namespace Height
variable {b c : X}

def value (h : Frame r b) := h.ht.choose

theorem lim (h : Frame r b) : Limit r (value h) := h.ht.choose_spec.1
theorem level (h : Frame r b) : Level r (value h) b := h.ht.choose_spec.2

theorem cut (h : Frame r b) : OldRank.Cut r b (value h) :=
  OldRank.Cut.of_level h.zf (lim h).1 (level h)

theorem strict (h : Frame r b) (k : Frame r c) (a : r b c) : r (value h) (value k) :=
  OldRank.Cut.strict h.zf h.trans (cut h) (cut k) k a

theorem carry (D : SemanticMap r s) (h : Frame r b) (k : Frame s (D.fn b)) :
    D.fn (value h) = value k :=
  OldRank.Cut.unique k.zf
    (OldRank.Cut.of_level k.zf ((D.ordinal _).mp (lim h).1) ((D.level _ _).mp (level h)))
    (cut k)

theorem move (D : SemanticMap r s) (h : Frame r b) {a : Y} (k : Frame s a) (e : D.fn b = a) :
    D.fn (value h) = value k := by
  subst a
  exact carry D h k

end Height

end
end YarnI3
