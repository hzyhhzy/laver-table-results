import YarnI3.NumericChallenge
import F1PA.RankTransport

/-! Move the containing level while fixing every input and every output. This proves graph closure, including for graphs defined using arbitrary parameters of the ambient universe. -/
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

namespace Numeric
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
open LTF.B.FromTape.Source (equal member impS negS allS)
open F1PA.Reading (Interpretation put here away)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V j a q : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

variable {W L : X}

theorem closed_of_map [IsPA M] (A : F1PA.Sets.Presentation r w M)
    (H : RankMap r j V W) (B : Frame r D) (T : Frame r L) (up : r D L)
    (fixed : ∀ x, r x D → At r j x x) (move : At r j D L) :
    Closed r D := by
  intro x f xd m
  have dv := H.elem.1.1.dom move
  have fv := H.src.maps_mem (H.src.trans _ dv _ xd) dv m
  obtain ⟨g,u⟩ := H.elem.1.1.get fv
  have xl := T.trans _ up _ xd
  have v := (H.maps A u (fixed _ xd) move).mp m
  have low : Maps r g x D := by
    refine ⟨v.1,?_⟩
    intro i y e
    have ix := v.1.dom e
    obtain ⟨z,h⟩ := m.1.get ix
    have zd := m.2 _ _ h
    have g₀ := (H.graph A u (fixed i (B.trans _ xd _ ix)) (fixed z zd)).mp h
    exact v.1.unique g₀ e ▸ zd
  exact (A.carry_mem H.elem u move).mpr (T.maps_mem xl up low)

end Numeric

end
end YarnI3
