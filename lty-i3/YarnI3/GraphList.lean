import YarnI3.Displays

/-! A graph listed by indexed pairs. Both containment directions are needed to prove the internal function predicate. -/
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

namespace GraphList
variable {A : Type} {i v : A → X} {g d u : X}

theorem maps (domain : ∀ x, r x d ↔ ∃ a, i a = x)
    (inj : ∀ {a b}, i a = i b → a = b) (range : ∀ a, r (v a) u)
    (all : ∀ p, r p g → ∃ a, OP r p (i a) (v a))
    (each : ∀ a, At r g (i a) (v a)) : Maps r g d u := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p h
    obtain ⟨a,k⟩ := all p h
    exact ⟨_,(domain _).mpr ⟨a,rfl⟩,_,k⟩
  · intro x h
    obtain ⟨a,rfl⟩ := (domain x).mp h
    refine ⟨_,each a,?_⟩
    rintro y ⟨p,h,q⟩
    obtain ⟨b,k⟩ := all p h
    obtain ⟨e,t⟩ := q.inj k
    exact (congrArg v (inj e)).trans t.symm
  rintro x y ⟨p,h,q⟩
  obtain ⟨b,k⟩ := all p h
  exact (q.inj k).2.symm ▸ range b

end GraphList

end
end YarnI3
