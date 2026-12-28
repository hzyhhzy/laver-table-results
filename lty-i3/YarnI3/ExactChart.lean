import YarnI3.ShiftGraph

/-! An ordinary formula characterizing an entire function graph, including the absence of spurious elements. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels F1PA.Labels.Cut
namespace Ambient
variable (V : Ambient u) {I : Type} {Γ : Slots I (Obj u)} {x y z c d : Obj u}

def Tight (c d e z g : Obj u) :=
  ∀ p, V.Good c p → V.Under c p g →
    ∃ x, V.Good d x ∧ ∃ y, V.Good e y ∧ z.R x y ∧ V.Ordered c p x y

def ExactChart (c d e z g : Obj u) :=
  V.Good c g ∧ V.Tracks c d e z g ∧ V.Tight c d e z g

theorem tight_local {a b r s t : I → Obj u}
    (c : Γ a) (d : Γ b) (e : Γ r) (z : Γ s) (g : Γ t) :
    Local V.space.bare Γ (fun i _ => V.Tight (a i) (b i) (r i) (s i) (t i)) := by
  unfold Tight
  apply Local.all
  apply Local.arr (V.good_local (Up.prev c) Up.here)
  apply Local.arr (V.under_local (Up.prev c) Up.here (Up.prev g))
  apply Local.ex
  apply Local.both (V.good_local (Up.prev (Up.prev d)) Up.here)
  apply Local.ex
  exact .both (V.good_local (Up.prev (Up.prev (Up.prev e))) Up.here)
    (.both (.tri (Up.prev (Up.prev (Up.prev z))) (Up.prev Up.here) Up.here)
      (V.ordered_local (Up.prev (Up.prev (Up.prev c))) (Up.prev (Up.prev Up.here)) (Up.prev Up.here) Up.here))

theorem exact_local {a b r s t : I → Obj u}
    (c : Γ a) (d : Γ b) (e : Γ r) (z : Γ s) (g : Γ t) :
    Local V.space.bare Γ (fun i _ => V.ExactChart (a i) (b i) (r i) (s i) (t i)) :=
  .both (V.good_local c g) (.both (V.tracks_local c d e z g) (V.tight_local c d e z g))

end Ambient

end SortOf

end
end YarnI3
