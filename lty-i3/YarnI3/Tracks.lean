import YarnI3.FullGraph

/-! Transporting evaluation across a rectangle with three moving cutoffs. The first argument ranges over the full new cut after transport. -/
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

def Tracks (c d e z g : Obj u) :=
  ∀ x, V.Good d x → ∃ y, V.Good e y ∧ z.R x y ∧ V.Evaluates c g x y

theorem tracks_local {a b r s t : I → Obj u}
    (c : Γ a) (d : Γ b) (e : Γ r) (z : Γ s) (g : Γ t) :
    Local V.space.bare Γ (fun i _ => V.Tracks (a i) (b i) (r i) (s i) (t i)) := by
  unfold Tracks
  apply Local.all
  apply Local.arr (V.good_local (Up.prev d) Up.here)
  apply Local.ex
  exact .both (V.good_local (Up.prev (Up.prev e)) Up.here)
    (.both (.tri (Up.prev (Up.prev z)) (Up.prev Up.here) Up.here)
      (V.eval_local (Up.prev (Up.prev c)) (Up.prev (Up.prev g)) (Up.prev Up.here) Up.here))

theorem tracks_move {e g c' d' e' : Obj u} (k : V.Tracks c d e z g)
    (a : (V.h c).Same c') (b : (V.h d).Same d') (r : (V.h e).Same e') :
    V.Tracks c' d' e' (V.h z) (V.h g) := by
  let Γ : Slots Bool (Obj u) := fun p => V.h (p false) = p true
  let w (t : Obj u) (j : Bool) := if j then V.h t else t
  have v (t) : Γ (w t) := rfl
  have f := V.mirror (V.tracks_local (v c) (v d) (v e) (v z) (v g)) false true (fun _ i => i)
  have t : V.Tracks (V.h c) (V.h d) (V.h e) (V.h z) (V.h g) := f.mp k
  unfold Tracks at t
  rw [V.good_same b,V.good_same r,V.eval_same a] at t
  exact t

end Ambient

end SortOf

end
end YarnI3
