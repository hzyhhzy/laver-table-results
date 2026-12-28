import YarnI3.Obstruction
import YarnI3.Height

/-! The old universes and all the lower cut sets really are cumulative hierarchy levels in the sense of the set model. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

open LTF.A.Model (S le lt pair mul)

open F1PA.Sets
abbrev includeOne (n : Nat) : SemanticMap (M.R n) (M.R (n+1)) :=
  ⟨M.liftTo n,(M.pilot.row n).elementary (M.pilot.step_inc n).elem _⟩

abbrev mover (f : NumArg (names H)) (l : n+1 < M.extra+6) : SemanticMap (M.R n) (M.R (n+1)) :=
  ⟨M.J f l,M.J_elem f l⟩

theorem whole_elem (n : Nat) : OldRank.Elementary (M.R (n+1)) (M.pilot.whole n) :=
  (M.includeOne n).range (M.pilot.image n) (M.bar n (LTF.A.Model.num 0))

theorem whole_frame (n : Nat) : Frame (M.R (n+1)) (M.pilot.whole n) := by
  apply OldRank.Elementary.frame (M.pilot.pure _) _ (M.whole_elem n)
  intro y t x h
  exact (M.pilot.row n).transitive _ (M.pilot.step_inc n) h t

theorem low_frame (n : Nat) (x : M.arith.X) : Frame (M.R n) (M.belowSet n x) := by
  induction n with
  | zero =>
    let f := M.mover (M.code x (S x)) (by omega : 0+1<M.extra+6)
    apply f.descend (M.pilot.pure _)
    change Frame (M.R 1) (M.J _ _ (M.belowSet 0 x))
    rw [M.J_last (LTF.A.Model.le_refl x)]
    exact M.whole_frame 0
  | succ n ih =>
    rw [← M.below_up]
    exact (M.includeOne n).frame (M.pilot.pure _) ih

def Λ (n : Nat) := Height.value (M.whole_frame n)
def κ (n : Nat) (x : M.arith.X) := Height.value (M.low_frame n x)

theorem high_limit (n : Nat) : Limit (M.R (n+1)) (M.Λ n) := Height.lim (M.whole_frame n)
theorem high_level (n : Nat) : Level (M.R (n+1)) (M.Λ n) (M.pilot.whole n) :=
  Height.level (M.whole_frame n)

theorem low_limit (n : Nat) (x : M.arith.X) : Limit (M.R n) (M.κ n x) :=
  Height.lim (M.low_frame n x)
theorem low_level (n : Nat) (x : M.arith.X) : Level (M.R n) (M.κ n x) (M.belowSet n x) :=
  Height.level (M.low_frame n x)

theorem critical_order (n : Nat) {x y : M.arith.X} (h : lt x y) : M.R n (M.κ n x) (M.κ n y) :=
  Height.strict (M.low_frame _ _) (M.low_frame _ _) (M.below_order n h)

theorem high_move (f : NumArg (names H)) (l : n+2 < M.extra+6) :
    M.J f l (M.Λ n) = M.Λ (n+1) :=
  Height.move (M.mover f l) (M.whole_frame n) (M.whole_frame (n+1)) (M.J_whole f l)

theorem critical_up (n : Nat) (x : M.arith.X) :
    M.liftTo n (M.κ n x) = M.κ (n+1) x :=
  Height.move (M.includeOne n) (M.low_frame n x) (M.low_frame (n+1) x) (M.below_up n x)

theorem critical_move (l : n+1 < M.extra+6) {x y v : M.arith.X} (h : le x v) (k : lt (S v) y) :
    M.J (M.code x y) l (M.κ n v) = M.κ (n+1) (S v) :=
  Height.move (M.mover _ l) (M.low_frame n v) (M.low_frame _ _) (M.J_low l h k)

theorem critical_exit {x v : M.arith.X} (h : le x v) :
    M.J (M.code x (S v)) (by omega : 0+1<M.extra+6) (M.κ 0 v) = M.Λ 0 :=
  Height.move (M.mover _ _) (M.low_frame 0 v) (M.whole_frame 0) (M.J_last h)

end Model

end ArrayRows

end
end YarnI3
