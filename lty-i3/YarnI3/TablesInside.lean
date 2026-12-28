import YarnI3.RankModels
import F1PA.SyntaxExists
import F1PA.TruthTotal

/-! The old model has its own satisfaction table for every internal set and every language width. The existential template reflects from one higher level. -/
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
open LTF.HUGE.Standard.Template
open LaverReflection (exZ satisfaction)
variable {a b z : M.N n}

theorem is_old (x : M.N n) : M.R (n+1) (M.liftTo n x) (M.pilot.whole n) :=
  (M.pilot.image n _).mpr ⟨x,rfl⟩

theorem from_old {y : M.N (n+1)} (e : M.R (n+1) y (M.pilot.whole n)) :
    ∃ x, M.liftTo n x = y := (M.pilot.image n y).mp e

theorem under_old {y : M.N (n+1)} (e : M.R (n+1) y (M.liftTo n a)) :
    ∃ x, M.R n x a ∧ M.liftTo n x = y :=
  (M.pilot.row n).old_elements _ (M.pilot.step_inc n) e

theorem up_one {x y : M.N n} (e : M.liftTo n x = M.liftTo n y) : x = y :=
  (M.includeOne n).injective e

theorem language (n : Nat) : Available (M.R n) :=
  (M.low_frame n (LTF.A.Model.num 0)).available

theorem truth_exists (h : NatSet (M.R n) a) (k : Lang (M.R n) a b) (z : M.N n) :
    ∃ t, Table (M.R n) a z b t := by
  let D := M.includeOne n
  have e : (∃ t, Table (M.R n) a z b t) ↔
      ∃ t, Table (M.R (n+1)) (D.fn a) (D.fn z) (D.fn b) t := by
    let N := LaverReflection.N
    apply D.by_template (i := N 3) (a := SemanticMap.triple a z b)
      (φ := exZ fun t => satisfaction (N 0) (N 1) (N 2) t)
    · apply View.ex
      intro y
      exact view_Table (Slot.wk ⟨by decide,rfl⟩) (Slot.wk ⟨by decide,rfl⟩)
        (Slot.wk ⟨by decide,rfl⟩) Slot.top
    apply View.ex
    intro y
    exact view_Table (Slot.wk ⟨by decide,rfl⟩) (Slot.wk ⟨by decide,rfl⟩)
      (Slot.wk ⟨by decide,rfl⟩) Slot.top
  exact e.mpr ((M.whole_frame n).satisfaction (M.is_old z) ((D.natural _).mp h) ((D.lang _ _).mp k))

end Model

end ArrayRows

end
end YarnI3
