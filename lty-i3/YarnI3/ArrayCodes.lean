import YarnI3.TransportChart

/-! Reading the codes of every internal pair. All eventual inequalities are over the same collection of runs. -/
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

abbrev idx (x y : M.arith.X) := mul (LTF.A.Model.num 2) (pair x y)
abbrev code (x y : M.arith.X) := M.arg (M.idx x y)
abbrev digit (x : M.arith.X) (r : Run (names H)) := M.arith.atN x r.toSample

theorem succ_digit (x : M.arith.X) :
    M.u.yes (fun r => M.digit (S x) r = M.digit x r + 1) :=
  (M.arith.refl x).add (M.arith.numeral 1)

theorem idx_digit (x y : M.arith.X) :
    M.u.yes (fun r => (M.code x y).atRun r = tag (M.digit x r) (M.digit y r)) := by
  let t := M.arith.numeral 2
  exact t.mul ((t.pow (M.arith.refl x)).mul
    ((t.mul (M.arith.refl y)).add (M.arith.numeral 1)))

theorem idx_next (x : M.arith.X) :
    M.u.yes (fun r => (M.code x (S x)).atRun r = num (M.digit x r)) := by
  apply M.u.mono (M.u.and (M.idx_digit x (S x)) (M.succ_digit x))
  rintro r ⟨e,h⟩
  exact e.trans (congrArg _ h)

theorem digit_le {x y : M.arith.X} (e : le x y) :
    M.u.yes (fun r => M.digit x r ≤ M.digit y r) := by
  rcases e with h|rfl
  · exact M.u.mono (p := fun r => M.digit x r < M.digit y r) h fun _ t => Nat.le_of_lt t
  exact M.u.mono M.init fun _ _ => Nat.le_refl _

theorem digit_lt {x y : M.arith.X} (e : lt x y) :
    M.u.yes (fun r => M.digit x r < M.digit y r) := e

theorem next_lt {x y : M.arith.X} (e : lt (S x) y) :
    M.u.yes (fun r => M.digit x r + 1 < M.digit y r) := by
  apply M.u.mono (M.u.and (M.digit_lt e) (M.succ_digit x))
  rintro r ⟨l,h⟩
  rwa [← h]

end Model

end ArrayRows

end
end YarnI3
