import YarnI3.RestrictedRows

/-! The whole graph equation on the low cutoffs, in the exact indices of the stable pieces argument. -/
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
open LTF.A.Model (add pow lt_succ_self le_refl le_add_left le_add_right add_succ succ_add
  add_zero zero_add lt_of_le_of_lt lt_of_lt_of_le le_of_lt le_trans zero_le lt_succ)
open LTF.A.Model (succ_lt_succ)
variable {a b c i t o : M.arith.X} {f g h : NumArg (names H)}

theorem rows_application (i t o : M.arith.X) (l : le t o) :
    ∃ u z, Restricted (M.R 5) (M.row5 i (S o)) (M.belowSet 5 (add i t)) u ∧
      Restricted (M.R 5) (M.row5 (S i) o) (M.belowSet 5 (S (add i t))) z ∧
      At (M.R 5) (M.row5 (LTF.A.Model.num 0) (add i (S o))) u z := by
  have b : lt i (add i (S o)) := by rw [add_succ]; exact M.offset_gt i o
  have p := M.inner_row (zero_le i) (succ_lt_succ b)
  have q := M.J_low (by omega : 2+1<M.extra+6) (zero_le _) (M.offset_bound i l)
  have h := M.e5_application p q
  unfold row5
  have e : add (S i) o = add i (S o) := (succ_add i o).trans (add_succ i o).symm
  rw [zero_add,e]
  exact h

end Model

end ArrayRows

end
end YarnI3
