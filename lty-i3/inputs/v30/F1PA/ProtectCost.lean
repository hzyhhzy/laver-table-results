import F1PA.ProtectSource
import LTF.A.ArithmeticNum
/-! Internal arithmetic for the uniform bound of §12.1, including
the two initial edges, the shift to T and two storage edges. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}


def cost (g : M) := add (num 3) (add (S (jointTime g)) (S (S (num 0))))
def paper (g : M) :=
  add (add (mul (num 2) (six g)) (mul (num 10) g)) (num 50)

variable [IsPA M]

theorem exact_cost (g : M) :
    cost g = add (add (six g) g) (num 8) := by
  rw [cost,add_comm (num 3),jointTime]
  simp only [numeral 7,numeral 6,numeral 5,numeral 4,numeral 3,numeral 2,
    numeral 1,numeral 0,add_succ,succ_add,add_zero]

theorem paper_bound (g : M) : le (cost g) (paper g) := by
  have a := le_mul_of_pos_left (num_lt.mpr (show 0 < 2 by decide)) (six g)
  have b := le_mul_of_pos_left (num_lt.mpr (show 0 < 10 by decide)) g
  rw [exact_cost,paper]
  exact le_trans (add_le_add_right (le_trans (add_le_add_right a _) (add_le_add_left b _)) _)
    (add_le_add_left (le_of_lt (num_lt.mpr (show 8 < 50 by decide))) _)

theorem reserve (g n : M) : le
    (add (num 3) (add (S (jointTime g)) (add (S (S (num 0))) n))) (add (paper g) n) := by
  have h := add_le_add_right (paper_bound g) n
  rwa [cost,add_assoc,add_assoc] at h

end
end F1PA.Protect
