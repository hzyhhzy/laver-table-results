import YarnI3.SetOperations

/-! The identification with internal omega preserves addition, multiplication, exponentiation and the arithmetic pairing function. -/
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
open scoped F1PA.Sets.World
open LTF.A.Model (add pow add_zero add_succ mul_zero mul_succ pow_zero pow_succ)
variable (n : Nat)

theorem toNat_zero : M.toNat n (LTF.A.Model.num 0) = (M.world n).zero :=
  Subtype.ext ((M.bar_empty n).unique (M.pilot.pure n) (M.world n).zero_ok)

theorem toNat_next (x : M.arith.X) : M.toNat n (S x) = (M.world n).next (M.toNat n x) :=
  Subtype.ext ((M.bar_succ n x).unique (M.pilot.pure n) ((M.world n).next_ok _))

theorem toNat_num (k : Nat) :
    M.toNat n (LTF.A.Model.num k) = (M.world n).numeral k := by
  induction k with
  | zero => exact M.toNat_zero n
  | succ i ih =>
    rw [LTF.A.Model.numeral,M.toNat_next,ih]; rfl

theorem toNat_plus (x y : M.arith.X) :
    M.toNat n (add x y) = (M.world n).plus (M.toNat n x) (M.toNat n y) := by
  have d : M.arith.Observed (fun i =>
      M.toNat n (add x i) = (M.world n).plus (M.toNat n x) (M.toNat n i)) :=
    (M.observed_set n (sum_expr (M.bar n x)) x Nat.add).congr fun i => M.sums n x i _
  apply d.induction _ _ y
  · rw [add_zero,M.toNat_zero,World.plus_zero]
  intro i ih
  rw [add_succ,M.toNat_next,M.toNat_next,World.plus_next,ih]

theorem toNat_times (x y : M.arith.X) :
    M.toNat n (mul x y) = (M.world n).times (M.toNat n x) (M.toNat n y) := by
  have d : M.arith.Observed (fun i =>
      M.toNat n (mul x i) = (M.world n).times (M.toNat n x) (M.toNat n i)) :=
    (M.observed_set n (product_expr (M.bar n x)) x Nat.mul).congr fun i => M.products n x i _
  apply d.induction _ _ y
  · rw [mul_zero,M.toNat_zero,World.times_zero]
  intro i ih
  rw [mul_succ,M.toNat_plus,M.toNat_next,World.times_next,ih]

theorem toNat_pow (x y : M.arith.X) :
    M.toNat n (pow x y) = (M.world n).power (M.toNat n x) (M.toNat n y) := by
  have d : M.arith.Observed (fun i =>
      M.toNat n (pow x i) = (M.world n).power (M.toNat n x) (M.toNat n i)) :=
    (M.observed_set n (exp_expr (M.bar n x)) x (· ^ ·)).congr fun i => M.powers n x i _
  apply d.induction _ _ y
  · rw [pow_zero,M.toNat_zero,World.power_zero,M.toNat_num]; rfl
  intro i ih
  rw [pow_succ,M.toNat_times,M.toNat_next,World.power_next,ih]

theorem toNat_pair (x y : M.arith.X) :
    M.toNat n (LTF.A.Model.pair x y) = LTF.A.Model.pair (M.toNat n x) (M.toNat n y) := by
  rw [LTF.A.Model.pair,M.toNat_times,M.toNat_pow,M.toNat_next,M.toNat_times,M.toNat_num]
  rw [LTF.A.Model.pair,(M.world n).succ_eq]
  rfl

def copy : M.arith.Copy (M.world n) where
  bar := M.toNat n
  back := M.fromNat n
  left := M.left n
  right := M.right n
  pairwise := M.toNat_pair n

end Model

end ArrayRows

end
end YarnI3
