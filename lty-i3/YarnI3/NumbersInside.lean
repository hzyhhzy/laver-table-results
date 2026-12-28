import YarnI3.GraphFamily
import F1PA.GeometrySummit
import F1PA.CriticalSupremum

/-! The common nonstandard arithmetic structure presents the natural numbers of each board in the exact interface of the v30 width argument. -/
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
def numbers (n : Nat) : F1PA.Sets.Presentation (M.R n) (M.world n).w M.arith.X where
  bar := M.bar n
  U := M.pilot.pure n
  omega := (M.world n).W
  mem := M.nat n
  full := by
    intro z p
    obtain ⟨i,h⟩ := (M.omega_exact n z).mp p
    exact ⟨i,h.symm⟩
  inj := M.bar_inj
  numeral := LTF.A.Model.numeral
  zero := M.bar_empty n
  next := M.bar_succ n
  order := M.bar_lt_iff n
  plus := by
    intro a b z
    have k := (M.sums n a b _).mpr (M.toNat_plus n a b)
    exact ⟨fun h => F1PA.Sets.Sum.unique (M.world n).U (M.world n).W
      ((M.world n).nat (M.toNat n b)) h k,fun e => e.symm ▸ k⟩
  times := by
    intro a b z
    have k := (M.products n a b _).mpr (M.toNat_times n a b)
    exact ⟨fun h => Times.unique (M.world n).U (M.world n).W (M.nat n a) (M.nat n b) h k,
      fun e => e.symm ▸ k⟩
  power := by
    intro a b z
    have k := (M.powers n a b _).mpr (M.toNat_pow n a b)
    exact ⟨fun h => Exponent.unique (M.world n).U (M.world n).W (M.nat n a) (M.nat n b) h k,
      fun e => e.symm ▸ k⟩

end Model

end ArrayRows

end
end YarnI3
